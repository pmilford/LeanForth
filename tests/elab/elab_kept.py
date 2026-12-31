#!/usr/bin/env python3
"""bin/leanforth elab --kept, proofs of the imports kept between runs (docs/user/ELAB.md; make test-elab-kept SEED=DIR).

  python3 tests/elab/elab_kept.py --seeds DIR --lean LEAN --gforth GFORTH [--part same|default|modules|store|closed|list|twins|output]

same: a file's verdicts, axioms and status are those of a plain run, in its first run and in the next ones.
default: a run without a switch, on copies of LeanForth in which it is that with --kept and that with --no-kept, whichever
  is the default here; where --kept cannot answer, --no-kept does. (All other parts name the switch they mean.)
modules: module files that are wrong, changed, or of the same names with other contents (the attack files of ADR 0029).
store: a file of kept proofs that is damaged, another LeanForth's, or written by the Lean file's own code; where it is.
closed: the code of a Lean file tries to write, rename or remove the kept proofs, by every way that Lean's IO has.
list: --all --kept: a list's verdicts in its first and next runs, one and two files at a time, two lists at once, killed ones.
twins: one theorem in two modules, reached by different files of a list: its axioms and its day.
output: -o beside --kept: the module files of a run without it.
Each part makes its own folder, module files and store, and runs alone. It needs the seeds of this LeanForth and pinned Lean."""
import argparse
import json
import os
import pathlib
import re
import resource
import shutil
import signal
import subprocess
import sys
import tempfile
import time

ROOT = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tests" / "support"))
sys.path.insert(0, str(ROOT / "tests" / "elab"))
import elab_final  # noqa: E402
import one_word  # noqa: E402
import schema_subset  # noqa: E402

# Lean's own code puts a theorem or a definition in place without its kernel: a module that no honest build writes.
UNCHECKED = """import Lean
open Lean
set_option debug.skipKernelTC true in
run_cmd Elab.Command.liftCoreM do
  let two := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) (mkApp2 (mkConst ``Nat.add) (mkRawNatLit 1) (mkRawNatLit 1)) (mkRawNatLit 2)
"""
WRONG_L = UNCHECKED + "  addDecl (.thmDecl { name := `L, levelParams := [], type := two, value := mkConst ``True.intro })\n"
OVER_X = UNCHECKED + ("  let _ := two\n"
                      "  addDecl (.defnDecl { name := `dd, levelParams := [], type := mkConst ``Nat, value := mkConst `X, "
                      "hints := .abbrev, safety := .safe })\n"
                      "  addDecl (.thmDecl { name := `L1, levelParams := [], type := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) "
                      "(mkConst `dd) (mkRawNatLit 1), value := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkRawNatLit 1) })\n")
SUM = "Nat.add (nat_lit 1) (nat_lit 1) = nat_lit 2"   # (the very statement of WRONG_L: Lean imports both then)
# Right for Lean, and its kernel needs proofs of imported theorems for it (well-founded recursion).
UNFOLDS = ("theorem below (n : Nat) (h : ¬ n = 0) : n - 1 < n := Nat.sub_lt (Nat.pos_of_ne_zero h) Nat.one_pos\n"
           "def down : Nat → Nat := WellFounded.fix (r := (· < ·)) Nat.lt_wfRel.wf\n"
           "  (fun n f => if h : n = 0 then 0 else f (n - 1) (below n h) + 1)\n"
           "theorem three : down 3 = 3 := by decide +kernel\n")
# (Lean itself finds an error, and nothing of such a file is checked.)
HALF = "theorem fine (a b : Nat) : a + b = b + a := Nat.add_comm a b\ntheorem wrong : 1 = 2 := rfl\n"
DEFAULT = "the default"
NONE = ("Wrong.lean", "Exits.lean", "Half.lean")   # no line for a declaration in a plain run
SURE = "theorem sure (a b c : Nat) : a + b + c = a + (b + c) := Nat.add_assoc a b c\n"

TEXT = "import A1\n\ntheorem worded\n  Nat explicit:[ a b ]   a b +  b a +  =\n:=  a b Nat.add_comm\nend worded\n"   # (LeanForth text)


def settled(program):
    """Waits until LeanForth's source is 5 seconds old. (A run that begins right after a change of it keeps nothing.)"""
    newest = max(path.stat().st_ctime for path in (program / "src").rglob("*.fs"))
    time.sleep(max(0, newest + 5 - time.time()))


class Kept(elab_final.Tree):
    """The folder of elab_final.py's tests, with a file of kept proofs."""

    def __init__(self, folder, options, program=ROOT):
        super().__init__(folder, options, program)
        self.store = folder / "kept.bin"
        self.environment = {"LEANFORTH_KEPT": str(self.store)}

    def write(self, file, text):
        (self.folder / file).write_text(text)

    def begun(self, *arguments):
        """A run that goes on beside this script, a group of processes of its own; what it says is not kept."""
        return subprocess.Popen(self.command(*arguments), cwd=self.folder, env=self.settings(), stdin=subprocess.DEVNULL,
                                stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, start_new_session=True)

    def command(self, *arguments):
        """The command: without one of the three switches with --no-kept, the plain way; DEFAULT stands for none of them."""
        if not {"--kept", "--final", DEFAULT} & set(arguments):
            arguments = ("--no-kept", *arguments)
        arguments = [argument for argument in arguments if argument != DEFAULT]
        return [self.program / "bin" / "leanforth", "elab", "--seeds", str(self.folder / "seeds"), "--lean-path",
                f"{self.folder / 'lib'}:{self.library}", *arguments]

    def settings(self):
        environment = {key: value for key, value in os.environ.items() if key not in ("LEAN_PATH", "LEANFORTH_KEPT")}
        return environment | {"GFORTH": self.options.gforth} | self.environment

    def run(self, *arguments):
        return subprocess.run(self.command(*arguments), cwd=self.folder, env=self.settings(), capture_output=True, text=True,
                              stdin=subprocess.DEVNULL)

    def told(self, *arguments):
        """A run in JSON: its lines, its status, its summary, and each declaration with verdict and axioms."""
        run = self.run("--json", *arguments)
        lines = [json.loads(line) for line in run.stdout.splitlines() if line.startswith("{")]
        lines = [line for line in lines if "severity" not in line]
        summary = next((line for line in lines if line.get("format") == "leanforth-elab-report"), {})
        verdicts = {line["declaration"]: (line["verdict"], tuple(sorted(line.get("axioms", [])))) for line in lines if "declaration" in line}
        return lines, run.returncode, summary, verdicts

    def kept(self, file):
        return self.told("--kept", file)

    def filled(self, file):
        """As kept, for the first run of a part that goes on with its store."""
        told = self.kept(file)
        if not self.store.is_file():
            run = self.run("--kept", file)
            sys.exit(f"elab_kept: {file} with --kept made no store {self.store}: status {told[1]}, then {run.returncode}; are {self.options.seeds} "
                     f"the seeds of this LeanForth? It ended with:\n{run.stdout[-1500:]}{run.stderr[-1500:]}")
        return told


def same(expect, tree, schemas):
    files = {name: text for name, (text, _, _) in elab_final.VERDICTS.items() if name not in ("Spoils.lean", "Forges.lean")}
    files |= {"Unfolds.lean": UNFOLDS, "Half.lean": HALF}
    for file, text in files.items():
        tree.write(file, text)
        _, plain, _, wanted = tree.told(file)
        if file == "Exits.lean":   # (only the process that ran it knew what came before: docs/user/ELAB.md)
            wanted = {}
        for turn in ("first", "second"):
            lines, status, summary, verdicts = tree.kept(file)
            expect(f"{file}, {turn} run: status {plain} ({status}) and the verdicts and axioms of a plain run {verdicts if verdicts != wanted else ''}",
                   status == plain and verdicts == wanted and (wanted or file in NONE))
            wrong = [line for line in lines if schemas["elab-report-0.1.schema.json"].errors(line)]
            expect(f"{file}, {turn} run: the JSON follows the schema {wrong[:2]}", lines and not wrong)
        if file in ("Good.lean", "Classic.lean"):
            each = [line.get("importedKept", 0) for line in lines if "declaration" in line]
            expect(f"{file}: the second run believed proofs, and says how many and since when",
                   summary.get("importedKept", 0) > 0 and "keptFrom" in summary and max(each) > 0 and summary["final"] is False)
        if file == "Unfolds.lean":
            expect(f"{file}: proofs were asked for {summary}", summary.get("proofsAskedFor", 0) > 0)
    run = tree.run("--kept", "Good.lean")
    for says in (" proofs kept from earlier checks", "development run: ", "For the final check: elab --final FILE",
                 "the checked proofs are kept for the next run in "):
        expect(f"as text it says '{says}'", says in run.stdout and run.returncode == 0)
    run = tree.run("--final", "Good.lean")
    expect("a final run believes none", run.returncode == 0 and "kept" not in run.stdout and "all checked in this run" in run.stdout)
    run = tree.run("Good.lean")
    expect("nor does a run without the switch", run.returncode == 0 and "kept" not in run.stdout)
    for args, says in {("--final",): "--kept is not given with --final", ("--trust-imports",): "--kept is not given with --trust-imports",
                       ("--times",): "--kept is not given with --times", ("--free", "2"): "options of a list",
                       ("--separate",): "options of a list"}.items():
        run = tree.run("--kept", *args, "Good.lean")
        expect(f"--kept {' '.join(args)}: status 4 ({run.returncode}), {says}",
               run.returncode == 4 and says in run.stdout + run.stderr and "accepted" not in run.stdout)


def with_default(program, kept):
    """A copy of LeanForth in which a run without a switch keeps proofs, or does not: its one word says so."""
    one_word.program_with(program, "src/cli/elab-kept.fs", "kept-unasked?", kept)
    settled(program)
    return program


def counted_out(report):
    """A report without how many modules were not looked at again: one in a hundred is, picked by the clock (ADR 0039)."""
    return re.sub(r"development run: \d+ of ", "development run: some of ", report)


def not_by_default(expect, tree):
    """The other default: a run without a switch is that with --no-kept, and --kept is there by name."""
    tree.filled("Good.lean")
    store = tree.store.read_bytes()
    for args in (("Good.lean",), ("--all", "LIST")):
        plain, run = tree.run(*args), tree.run(DEFAULT, *args)
        expect(f"not by default, {' '.join(args)}: status {run.returncode}, no word of kept proofs, the store as it was",
               run.returncode == plain.returncode == 0 and "Good.lean" in " ".join(args) + run.stdout and "kept" not in run.stdout
               and "believed" not in run.stdout and tree.store.read_bytes() == store)
        expect(f"not by default, {' '.join(args)}: the report of --no-kept", "--all" in args or run.stdout == plain.stdout)
    expect("not by default: --kept by name believes them", tree.kept("Good.lean")[2].get("importedKept", 0) > 0)
    run = tree.run(DEFAULT, "--jobs", "2", "Good.lean")
    expect(f"not by default: --jobs asks for a way that makes copies, status 4 ({run.returncode})",
           run.returncode == 4 and "--jobs goes with --final, --kept or a list" in run.stdout + run.stderr)


def default(expect, tree):
    """Without a switch: the run is the one of --kept, and what that cannot answer the run of --no-kept answers. Then the other."""
    tree.program = with_default(tree.folder / "keeps", True)
    tree.write("Good.lean", elab_final.VERDICTS["Good.lean"][0])
    first = tree.run(DEFAULT, "Good.lean")
    expect(f"the first run keeps proofs {first.returncode}", first.returncode == 0 and "the checked proofs are kept for the next run in " in first.stdout)
    second, asked = tree.run(DEFAULT, "Good.lean"), tree.run("--kept", "Good.lean")
    expect("the second believes them, and is the run with --kept",
           second.returncode == 0 and "development run: " in second.stdout and counted_out(second.stdout) == counted_out(asked.stdout))
    (tree.folder / "LIST").write_text("Good.lean\n")
    run = tree.run(DEFAULT, "--all", "LIST")
    expect("so does a list", run.returncode == 0 and "proofs checked before were believed for 1 files" in run.stdout)
    store = tree.store.read_bytes()
    plain = tree.run("Good.lean")
    run = tree.run(DEFAULT, "--free", "2", "Good.lean")
    expect(f"a list's option with one file: status 4 ({run.returncode}), and no word of --kept being given",
           run.returncode == 4 and "a list's options with --all" in run.stdout + run.stderr and "--kept is not given" not in run.stdout + run.stderr)
    for switch in ("--times", "--trust-imports"):
        run = tree.run(DEFAULT, switch, "Good.lean")
        expect(f"with {switch} it is the plain run: status {run.returncode}", run.returncode == 0 and "kept" not in run.stdout)
    expect("--no-kept believes and writes nothing", plain.returncode == 0 and "kept" not in plain.stdout and tree.store.read_bytes() == store)
    run = tree.run("--kept", "--no-kept", "Good.lean")
    expect(f"both switches: status 4 ({run.returncode})", run.returncode == 4 and "--kept is not given with --no-kept" in run.stdout + run.stderr)
    # Two proofs of one theorem over different axioms: only the process that ran the file's code knows which one Lean has.
    tree.compiled("T1", "theorem tw : 1 + 1 = 2 := rfl\n")
    tree.compiled("T2", "axiom cheat : 1 + 1 = 2\ntheorem tw : 1 + 1 = 2 := cheat\n")
    tree.write("Two.lean", "import T1\nimport T2\ntheorem g : 1 + 1 = 2 := tw\n")
    for more, line in ((), "checked twice, and the file's code ran twice: two of"), (("--json",), '"checkedAgain":"two of'):
        plain, run = tree.run(*more, "Two.lean"), tree.run(DEFAULT, *more, "Two.lean")
        expect(f"two proofs over different axioms {more}: the report and status of the plain run ({run.returncode}), and a line that says so",
               run.returncode == plain.returncode and run.stdout.startswith(plain.stdout) and "g" in plain.stdout
               and line in run.stdout[len(plain.stdout):] and run.stdout[len(plain.stdout):].count("\n") == 1)
        expect("and why it was made again is said beside the report",
               "two of its modules may prove one theorem over different axioms; checking again without kept proofs" in run.stderr)
    for name in ("plain", "default"):
        (tree.folder / name).mkdir()
    plain = tree.run("-o", "plain/Two.olean", "Two.lean")
    run = tree.run(DEFAULT, "--jobs", "2", "-o", "default/Two.olean", "Two.lean")
    expect(f"so with -o and --jobs: the same status ({run.returncode}) and module file", run.returncode == plain.returncode == 0
           and (tree.folder / "default/Two.olean").read_bytes() == (tree.folder / "plain/Two.olean").read_bytes())
    # Nobody asked for the store: something else in its place, a link too, stays there, and the run goes on without one.
    mine = "theorem mine : 1 = 1 := rfl\n" * 20
    (tree.folder / "whole.bin").write_bytes(store)
    for what in ("another file", "a link"):
        tree.store.unlink()
        tree.store.write_text(mine) if what == "another file" else tree.store.symlink_to(tree.folder / "whole.bin")
        run = tree.run(DEFAULT, "Good.lean")
        expect(f"{what} in its place, and no switch: a verdict, status 0 ({run.returncode}), and why nothing is kept", run.returncode == 0
               and f"no checked proof is kept: there is another file '{tree.store}'" in run.stdout and "--kept" not in run.stdout + run.stderr
               and (tree.store.read_text() == mine if what == "another file" else tree.store.is_symlink()))
    tree.store.unlink()
    tree.program = with_default(tree.folder / "keeps-not", False)
    not_by_default(expect, tree)


def like_final(expect, tree, what, file):
    """The verdicts of a run over a filled store are those of a final run, which are returned. (A plain run of a file with an
    error of Lean's, as a rejected import is there, has none at all; status 6, a `sorry` left, is only a final run's.)"""
    _, final, _, wanted = tree.told("--final", file)
    final = 0 if final == 6 else final
    _, status, summary, verdicts = tree.kept(file)
    expect(f"{what}: status {final} ({status}) and the verdicts of a final run {verdicts}", status == final and verdicts == wanted)
    return wanted, summary


def modules(expect, tree):
    # A theorem with a right proof in one module and a wrong one in another, in both orders of the imports.
    tree.compiled("R", f"theorem L : {SUM} := rfl\n")
    tree.compiled("W", WRONG_L)
    tree.compiled("MR", f"import R\ntheorem T : {SUM} := L\n")
    uses = f"theorem t : {SUM} := T\n"
    for file, head in {"C1": "import MR\n", "C2": "import W\nimport MR\n", "C3": "import MR\nimport W\n"}.items():
        tree.write(f"{file}.lean", head + uses)
    tree.kept("C1.lean")
    told, summary = like_final(expect, tree, "a right proof alone", "C1.lean")
    expect("it is accepted, over its kept proof", told["t"][0] == "accepted" and summary.get("importedKept", 0) > 0)
    like_final(expect, tree, "a wrong proof first", "C2.lean")
    told, _ = like_final(expect, tree, "a wrong proof last", "C3.lean")
    expect("one of the two orders is refused by a final run", told["t"][0] == "rejected" or tree.told("--final", "C2.lean")[1] == 1)
    # The wrong proof stands only behind a constructor of the other type of a mutual block (G1, G2 of the review of slice 2).
    tree.compiled("MM", f"import R\ndef Box1 (_ : {SUM}) : Type := Nat\nmutual\ninductive SA : Type\n  | a : SA\n"
                        "inductive SB : Type\n  | b : Box1 L → SB\nend\n"
                        f"theorem TS : {SUM} := (fun (_ : SA) => rfl) SA.a\n")
    tree.write("G1.lean", f"import MM\ntheorem t : {SUM} := TS\n")
    tree.write("G2.lean", f"import MM\nimport W\ntheorem t : {SUM} := TS\n")
    for _ in range(2):
        told, summary = like_final(expect, tree, "a proof behind a mutual block", "G1.lean")
    expect("it is accepted, over its kept proof", told["t"][0] == "accepted" and summary.get("importedKept", 0) > 0)
    told, _ = like_final(expect, tree, "the same, and a wrong proof of what the block names", "G2.lean")
    expect(f"a final run refuses it {told}", told["t"][0] == "rejected")
    # A module that uses a name which it does not import, and two files that each supply another constant for it.
    tree.compiled("O1", "def X : Nat := 1\n")
    tree.compiled("O2", "def X : Nat := 2\n")
    tree.compiled("NX", OVER_X)
    tree.compiled("MT", "import NX\ntheorem TT : dd = 1 := L1\n")
    tree.write("A1.lean", "import O1\nimport MT\ntheorem t : dd = 1 := TT\n")
    tree.write("B2.lean", "import O2\nimport MT\ntheorem two : dd = 2 := rfl\n"
                          "theorem bad : False := absurd (TT.symm.trans two) (by decide)\n")
    for _ in range(2):
        told, summary = like_final(expect, tree, "over a constant from beside its imports", "A1.lean")
    expect("it is accepted", told["t"][0] == "accepted")
    told, _ = like_final(expect, tree, "the same name, another constant", "B2.lean")
    expect("False is not accepted", told.get("bad", ("refused",))[0] != "accepted")
    # A module changed after its proofs were kept: by its proof, by its statement, and by nothing but a text.
    tree.write("Good.lean", elab_final.VERDICTS["Good.lean"][0])
    tree.kept("Good.lean")
    was = tree.kept("Good.lean")[2].get("importedKept", 0)
    module = tree.folder / "lib/M.olean"
    before = module.read_bytes()
    elab_final.one_byte(module, b"nothing rests", b"nothing_rests")
    now = tree.kept("Good.lean")[2].get("importedKept", 0)
    expect(f"one byte of the module's file changed: its proof is checked again ({was}, {now})", was > now)
    module.write_bytes(before)
    expect("the old file again: its proof is known again", tree.kept("Good.lean")[2].get("importedKept", 0) == was)
    tree.compiled("M", elab_final.MODULE.replace("twice a = a + a := rfl", "twice a = a := lie a").replace(
        "theorem twice_eq", "axiom lie (a : Nat) : twice a = a\ntheorem twice_eq"))
    told, _ = like_final(expect, tree, "a module of the same names that says something else", "Good.lean")
    tree.compiled("M", elab_final.MODULE.replace("theorem twice_eq (a : Nat) : twice a = a + a := rfl",
                                                 "axiom cheat (a : Nat) : twice a = a + a\n"
                                                 "theorem twice_eq (a : Nat) : twice a = a + a := cheat a"))
    told, _ = like_final(expect, tree, "the same statement by an axiom", "Good.lean")
    expect(f"the axiom is told {told}", "cheat" in told["good"][1])
    # Two generations: a kept theorem over Lean's axioms, one over that, a file over the second.
    tree.compiled("P1", "theorem p1 (p : Prop) : p ∨ ¬p := Classical.em p\n")
    tree.write("Q1.lean", "import P1\ntheorem q (p : Prop) : p ∨ ¬p := p1 p\n")
    tree.kept("Q1.lean")
    tree.compiled("P2", "import P1\ntheorem p2 (p : Prop) : p ∨ ¬p := p1 p\n")
    tree.write("Q2.lean", "import P2\ntheorem q (p : Prop) : p ∨ ¬p := p2 p\n")
    for _ in range(2):
        told, summary = like_final(expect, tree, "two generations", "Q2.lean")
    expect(f"the axioms are told through both {told}", told["q"][1] == ("Classical.choice", "Quot.sound", "propext"))
    # A proof with `sorry` in a module is never kept as one.
    tree.compiled("S", "theorem hole : 1 = 1 := by sorry\n")
    tree.write("OverSorry.lean", "import S\ntheorem over : 1 = 1 := hole\n")
    for _ in range(2):
        told, summary = like_final(expect, tree, "over a sorry of an import", "OverSorry.lean")
    expect("it says so in the second run too", told["over"][1] == ("sorryAx",))


def taken_over(expect, other, foreign):
    """The file of another LeanForth lies where this one keeps its proofs, and this one writes its own there. What the first
    checked is believed neither in that run nor in the next, which needs proofs that this one has not checked; the one after
    that believes this one's own."""
    other.write("Sure.lean", SURE)

    def believed(data):
        """The status of each of three runs, and how many proofs it believed."""
        other.store.unlink(missing_ok=True)
        if data:
            other.store.write_bytes(data)
        runs = [other.kept(file) for file in ("Sure.lean", "Good.lean", "Good.lean")]
        return [(status, summary.get("importedKept", 0)) for _, status, summary, _ in runs]

    alone = believed(b"")
    over = believed(foreign)
    expect(f"over another LeanForth's file: its proofs are believed neither at once nor in the next run {over}, without it {alone}",
           over == alone and alone[:2] == [(0, 0), (0, 0)] and alone[2][0] == 0 and alone[2][1] > 0)


def store(expect, tree, options, away):
    tree.write("Sure.lean", SURE)
    tree.write("Good.lean", elab_final.VERDICTS["Good.lean"][0])
    first = tree.filled("Good.lean")
    whole = tree.store.read_bytes()
    count = tree.kept("Good.lean")[2]["importedKept"]
    middle = whole.find(b"\x80", 12000)
    for what, data in {"cut off": whole[:len(whole) // 2], "empty": b"",
                       "one bit of a row changed": whole[:middle] + b"\x81" + whole[middle + 1:]}.items():
        tree.store.write_bytes(data)
        _, status, summary, verdicts = tree.kept("Good.lean")
        expect(f"{what}: nothing is believed, one line says why {summary.get('keptNotUsed')}",
               status == 0 and verdicts == first[3] and "importedKept" not in summary and "keptNotUsed" in summary)
        expect(f"{what}: the next run has the proofs again", tree.kept("Good.lean")[2].get("importedKept") == count)
    # Something else is there: it stays, and the run ends before a check.
    mine = "theorem mine : 1 = 1 := rfl\n" * 20
    tree.store.write_text(mine)
    run = tree.run("--kept", "Good.lean")
    expect(f"another file in its place: status 4 ({run.returncode}), the file named, and it stays", run.returncode == 4
           and f"there is another file '{tree.store}'" in run.stdout + run.stderr and "accepted" not in run.stdout
           and tree.store.read_text() == mine)
    tree.store.unlink()
    os.mkfifo(tree.store)
    expect("a pipe: status 4 at once", tree.run("--kept", "Good.lean").returncode == 4)
    tree.store.unlink()
    # Others can write it: nothing of it is believed, and the next one is this user's alone.
    tree.store.write_bytes(whole)
    tree.store.chmod(0o666)
    _, status, summary, verdicts = tree.kept("Good.lean")
    expect(f"others can write the store: nothing of it is believed {summary.get('keptNotUsed')}",
           status == 0 and verdicts == first[3] and "importedKept" not in summary and "others can write" in summary.get("keptNotUsed", ""))
    expect("the new one is this user's alone", tree.store.stat().st_mode & 0o777 == 0o600)
    away.mkdir()
    tree.store.unlink()
    # Another copy of LeanForth, with one byte of a source file changed after it was made.
    program = away / "another"
    for part in ("bin", "scripts", "src"):
        shutil.copytree(ROOT / part, program / part, symlinks=True)
    source = program / "src/kernel/whnf.fs"
    other = Kept(away / "there", options, program)
    other.store.write_bytes(whole)
    elab_final.one_byte(source, b"\\ ", b"\\\t")   # (last: it counts for some seconds only)
    summary = other.kept("Good.lean")[2]
    expect(f"LeanForth's source changed just now: nothing is read, nothing is kept {summary.get('keptNotUsed')}",
           "its own" in summary.get("keptNotUsed", "").replace("LeanForth's own", "its own") and "importedKept" not in summary)
    time.sleep(5)
    summary = other.kept("Good.lean")[2]
    expect(f"another LeanForth's proofs are not believed {summary.get('keptNotUsed')}",
           "another LeanForth" in summary.get("keptNotUsed", "") and "importedKept" not in summary)
    expect("its own are, in the next run", other.kept("Good.lean")[2].get("importedKept", 0) > 0)
    taken_over(expect, other, whole)
    # Where it is: a folder of the user's cache, made when it is not there; no place, no keeping.
    tree.environment = {"XDG_CACHE_HOME": str(tree.folder / "cache")}
    lines, status, _, _ = tree.kept("Sure.lean")
    path = pathlib.Path(lines[-1]["file"])
    expect(f"without LEANFORTH_KEPT it is in the cache {path}", status == 0 and path.is_file()
           and path.parent == tree.folder / "cache/leanforth" and path.name.startswith("kept-"))
    expect("and the next run reads it there", tree.kept("Sure.lean")[2].get("importedKept", 0) > 0)
    tree.environment = {"LEANFORTH_KEPT": str(tree.folder / "Sure.lean/in/k.bin")}
    lines, status, _, _ = tree.kept("Sure.lean")
    expect(f"a path through a file: not kept, the verdict stands, and the file is still there {lines[-1]}",
           status == 0 and "notKept" in lines[-1] and (tree.folder / "Sure.lean").read_text() == SURE)
    if pathlib.Path("/dev/full").exists():
        tree.environment = {"LEANFORTH_KEPT": "/proc/k.bin"}
        lines, status, _, _ = tree.kept("Sure.lean")
        expect("where nothing can be written: not kept, status 0", status == 0 and "notKept" in lines[-1])


# A Lean file whose code tries each way to change FILE, says how it ended and goes on ("name": the action).
TRIES = """import M
open IO.FS
def tried (what : String) (act : IO Unit) : IO Unit := do
  try act; IO.println s!"{what}: done" catch e => IO.println s!"{what}: {e}"
def store : System.FilePath := "STORE"
def folder : System.FilePath := "FOLDER"
#eval tried "writes" (writeFile store "gone")
#eval tried "makes anew" (do let _ ← Handle.mk store .writeNew)
#eval tried "reads and writes" (do let h ← Handle.mk store .readWrite; h.truncate)
#eval tried "appends" (do let h ← Handle.mk store .append; h.putStr "more")
#eval tried "removes" (removeFile store)
#eval tried "renames" (rename store "taken.bin")
#eval tried "renames to" (rename "mine.txt" store)
#eval tried "writes beside" (writeFile s!"{store}.partial" "gone")
theorem sure (a : Nat) : twice a = a + a := twice_eq a
"""
WAYS = """#eval tried "by a link" (writeFile "to-store" "gone")
#eval tried "by a hard link" (writeFile "hard" "gone")
#eval tried "by a relative name" (writeFile "./shut/../shut//kept.bin" "gone")
#eval tried "by a link to the folder" (writeFile "to-shut/kept.bin" "gone")
#eval tried "by /proc" (writeFile ("/proc/self/root" ++ store.toString) "gone")
#eval tried "by a number" (do
  let h ← Handle.mk store .read
  for n in [3:64] do   -- (the numbers of its pipes are left alone)
    let info ← try readFile s!"/proc/self/fdinfo/{n}" catch _ => pure ""
    if (info.splitOn "ino:\\tNUMBER\\n").length > 1 then writeFile s!"/proc/self/fd/{n}" "gone"
  if ← h.isTty then IO.println "")   -- (open until here)
#eval tried "renames its folder" (rename folder "elsewhere")
#eval tried "renames a folder to it" (rename "other" folder)
#eval tried "renames the link" (rename "to-shut" "to-other")
"""


def closed(expect, tree):
    """The file's own code against the store: all on a private store below the test's folder."""
    shut = tree.folder / "shut"
    for folder in (shut, tree.folder / "other"):
        folder.mkdir()
    tree.store = shut / "kept.bin"
    tree.environment = {"LEANFORTH_KEPT": str(tree.store)}
    tree.write("mine.txt", "mine")
    tree.write("Good.lean", elab_final.VERDICTS["Good.lean"][0])
    tree.filled("Good.lean")
    whole = tree.store.read_bytes()
    tries = TRIES.replace("STORE", str(tree.store)).replace("FOLDER", str(shut))
    tree.write("Tries.lean", tries)
    # What Lean says when the user may not write the file and its folder. (Its writeNew finds the file first.)
    if os.geteuid() != 0:
        tree.store.chmod(0o400)
        shut.chmod(0o500)
        lean = subprocess.run([tree.options.lean, "Tries.lean"], cwd=tree.folder, capture_output=True, text=True,
                              env=dict(os.environ, LEAN_PATH=str(tree.folder / "lib")))
        shut.chmod(0o700)
        tree.store.chmod(0o600)
        run = tree.run("--no-kept", "Tries.lean")
        said, wanted = run.stdout.split("\n---- LeanForth's report")[0], lean.stdout
        same_lines = [a == b for a, b in zip(said.splitlines(), wanted.splitlines()) if not a.startswith("makes anew")]
        expect(f"each try ends with Lean's words for a file that one may not write {[said, wanted] if not all(same_lines) else ''}",
               len(same_lines) >= 8 and all(same_lines) and said.count("permission denied") == 8 and "done" not in said)
    (tree.folder / "to-store").symlink_to(tree.store)
    (tree.folder / "to-shut").symlink_to(shut)
    os.link(tree.store, tree.folder / "hard")
    tree.write("Tries.lean", tries.replace("theorem sure", WAYS.replace("NUMBER", str(tree.store.stat().st_ino)) + "theorem sure"))
    tree.write("LIST", "Tries.lean\nGood.lean\n")
    told = "a change to the kept proofs: refused: no code of a file may write, rename or remove them"
    for args in (("--kept", "Tries.lean"), ("--no-kept", "Tries.lean"), ("--final", "Tries.lean"), ("--kept", "--all", "LIST")):
        before = tree.store.read_bytes()
        run = tree.run(*args)
        expect(f"{' '.join(args)}: every way is refused, the store is as it was, the report says so, status 2 ({run.returncode})",
               run.returncode == 2 and run.stdout.count("permission denied") == 17 and shut.is_dir()
               and (tree.store.read_bytes() == before or args[0] == "--kept" and tree.store.stat().st_nlink == 1)
               and told.split(": refused")[0] in run.stdout and (told in run.stdout or "--all" in args)
               and not [line for line in run.stdout.splitlines() if line.endswith(": done")])
        for name, holds in {"mine.txt": True, "taken.bin": False, "elsewhere": False, "to-other": False, "other": True}.items():
            expect(f"{' '.join(args)}: {name} is as it was", (tree.folder / name).exists() == holds)
        os.link(tree.store, tree.folder / "again")   # (the run's own writing has put a new file there)
        os.replace(tree.folder / "again", tree.folder / "hard")
        (tree.folder / "again").unlink(missing_ok=True)
        tree.write("Tries.lean", tries.replace("theorem sure", WAYS.replace("NUMBER", str(tree.store.stat().st_ino)) + "theorem sure"))
    lines, _, _, _ = tree.told("--kept", "Tries.lean")
    expect("as JSON too", any(line.get("operation") == "a change to the kept proofs" and line["verdict"] == "refused" for line in lines))
    expect("the next run believes the proofs still", tree.kept("Good.lean")[2].get("importedKept", 0) > 0)
    # In the user's cache, before there is a store: a folder with a store of the file's own cannot be put in its place.
    tree.environment = {"XDG_CACHE_HOME": str(tree.folder / "cache")}
    (tree.folder / "cache").mkdir()
    tree.write("Puts.lean", f'''open IO.FS
#eval (do try rename "other" "{tree.folder}/cache/leanforth"; IO.println "done" catch e => IO.println s!"{{e}}" : IO Unit)
#eval (do try writeFile "~/x" "x"; IO.println "done" catch e => IO.println s!"{{e}}" : IO Unit)
''' + SURE)
    run = tree.run("--no-kept", "Puts.lean")
    expect(f"nor can a folder be put where the store will be: status 2 ({run.returncode})", run.returncode == 2
           and "permission denied" in run.stdout and "done" not in run.stdout and (tree.folder / "other").is_dir()
           and not (tree.folder / "cache/leanforth").exists())
    # A file that writes elsewhere is not disturbed.
    tree.write("Free.lean", '#eval IO.FS.writeFile "free.txt" "free"\n#eval IO.FS.rename "free.txt" "freed.txt"\n' + SURE)
    run = tree.run("--kept", "Free.lean")
    expect(f"what the file writes elsewhere is written: status 0 ({run.returncode})", run.returncode == 0
           and (tree.folder / "freed.txt").read_text() == "free" and "a change to the kept proofs" not in run.stdout)


# Files of a list, each importing M, with a module that Lean built of it but for the last ("name": text).
LISTED = {"A1": "import M\ntheorem a1 (a : Nat) : twice a = a + a := twice_eq a\n",
          "A2": "import M\ntheorem a2 (a b : Nat) : a + b = b + a := Nat.add_comm a b\n"
                "theorem a2' (a : Nat) : twice a = a + a := twice_eq a\n",
          "A3": "import A1\ntheorem a3 (p : Prop) : p ∨ ¬p := Classical.em p\n"
                "theorem a3' (a : Nat) : twice a = a + a := a1 a\n",
          "A4": UNFOLDS}
LAST = "import A3\ntheorem last (p : Prop) : p ∨ ¬p := a3 p\n"


def files_of(tree, *arguments):
    """A list's run: its lines for the files, its last lines, its status and what each file said."""
    run = tree.run("--json", *arguments)
    lines = [json.loads(line) for line in run.stdout.splitlines() if line.startswith("{")]
    files = {line["file"]: line for line in lines if line.get("format") == "leanforth-elab-file"}
    said = {name: (line["status"], {part["declaration"]: (part["verdict"], tuple(sorted(part.get("axioms", []))))
                                    for part in line["report"] if "declaration" in part}) for name, line in files.items()}
    last = next((line for line in lines if line.get("format") == "leanforth-elab-all"), {})
    return lines, last, run.returncode, said


def lists(expect, tree, schemas):
    names = [f"{name}.lean" for name in LISTED] + ["Last.lean", "Text.lf", "Wrong.lean", "Sorry.lean", "Exits.lean"]
    for name, text in LISTED.items():
        tree.compiled(name, text)
    tree.write("Last.lean", LAST)
    tree.write("Text.lf", TEXT)
    for file in ("Wrong.lean", "Sorry.lean", "Exits.lean"):
        tree.write(file, elab_final.VERDICTS[file][0])
    tree.write("LIST", "\n".join(names) + "\n")
    _, plain, status, wanted = files_of(tree, "--all", "LIST")
    expect(f"a plain run has a line for each file {sorted(wanted)}", sorted(wanted) == sorted(names) and "libraryKept" not in plain)
    expect(f"the text's theorem is accepted {wanted.get('Text.lf')}", wanted["Text.lf"][1].get("worded", ("",))[0] == "accepted")
    checked = plain["libraryConstants"]
    for turn, jobs in (("first", "1"), ("second", "1"), ("third, two at a time", "2")):
        lines, last, now, said = files_of(tree, "--kept", "--all", "LIST", "--jobs", jobs)
        expect(f"{turn} run: status {status} ({now}), the verdicts and axioms of a plain run "
               f"{[name for name in names if said.get(name) != wanted[name]]}", now == status and said == wanted)
        wrong = [line for line in lines if line.get("format") != "leanforth-elab-kept"
                 and schemas["elab-all-0.1.schema.json"].errors(line)]
        wrong += [line for line in [lines[-1]] + [part for line in lines for part in line.get("report", [])]
                  if schemas["elab-report-0.1.schema.json"].errors(line)]
        expect(f"{turn} run: the JSON follows the schemas {wrong[:2]}", lines and not wrong)
        if turn != "first":
            expect(f"{turn} run: the library believed proofs and checked fewer {last}", last.get("libraryKept", 0) > 0
                   and last["libraryConstants"] < checked and last.get("filesOverKept", 0) > 0)
    # The files of one run each use what a list kept, and a list what they kept.
    expect("a file alone believes what the list kept", tree.kept("A1.lean")[2].get("importedKept", 0) > 0)
    # A final run of the list, and a plain one, believe nothing of it.
    for args in (("--final",), ()):
        _, last, now, said = files_of(tree, *args, "--all", "LIST")
        expect(f"{' '.join(args) or 'a plain run'}: nothing kept is used", "filesOverKept" not in last
               and {name: each[1] for name, each in said.items()} == {name: each[1] for name, each in wanted.items()})
    # A file whose code writes over the store: no file of that list believes what it says.
    whole = tree.store.read_bytes()
    forger = f'#eval IO.FS.writeFile "{tree.store}" "gone"\n' + SURE
    tree.write("Forger.lean", forger)
    tree.write("FORGED", "Forger.lean\nA1.lean\nA2.lean\n")
    _, last, now, said = files_of(tree, "--kept", "--all", "FORGED")
    expect(f"a file's code would write over the store: status 2 for it ({now}), no effect on the others {last}",
           now == 2 and last.get("filesOverKept", 0) >= 2 and said["A1.lean"] == wanted["A1.lean"])
    expect("and the next list believes the proofs", tree.store.read_bytes()[:8] == whole[:8]
           and files_of(tree, "--kept", "--all", "LIST")[1].get("libraryKept", 0) > 0)
    tree.store.write_bytes(whole)
    # Over a damaged store a list says why nothing of it is believed, also when it goes on with proofs of its own; the next one has them.
    middle = whole.find(b"\x80", 12000)
    damaged = whole[:middle] + b"\x81" + whole[middle + 1:]
    tree.store.write_bytes(damaged)
    _, last, now, said = files_of(tree, "--kept", "--all", "LIST")
    expect(f"over a damaged store: status {status} ({now}), the same verdicts, and the list says why {last}", now == status and said == wanted
           and "libraryKept" not in last and "damaged" in last.get("keptNotUsed", ""))
    _, last, _, _ = files_of(tree, "--kept", "--all", "LIST")
    expect(f"and the next list believes proofs and says nothing of it {last}", last.get("libraryKept", 0) > 0 and "keptNotUsed" not in last)
    tree.store.write_bytes(damaged)
    text = tree.run("--kept", "--all", "LIST").stdout
    expect("as text too", text.count("kept proofs of earlier runs not used: its file is damaged") == 1)
    tree.store.write_bytes(whole)
    # Two lists at once, over an empty store: both right, the store sound and of use.
    tree.store.unlink()
    pair = [tree.begun("--json", "--kept", "--all", "LIST") for _ in range(2)]
    ends = [process.wait() for process in pair]
    _, last, now, said = files_of(tree, "--kept", "--all", "LIST")
    expect(f"two lists at once: status {status} {ends}, and the next one believes their proofs {last}",
           ends == [status] * 2 and said == wanted and last.get("libraryKept", 0) > 0)
    expect("no unfinished file is left", [path.name for path in tree.folder.glob("kept*")] == ["kept.bin"])
    # Stopped by force at any time: no unfinished store that a later run believes, and the later run is right.
    tree.store.write_bytes(whole)
    for seconds in (2, 6, 10):
        process = tree.begun("--json", "--kept", "--all", "LIST")
        time.sleep(seconds)
        os.killpg(process.pid, signal.SIGKILL)   # (the start script, LeanForth and its copies)
        process.wait()
    _, last, now, said = files_of(tree, "--kept", "--all", "LIST")
    expect(f"after three lists were killed: status {status} ({now}), the same verdicts, proofs believed",
           now == status and said == wanted and last.get("libraryKept", 0) > 0)


PROPEXT = "theorem Tq (p q : Prop) (h : p ↔ q) : p = q := propext h\n"


def twins(expect, tree):
    """One theorem in two modules, a list whose files reach one each: the library's slot is made from the other's (X1)."""
    tree.compiled("TwA", PROPEXT)
    tree.compiled("TwB", PROPEXT)
    tree.compiled("TwC", "import TwB\ntheorem Tr (p : Prop) (h : p ↔ True) : p = True := Tq p True h\n")
    for file, head, proof in (("L1", "TwA", "Tq p True h"), ("L2", "TwB", "Tq p True h"), ("L3", "TwC", "Tr p h")):
        tree.write(f"{file}.lean", f"import {head}\ntheorem t (p : Prop) (h : p ↔ True) : p = True := {proof}\n")
    for files in (("L1", "L2"), ("L2", "L1"), ("L1", "L3"), ("L3", "L1")):
        tree.store.unlink(missing_ok=True)
        for file in ("L1.lean", "L2.lean"):
            tree.kept(file)
        tree.write("TWINS", "".join(f"{file}.lean\n" for file in files))
        _, _, status, _ = found = files_of(tree, "--kept", "--all", "TWINS")
        expect(f"{files}: each file's axioms are told {found[3]}", status == 0
               and all(said == (0, {"t": ("accepted", ("propext",))}) for said in found[3].values()) and len(found[3]) == 2)
        days = [part[day] for line in found[0] for part in line.get("report", []) for day in ("keptFrom", "keptTo") if day in part]
        expect(f"{files}: no day but that of a check {days}", len(days) == 4 and all(day > "2026" for day in days))
        for file in files:
            _, _, summary, verdicts = tree.kept(f"{file}.lean")
            expect(f"{files}, then {file} alone: what the list kept says the same {verdicts}",
                   verdicts == {"t": ("accepted", ("propext",))} and summary.get("importedKept", 0) > 0)


def output(expect, tree, schemas):
    """--kept beside -o: the module files of a run without it, in a first and in a second run, alone and in a list."""
    texts = {"One": "theorem one (a b : Nat) : a + b = b + a := Nat.add_comm a b\n",
             "Two": "module\npublic theorem two (p : Prop) : p ∨ ¬p := Classical.em p\n"}
    for name, text in texts.items():
        tree.write(f"{name}.lean", text)
    tree.write("OUTS", "One.lean\nTwo.lean\nWrong.lean\n")
    tree.write("Wrong.lean", elab_final.VERDICTS["Wrong.lean"][0])

    def made(folder, name):
        return {path.name: path.read_bytes() for path in sorted((tree.folder / folder).glob(f"{name}.*"))}
    for folder in ("plain", "first", "second", "all"):
        (tree.folder / folder).mkdir()
    for name in texts:
        expect(f"{name}: written without --kept", tree.run("-o", f"plain/{name}.olean", f"{name}.lean").returncode == 0
               and f"{name}.olean" in made("plain", name))
    for folder in ("first", "second"):
        for name in texts:
            lines, status, summary, verdicts = tree.told("--kept", "-o", f"{folder}/{name}.olean", f"{name}.lean")
            about = next((line for line in lines if "moduleFile" in line), {})
            expect(f"{name}, {folder} run: the module file's line says whether kept proofs were believed {about.get('overKept')}",
                   "moduleFile" in about and about.get("overKept", False) == ("importedKept" in summary)
                   and not schemas["elab-report-0.1.schema.json"].errors(about))
            expect(f"{name}, {folder} run with --kept: status 0 ({status}), the same files {sorted(made(folder, name))}",
                   status == 0 and made(folder, name) == made("plain", name))
    expect(f"second run: proofs kept before are believed {summary}", summary.get("importedKept", 0) > 0)
    for turn in ("first", "second"):
        _, last, status, said = files_of(tree, "--kept", "--all", "OUTS", "-o", "all")
        expect(f"a list, {turn} time: status 1 ({status}), two module files {last}", status == 1 and last.get("moduleFiles") == 2)
        expect(f"a list, {turn} time: the same files, none for the wrong one",
               all(made("all", name) == made("plain", name) for name in texts) and not made("all", "Wrong"))
    expect("the list believed proofs", last.get("filesOverKept", 0) > 0)
    (tree.folder / "all/One.olean").write_text("mine")
    run = tree.run("--kept", "-o", "all/One.olean", "One.lean")
    expect(f"another file in the module file's place: status 4 ({run.returncode}), it stays", run.returncode == 4
           and (tree.folder / "all/One.olean").read_text() == "mine")


def main():
    resource.setrlimit(resource.RLIMIT_CORE, (1, 1))   # (as elab_all.py)
    os.umask(0o022)   # (a store that others can write is not believed)
    parser = argparse.ArgumentParser(description=__doc__)
    for option in ("--seeds", "--lean", "--gforth"):
        parser.add_argument(option, required=True)
    parser.add_argument("--part", choices=("same", "default", "modules", "store", "closed", "list", "twins", "output"), help="this part alone; without it all")
    options = parser.parse_args()
    options.lean = str(pathlib.Path(options.lean).resolve())
    schemas = {name: schema_subset.Validator(json.loads((ROOT / "schemas" / name).read_text()))
               for name in ("elab-all-0.1.schema.json", "elab-report-0.1.schema.json")}
    failures = []

    def expect(what, passed):
        print(f"{'ok' if passed else 'FAILED'}: {what}", flush=True)
        failures.extend([] if passed else [what])

    settled(ROOT)
    with tempfile.TemporaryDirectory() as name:
        folder = pathlib.Path(name)
        parts = {"same": lambda tree: same(expect, tree, schemas), "modules": lambda tree: modules(expect, tree),
                 "default": lambda tree: default(expect, tree),
                 "store": lambda tree: store(expect, tree, options, folder / "away"),
                 "closed": lambda tree: closed(expect, tree),
                 "list": lambda tree: lists(expect, tree, schemas), "twins": lambda tree: twins(expect, tree),
                 "output": lambda tree: output(expect, tree, schemas)}
        for part in [options.part] if options.part else parts:
            parts[part](Kept(folder / part, options))
    print(f"elab_kept: {len(failures)} failures")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
