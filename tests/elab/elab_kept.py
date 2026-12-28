#!/usr/bin/env python3
"""bin/leanforth elab --kept, proofs of the imports kept between runs (docs/user/ELAB.md; make test-elab-kept SEED=DIR).

  python3 tests/elab/elab_kept.py --seeds DIR --lean LEAN --gforth GFORTH [--part same|default|modules|store|list|twins|output]

same: a file's verdicts, axioms and status are those of a plain run, in its first run and in the next ones.
default: a run without a switch is that with --kept; where it cannot answer, that with --no-kept.
modules: module files that are wrong, changed, or of the same names with other contents (the attack files of ADR 0029).
store: a file of kept proofs that is damaged, another LeanForth's, or written by the Lean file's own code; where it is.
list: --all --kept: a list's verdicts in its first and next runs, one and two files at a time, two lists at once, killed ones.
twins: one theorem in two modules, reached by different files of a list: its axioms and its day.
output: -o beside --kept: the module files of a run without it."""
import argparse
import json
import os
import pathlib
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


def default(expect, tree):
    """Without a switch: the run is the one of --kept, and what that cannot answer the run of --no-kept answers."""
    tree.write("Good.lean", elab_final.VERDICTS["Good.lean"][0])
    first = tree.run(DEFAULT, "Good.lean")
    expect(f"the first run keeps proofs {first.returncode}", first.returncode == 0 and "the checked proofs are kept for the next run in " in first.stdout)
    second, asked = tree.run(DEFAULT, "Good.lean"), tree.run("--kept", "Good.lean")
    expect("the second believes them, and is the run with --kept",
           second.returncode == 0 and "development run: " in second.stdout and second.stdout == asked.stdout)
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
    for more in ((), ("--json",)):
        plain, run = tree.run(*more, "Two.lean"), tree.run(DEFAULT, *more, "Two.lean")
        expect(f"two proofs over different axioms {more}: the report and status of the plain run ({run.returncode})",
               (run.returncode, run.stdout) == (plain.returncode, plain.stdout) and "g" in run.stdout)
        expect("and why it was made again is said beside the report",
               "two of its modules may prove one theorem over different axioms; checking again without kept proofs" in run.stderr)
    for name in ("plain", "default"):
        (tree.folder / name).mkdir()
    plain = tree.run("-o", "plain/Two.olean", "Two.lean")
    run = tree.run(DEFAULT, "--jobs", "2", "-o", "default/Two.olean", "Two.lean")
    expect(f"so with -o and --jobs: the same status ({run.returncode}) and module file", run.returncode == plain.returncode == 0
           and (tree.folder / "default/Two.olean").read_bytes() == (tree.folder / "plain/Two.olean").read_bytes())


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


def store(expect, tree, options, away):
    tree.write("Sure.lean", SURE)
    tree.write("Good.lean", elab_final.VERDICTS["Good.lean"][0])
    first = tree.kept("Good.lean")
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
    # Another copy of LeanForth, with one byte of a source file changed after it was made.
    program = away / "another"
    for part in ("bin", "scripts", "src"):
        shutil.copytree(ROOT / part, program / part, symlinks=True)
    source = program / "src/kernel/whnf.fs"
    elab_final.one_byte(source, b"\\ ", b"\\\t")
    other = Kept(away / "there", options, program)
    other.store.write_bytes(tree.store.read_bytes())
    summary = other.kept("Good.lean")[2]
    expect(f"LeanForth's source changed just now: nothing is read, nothing is kept {summary.get('keptNotUsed')}",
           "its own" in summary.get("keptNotUsed", "").replace("LeanForth's own", "its own") and "importedKept" not in summary)
    time.sleep(5)
    summary = other.kept("Good.lean")[2]
    expect(f"another LeanForth's proofs are not believed {summary.get('keptNotUsed')}",
           "another LeanForth" in summary.get("keptNotUsed", "") and "importedKept" not in summary)
    expect("its own are, in the next run", other.kept("Good.lean")[2].get("importedKept", 0) > 0)
    # The file's own code writes the store while it runs: this run does not see it, and the next one's store is sound.
    tree.kept("Sure.lean")
    tree.write("Writes.lean", f'#eval IO.FS.writeFile "{tree.store}" "gone"\n' + SURE)
    tree.kept("Good.lean")
    _, status, summary, verdicts = tree.kept("Writes.lean")
    expect(f"the file's code writes over the store: no effect on this run {summary}",
           status == 0 and verdicts["sure"][0] == "accepted" and summary.get("importedKept", 0) > 0)
    expect("what it wrote stays, as it is no store, and the next run says so", tree.store.read_text() == "gone"
           and tree.kept("Sure.lean")[1] == 4)
    tree.store.unlink()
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
    expect(f"a file's code writes over the store: no effect on this list {last}",
           now == 0 and last.get("filesOverKept", 0) >= 2 and said["A1.lean"] == wanted["A1.lean"])
    expect("nor is the file that it left there written over", tree.store.read_text() == "gone"
           and tree.run("--kept", "--all", "FORGED").returncode == 4)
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
    parser.add_argument("--part", choices=("same", "default", "modules", "store", "list", "twins", "output"), help="this part alone; without it all")
    options = parser.parse_args()
    options.lean = str(pathlib.Path(options.lean).resolve())
    schemas = {name: schema_subset.Validator(json.loads((ROOT / "schemas" / name).read_text()))
               for name in ("elab-all-0.1.schema.json", "elab-report-0.1.schema.json")}
    failures = []

    def expect(what, passed):
        print(f"{'ok' if passed else 'FAILED'}: {what}", flush=True)
        failures.extend([] if passed else [what])

    with tempfile.TemporaryDirectory() as name:
        folder = pathlib.Path(name)
        parts = {"same": lambda tree: same(expect, tree, schemas), "modules": lambda tree: modules(expect, tree),
                 "default": lambda tree: default(expect, tree),
                 "store": lambda tree: store(expect, tree, options, folder / "away"),
                 "list": lambda tree: lists(expect, tree, schemas), "twins": lambda tree: twins(expect, tree),
                 "output": lambda tree: output(expect, tree, schemas)}
        for part in [options.part] if options.part else parts:
            parts[part](Kept(folder / part, options))
    print(f"elab_kept: {len(failures)} failures")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
