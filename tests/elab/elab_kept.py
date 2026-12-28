#!/usr/bin/env python3
"""bin/leanforth elab --kept, proofs of the imports kept between runs (docs/user/ELAB.md; make test-elab-kept SEED=DIR).

  python3 tests/elab/elab_kept.py --seeds DIR --lean LEAN --gforth GFORTH [--part same|modules|store]

same: a file's verdicts, axioms and status are those of a plain run, in its first run and in the next ones.
modules: module files that are wrong, changed, or of the same names with other contents (the attack files of ADR 0029).
store: a file of kept proofs that is damaged, another LeanForth's, or written by the Lean file's own code; where it is."""
import argparse
import json
import os
import pathlib
import resource
import shutil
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
NONE = ("Wrong.lean", "Exits.lean", "Half.lean")   # no line for a declaration in a plain run
SURE = "theorem sure (a b c : Nat) : a + b + c = a + (b + c) := Nat.add_assoc a b c\n"


class Kept(elab_final.Tree):
    """The folder of elab_final.py's tests, with a file of kept proofs."""

    def __init__(self, folder, options, program=ROOT):
        super().__init__(folder, options, program)
        self.store = folder / "kept.bin"
        self.environment = {"LEANFORTH_KEPT": str(self.store)}

    def write(self, file, text):
        (self.folder / file).write_text(text)

    def run(self, *arguments):
        environment = {key: value for key, value in os.environ.items() if key not in ("LEAN_PATH", "LEANFORTH_KEPT")}
        environment |= {"GFORTH": self.options.gforth} | self.environment
        return subprocess.run(
            [self.program / "bin" / "leanforth", "elab", "--seeds", str(self.folder / "seeds"), "--lean-path",
             f"{self.folder / 'lib'}:{self.library}", *arguments],
            cwd=self.folder, env=environment, capture_output=True, text=True, stdin=subprocess.DEVNULL)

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
    for says in (" proofs kept from earlier runs", "development run: ", "For the final check: elab --final FILE",
                 "the checked proofs are kept for the next run in "):
        expect(f"as text it says '{says}'", says in run.stdout and run.returncode == 0)
    run = tree.run("--final", "Good.lean")
    expect("a final run believes none", run.returncode == 0 and "kept" not in run.stdout and "all checked in this run" in run.stdout)
    run = tree.run("Good.lean")
    expect("nor does a run without the switch", run.returncode == 0 and "kept" not in run.stdout)
    for args, says in {("--final",): "--kept is not given with --final", ("--trust-imports",): "--kept is not given with --trust-imports",
                       ("--times",): "--kept is not given with --times", ("--jobs", "2"): "options of a list",
                       ("--separate",): "options of a list"}.items():
        run = tree.run("--kept", *args, "Good.lean")
        expect(f"--kept {' '.join(args)}: status 4 ({run.returncode}), {says}",
               run.returncode == 4 and says in run.stdout + run.stderr and "accepted" not in run.stdout)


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
    for what, data in {"cut off": whole[:len(whole) // 2], "empty": b"", "no store": b"theorem\n" * 1000,
                       "one bit of a row changed": whole[:middle] + b"\x81" + whole[middle + 1:]}.items():
        tree.store.write_bytes(data)
        _, status, summary, verdicts = tree.kept("Good.lean")
        expect(f"{what}: nothing is believed, one line says why {summary.get('keptNotUsed')}",
               status == 0 and verdicts == first[3] and "importedKept" not in summary and "keptNotUsed" in summary)
        expect(f"{what}: the next run has the proofs again", tree.kept("Good.lean")[2].get("importedKept") == count)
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
    _, status, summary, verdicts = tree.kept("Writes.lean")
    expect(f"the file's code writes over the store: no effect on this run {summary}",
           status == 0 and verdicts["sure"][0] == "accepted" and summary.get("importedKept", 0) > 0)
    expect("and the next run believes what this one kept", tree.kept("Sure.lean")[2].get("importedKept", 0) > 0)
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


def main():
    resource.setrlimit(resource.RLIMIT_CORE, (1, 1))   # (as elab_all.py)
    parser = argparse.ArgumentParser(description=__doc__)
    for option in ("--seeds", "--lean", "--gforth"):
        parser.add_argument(option, required=True)
    parser.add_argument("--part", choices=("same", "modules", "store"), help="this part alone; without it all three")
    options = parser.parse_args()
    options.lean = str(pathlib.Path(options.lean).resolve())
    schemas = {"elab-report-0.1.schema.json": schema_subset.Validator(
        json.loads((ROOT / "schemas/elab-report-0.1.schema.json").read_text()))}
    failures = []

    def expect(what, passed):
        print(f"{'ok' if passed else 'FAILED'}: {what}", flush=True)
        failures.extend([] if passed else [what])

    with tempfile.TemporaryDirectory() as name:
        folder = pathlib.Path(name)
        parts = {"same": lambda tree: same(expect, tree, schemas), "modules": lambda tree: modules(expect, tree),
                 "store": lambda tree: store(expect, tree, options, folder / "away")}
        for part in [options.part] if options.part else parts:
            parts[part](Kept(folder / part, options))
    print(f"elab_kept: {len(failures)} failures")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
