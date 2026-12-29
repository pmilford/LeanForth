#!/usr/bin/env python3
"""bin/leanforth elab --jobs N with one file: its imports checked on N processors (ADR 0031; make test-elab-parallel SEED=DIR).

  python3 tests/elab/elab_parallel.py --seeds DIR --lean LEAN --gforth GFORTH [--part right|refused|lost|kept]

The report of a file is the same, byte for byte, for N = 1, 2 and 4: of right files (right), of files over a wrong theorem of an
import, the first, a middle and the last one (refused), when a helper dies, is stopped or sends half a message (lost), and with
--kept, in the first and in the next run, with the same file of kept proofs (kept). Each part runs in a copy of the tree (bin,
scripts, src) in which a helper has 7 steps and not 400, so that a small file has many helpers; it writes how many steps the
helpers found and how often the walk was made again, which shows that they were there."""
import argparse
import pathlib
import resource
import shutil
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tests" / "elab"))
import elab_kept  # noqa: E402

LINKS = 40
# A step of the chain rests on the one before. The wrong one is right in form, and Lean's own switch takes it unchecked.
HEAD = """set_option debug.skipKernelTC true
universe u
inductive Tree (α : Type u) where
  | leaf | node (l : Tree α) (x : α) (r : Tree α)
inductive Rose where
  | mk (l : List Rose)
mutual
inductive Ev : Nat → Prop
  | z : Ev 0 | s {n} : Od n → Ev (n + 1)
inductive Od : Nat → Prop
  | s {n} : Ev n → Od (n + 1)
end
def f (n : Nat) : Nat := n + 1
theorem set_eq (p q : Nat → Prop) (h : ∀ n, p n ↔ q n) : p = q := funext fun n => propext (h n)
theorem mem (p : Prop) : p ∨ ¬ p := Classical.em p
theorem step (p : Prop) (h : p) : p := h
unsafe def loose (n : Nat) : Nat := unsafeCast n
theorem t0 : f 0 = 1 ∧ (1 = 1 ∨ Ev 0) := ⟨rfl, .inr .z⟩
"""


def chain(wrong=None):
    """The module's text; the theorem t`wrong` has a proof of another statement."""
    text = HEAD
    for k in range(1, LINKS):
        proof = f"⟨rfl, (fun (_ : f {k - 1} = {k}) => .inr .z) t{k - 1}.1⟩"
        if k == wrong:
            proof = f"⟨rfl, (fun (_ : f {k - 1} = {k}) => absurd (by decide +kernel : 1 = 2) (by decide)) t{k - 1}.1⟩"
        text += f"theorem t{k} : f {k} = {k + 1} ∧ (1 = 1 ∨ Ev 0) := {proof}\n"
    return text


LAST = f"theorem mine : f {LINKS - 1} = {LINKS} := t{LINKS - 1}.1\n"
RIGHT = {"Chain.lean": LAST + "theorem sets (p : Nat → Prop) : p = p := set_eq p p fun _ => Iff.rfl\ntheorem any (p : Prop) : p ∨ ¬ p := mem p\n"
                       "noncomputable def size (t : Tree Nat) : Nat := t.rec 0 fun _ _ _ a b => a + b + 1\nnoncomputable def roses (r : Rose) : Nat := r.rec "
                       "(motive_1 := fun _ => Nat) (motive_2 := fun _ => Nat) (fun _ n => n + 1) 0 (fun _ _ a b => a + b)\n",
         "Loose.lean": "unsafe def mineToo (n : Nat) : Nat := loose n\n" + LAST,
         # Its code says which open numbers its process has: no pipe of a helper's, so the same for every N (ADR 0031 D9, F1).
         "Held.lean": "def held : IO Unit := do\n  let mut open' := []\n  for i in [3:100] do\n"
                      "    if ← System.FilePath.pathExists s!\"/proc/self/fd/{i}\" then open' := i :: open'\n"
                      "  IO.println s!\"the file's process has {open'}\"\n#eval held\n" + LAST}
WRONG = {"First": 1, "Middle": LINKS // 2, "Last": LINKS - 1}

# What the copy of the tree has otherwise: small chunks, and a line for each walk in the file that the environment names.
AHEAD = "src/bridge/ahead.fs"
CHUNK = ("\n400 constant ahead-steps\n", "\n7 constant ahead-steps\n")
WALKED = "  ahead-refused? if 1 ah ah-again +! execute else drop then ;"
SAYS = (WALKED, WALKED[:-2] + """
  s" LEANFORTH_TEST_WALKS" getenv w/o open-file throw {: f :}  f file-size throw f reposition-file throw
  ah ah-again @ 0 <# bl hold #s #> f write-file throw  ah ah-told @ 0 <# #s #> f write-line throw  f close-file throw ;""")
# The first helper says how many names /proc/self/fd has: 0 to 2, both ends of a pipe of Gforth's own, the pipe of its message, the
# folder itself, "." and ".."; so none by which its maker's message goes (ADR 0031 D11; with that one there are 10).
HELD = "9"
WORKS = (": chunk-work ( k slab -- )\n", """: held# ( -- n )
  s" /proc/self/fd" open-dir throw {: d :} 0 begin pad 200 d read-dir throw nip while 1+ repeat d close-dir throw ;
: held-told ( -- )
  held# s" LEANFORTH_TEST_HELD" getenv w/o create-file throw {: f :}  0 <# #s #> f write-file throw  f close-file throw ;
: chunk-work ( k slab -- )
  over 0= if held-told then
""")
# A helper of the second chunk that goes wrong as the environment says. (The time by the clock is 3 seconds there.)
WORK = "  chunk-new dup ['] chunk-work ah ah-copies copy-start ok? if drop exit then\n"
SPOILS = (": chunk-new ( -- k )", """: spoiled ( c-addr u -- flag ) s" LEANFORTH_TEST_SPOIL" getenv compare 0= ;
get-order lf-lib-private order+
: signalled ( n -- ) 0 39 call-1 swap 62 call-2 drop ;
: spoiled-work ( k slab -- )
  over 1 <> if chunk-work exit then
  s" killed" spoiled if 9 signalled then  s" stopped" spoiled if 19 signalled then
  tuck chunk-work  s" cut" spoiled if -8 swap slab-used +! else drop then ;
set-order
: chunk-new ( -- k )""")
SPOILED = [SPOILS, (WORK, WORK.replace("chunk-work", "spoiled-work")),
           (": helper-seconds ( -- n ) 600 ;", ": helper-seconds ( -- n ) 3 ;")]


class Parallel(elab_kept.Kept):
    """A folder with the modules, and a copy of the tree with small chunks."""

    def __init__(self, folder, options, edits=()):
        program = folder / "program"
        for part in ("bin", "scripts", "src"):
            shutil.copytree(ROOT / part, program / part, symlinks=True)
        text = (program / AHEAD).read_text()
        for old, new in (CHUNK, SAYS, WORKS, *edits):
            assert text.count(old) == 1, f"{AHEAD} has not once: {old}"
            text = text.replace(old, new)
        (program / AHEAD).write_text(text)
        super().__init__(folder / "files", options, program)
        self.walks = folder / "walks"
        self.environment["LEANFORTH_TEST_WALKS"] = str(self.walks)
        self.held = folder / "held"
        self.environment["LEANFORTH_TEST_HELD"] = str(self.held)
        self.compiled("Chain0", chain())
        for file, body in RIGHT.items():
            self.write(file, "import Chain0\n" + body)

    def wrongs(self):
        for module, k in WRONG.items():
            self.compiled(module, chain(k))
            self.write(f"Over{module}.lean", f"import {module}\n" + LAST)
        return [f"Over{module}.lean" for module in WRONG]

    def report(self, jobs, *arguments, **more):
        """(status, all that is printed), and [(walks made again, steps the helpers found)] of the run."""
        self.walks.write_text("")
        self.environment |= more
        run = self.run("--jobs", str(jobs), *arguments)
        return (run.returncode, run.stdout), [tuple(map(int, line.split())) for line in self.walks.read_text().splitlines()]


def same(expect, tree, file, status, again, jobs=(2, 4), way="--final"):
    """The report with helpers is the one without, and helpers there were."""
    alone, walks = tree.report(1, way, file)
    expect(f"{file} {way}: status {status} ({alone[0]}) without helpers {walks}", alone[0] == status and not walks)
    for n in jobs:
        run, walks = tree.report(n, way, file)
        expect(f"{file} {way} --jobs {n}: the same report", run == alone)
        expect(f"{file} {way} --jobs {n}: helpers found steps, walks made again {again} {walks}",
               len(walks) == 1 and walks[0][0] == again and walks[0][1] > 0)
        held = tree.held.read_text()
        expect(f"{file} {way} --jobs {n}: a helper holds no pipe of its maker's ({held} descriptors)", held == HELD)
    return alone[1]


def right(expect, folder, options):
    tree = Parallel(folder, options)
    for file in RIGHT:
        text = same(expect, tree, file, 0, 0)
        expect(f"{file}: mine is accepted", "mine: accepted" in text)
        if file == "Held.lean":
            told = [line for line in text.splitlines() if "the file's process has [" in line]
            expect(f"the file's code sees its own open numbers {told}", len(told) == 1 and "[]" not in told[0])
        if file == "Chain.lean":
            expect("all three axioms are named", all(axiom in text for axiom in ("propext", "Classical.choice", "Quot.sound")))
    for arguments, says in {("--jobs", "2", "Chain.lean"): "--jobs goes with --final, --kept or a list", ("--final", "--jobs", "0", "Chain.lean"): "usage"}.items():
        run = tree.run(*arguments)
        expect(f"{' '.join(arguments)}: status 4 ({run.returncode}), {says}",
               run.returncode == 4 and says in run.stdout + run.stderr and "accepted" not in run.stdout)


def refused(expect, folder, options):
    tree = Parallel(folder, options)
    for file in tree.wrongs():
        text = same(expect, tree, file, 1, 1, jobs=(4,) if file == "OverFirst.lean" else (2, 4))
        expect(f"{file}: the wrong import is named", "LeanForth's kernel rejected" in text and "mine: accepted" not in text)


def lost(expect, folder, options):
    tree = Parallel(folder, options, SPOILED)
    alone, _ = tree.report(1, "--final", "Chain.lean", LEANFORTH_TEST_SPOIL="")
    whole = tree.report(2, "--final", "Chain.lean")[1]
    expect(f"a right run {alone[0]}", alone[0] == 0 and whole and whole[0][1] > 7)
    for how in ("killed", "stopped", "cut"):
        run, walks = tree.report(2, "--final", "Chain.lean", LEANFORTH_TEST_SPOIL=how)
        expect(f"a helper {how}: the same report", run == alone)
        expect(f"a helper {how}: its 7 steps are checked by the first process {walks} {whole}",
               walks == [(0, whole[0][1] - 7)])


def kept(expect, folder, options):
    tree = Parallel(folder, options)
    tree.wrongs()
    elab_kept.settled(tree.program)
    for file, status, again in (("Chain.lean", 0, 0), ("OverMiddle.lean", 1, 1)):
        runs, stores = {}, {}
        for n in (1, 4):
            tree.store.unlink(missing_ok=True)
            first, walks = tree.report(n, "--kept", file)
            stores[n] = tree.store.read_bytes()
            runs[n] = first, tree.report(n, "--kept", file)[0]
            expect(f"{file} --kept --jobs {n}: status {status} ({first[0]}), helpers {walks}",
                   first[0] == status and (len(walks) == 1 and walks[0][0] == again and walks[0][1] > 0 if n > 1 else not walks))
        expect(f"{file} --kept: the same reports, in the first and the next run", runs[1] == runs[4])
        expect(f"{file} --kept: the same file of kept proofs, {len(stores[1])} bytes", stores[1] == stores[4])


PARTS = {"right": right, "refused": refused, "lost": lost, "kept": kept}


def main():
    resource.setrlimit(resource.RLIMIT_CORE, (1, 1))   # (as elab_all.py)
    parser = argparse.ArgumentParser(description=__doc__)
    for option in ("--seeds", "--lean", "--gforth"):
        parser.add_argument(option, required=True)
    parser.add_argument("--part", choices=PARTS, help="this part alone; without it all")
    options = parser.parse_args()
    options.lean = str(pathlib.Path(options.lean).resolve())
    failures = []

    def expect(what, passed):
        print(f"{'ok' if passed else 'FAILED'}: {what}", flush=True)
        failures.extend([] if passed else [what])

    with tempfile.TemporaryDirectory() as name:
        for part in [options.part] if options.part else PARTS:
            PARTS[part](expect, pathlib.Path(name) / part, options)
    print(f"elab_parallel: {len(failures)} failures")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
