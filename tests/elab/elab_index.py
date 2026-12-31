#!/usr/bin/env python3
"""bin/leanforth elab by the index beside the seeds (docs/adr/0036-seed-index.md; make test-elab-index SEED=DIR).

  python3 tests/elab/elab_index.py --seeds DIR --lean LEAN --gforth GFORTH

The seeds of DIR are linked into a folder of the test's own, never written, and scripts/make-seeds.sh --index makes the index
there, twice the same bytes, those that LeanForth knows. A file with proofs and a wrong one then has the same report and the same
status by the index as with the seeds read whole: with no index, one cut short, one with a changed byte, one of a seed of another
size or of the same size, and one that is right for other seeds but not the one that LeanForth knows; each time standard error
says why. So has a file with a name of the same hash as one of Lean's functions; runs with and without the index share one file of
kept proofs. --final reads by it as well, and its list is the same with it and without. The maker refuses a folder without seeds and leaves an index alone when a seed is wrong.
"""
import argparse, os, pathlib, subprocess, sys, tempfile

from elab_corpus import ROOT, toolchain

SEEDS = ("init.seed", "std.seed", "lean.seed")
STRANGE = " with other seeds"   # after each "accepted" of such a run
NOT_THE_FILES = ("time", "no checked proof is kept", "the list of good module files is kept")
WHOLE = "leanforth: the seeds are read whole, which takes longer: "
FILE = """theorem two (a b : Nat) (h : a = b) : b = a := by simp [h]
theorem three (a b : Nat) : a + b = b + a := by omega
theorem wrong : 1 + 1 = 3 := by decide
#print axioms two
example : ∃ x : Nat, x * x = 49 := ⟨7, by decide⟩
"""
NAMED = """@[noinline] def nmgeoqxopjfhjbvbs9Ge3FxO (n : Nat) : Nat := n + 1
#eval nmgeoqxopjfhjbvbs9Ge3FxO 3
theorem ok : nmgeoqxopjfhjbvbs9Ge3FxO 1 = 2 := rfl
theorem two (a b : Nat) (h : a = b) : b = a := by simp [h]
theorem three (a b : Nat) : a + b = b + a := by omega
"""


class Runs:
    """Runs of bin/leanforth in one folder, and what of them was not as it must be."""

    def __init__(self, options, folder):
        self.folder, self.bad = folder, []
        self.environment = {**os.environ, "GFORTH": options.gforth, "LEANFORTH_KEPT": str(folder / "kept"),
                            "LEAN_PATH": str(toolchain(options.lean) / "lib" / "lean")}
        (folder / "file.lean").write_text(FILE)

    def make(self, folder):
        return subprocess.run([ROOT / "scripts" / "make-seeds.sh", "--index", folder], env=self.environment, text=True,
                              timeout=600, stdout=subprocess.PIPE, stderr=subprocess.STDOUT).returncode

    def elab(self, folder, *arguments, file="file.lean"):
        """(status, the report without its times and the lines of --kept, what standard error says of the seeds)."""
        run = subprocess.run([ROOT / "bin" / "leanforth", "elab", "--seeds", folder, *arguments, file], text=True,
                             cwd=self.folder, env=self.environment, timeout=900, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        report = [line for line in run.stdout.splitlines() if not line.startswith(NOT_THE_FILES)]
        return run.returncode, report, [line for line in run.stderr.splitlines() if "seeds" in line]

    def want(self, what, holds):
        print(f"{what}: {'as wanted' if holds else 'FAILED'}", flush=True)
        if not holds:
            self.bad.append(what)


def linked(folder, seeds):
    """A folder with links to the seeds."""
    folder.mkdir()
    for name in SEEDS:
        (folder / name).symlink_to(seeds / name)
    return folder


def changed(path, text):
    """TEXT in the place of a file or link, which is not written through."""
    path.unlink()
    path.write_bytes(text)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for option in ("--seeds", "--lean", "--gforth"):
        parser.add_argument(option, required=True)
    options = parser.parse_args()
    seeds = pathlib.Path(options.seeds).resolve()
    with tempfile.TemporaryDirectory() as name:
        folder = pathlib.Path(name)
        runs, own = Runs(options, folder), linked(folder / "seeds", seeds)
        index = own / "seeds.index"
        status, report, said = runs.elab(own, "--no-kept")
        runs.want("no index: read whole", status == 1 and said == [WHOLE + "there is no index beside them; scripts/make-seeds.sh --index DIR makes it"])
        (folder / "list").write_text("file.lean\n")
        missing = said

        def separate(what, why):
            """Said once by the run, and not in the text of a file, which has a process of its own."""
            run = runs.elab(own, "--no-kept", "--separate", "--json", "--all", file="list")
            text = "".join(run[1])
            runs.want(what, run[0] == 1 and '"status":1' in text and "read whole" not in text and run[2] == why)

        separate("no index, --separate", missing)
        runs.want("the index is made", runs.make(own) == 0)
        right = index.read_bytes()
        runs.want("made again, the same bytes", runs.make(own) == 0 and index.read_bytes() == right)

        def alike(what, why, *arguments, strange=False):
            """The first run's report; with strange seeds after a line that says so (elab_seeds.py has the rest)."""
            code, lines, told = runs.elab(own, *arguments)
            others = [line for line in lines if line.startswith("OTHER SEEDS: ")]
            rest = [line for line in lines if line not in others]
            runs.want(what, len(others) == strange == any(STRANGE in line for line in rest)
                      and (code, [line.replace(STRANGE, "") for line in rest], told)
                      == (status, report, [WHOLE + why] if why else []))

        alike("by the index", None, "--no-kept")
        separate("by the index, --separate", [])
        alike("by the index, --kept", None, "--kept")
        alike("by the index, --kept again", None, "--kept")
        # A definition whose name has the murmur64a hash of Lean.Name.mkStr1, a function of the index.
        (folder / "named.lean").write_text(NAMED)
        by_index = runs.elab(own, "--no-kept", file="named.lean")
        runs.want("a name with the hash of one of Lean's", by_index[0] == 0 and not by_index[2])
        index.unlink()
        whole = runs.elab(own, "--no-kept", file="named.lean")
        runs.want("the same with the seeds read whole", whole[:2] == by_index[:2])
        index.write_bytes(right)
        believed = lambda run: any("kept proofs were believed" in line for line in run[1])
        first = runs.elab(own, "--kept", file="named.lean")
        index.unlink()
        second = runs.elab(own, "--kept", file="named.lean")
        index.write_bytes(right)
        runs.want("proofs kept by a run with the index serve one without it",
                  first[0] == second[0] == 0 and not believed(first) and believed(second))
        damaged = "the index beside them is damaged"
        changed(index, right[:-1])
        alike("cut short", damaged, "--no-kept")
        changed(index, right[:9000000] + bytes([right[9000000] ^ 1]) + right[9000001:])
        alike("one byte changed", damaged, "--no-kept")
        changed(index, right)
        other = "they are not the ones this index was made from, which are those of pinned Lean"
        text = (seeds / "std.seed").read_bytes()
        head, _, rest = text.partition(b"\n")
        changed(own / "std.seed", head + b" \n" + rest)
        runs.want("a seed of another size", runs.elab(own, "--no-kept")[2][:1] == [WHOLE + other])
        # The same size, other bytes: the unit in the first line, which nothing reads.
        changed(own / "std.seed", head[:-1] + bytes([head[-1] ^ 1]) + b"\n" + rest)
        alike("a seed of the same size, --kept", other, "--kept", strange=True)
        alike("a seed of the same size, --no-kept", other, "--no-kept", strange=True)
        separate("a seed of the same size, --separate", [WHOLE + other])
        runs.want("an index of those seeds is made", runs.make(own) == 0 and index.read_bytes() != right)
        alike("right for those seeds, not the one known",
              "the index beside them is not the one that this LeanForth knows", "--no-kept", strange=True)
        changed(index, right)
        changed(own / "std.seed", text)
        rested, whole = folder / "rested", folder / "rested-whole"
        final = runs.elab(own, "--final", "--rested-on", rested)
        runs.want("--final by it: the status, and no word on it", final[0] == status and not final[2])
        changed(index, right[:9000000] + bytes([right[9000000] ^ 1]) + right[9000001:])
        final = runs.elab(own, "--final", "--rested-on", whole)
        runs.want("--final with a changed one: the same status, and why it is not used", final[0] == status and final[2] == [WHOLE + damaged])
        changed(index, right)
        runs.want("its list is the same with it and without, and does not name it",
                  rested.read_text() == whole.read_text() and "seeds.index" not in rested.read_text())
        runs.want("a wrong seed: the maker leaves the index", (changed(own / "std.seed", b"no seed\n"), runs.make(own))[1] != 0
                  and index.read_bytes() == right)
        (folder / "empty").mkdir()
        runs.want("a folder without seeds", runs.make(folder / "empty") != 0 and not list((folder / "empty").iterdir()))
    print(f"elab index: {len(runs.bad)} failures")
    return 1 if runs.bad else 0


if __name__ == "__main__":
    sys.exit(main())
