#!/usr/bin/env python3
"""bin/leanforth elab --kept looks at every module file in every run (docs/adr/0039-checked-module-files.md; make test-elab-checked SEED=DIR).

  python3 tests/elab/elab_checked.py --seeds DIR --lean LEAN --gforth GFORTH

The list of module files that an earlier run found good holds for mapped files alone, and no run maps one (ADR 0038, switched off). So no
report of a second run, of one file or of a list, says that a module was not looked at, and no list is kept. The tests of the list at work,
a forged one among them, are this file as it was at e60c395f0.
"""
import argparse, os, pathlib, subprocess, sys, tempfile

from elab_corpus import ROOT, toolchain

WORDS = ("not looked at again", "modulesBelieved", "modulesFrom", "list of good module files")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for option in ("--seeds", "--lean", "--gforth"):
        parser.add_argument(option, required=True)
    options = parser.parse_args()
    seeds, bad = str(pathlib.Path(options.seeds).resolve()), []
    with tempfile.TemporaryDirectory() as name:
        folder = pathlib.Path(name)
        environment = {**os.environ, "GFORTH": options.gforth, "LEANFORTH_KEPT": str(folder / "kept"),
                       "LEAN_PATH": str(toolchain(options.lean) / "lib" / "lean")}
        (folder / "plain.lean").write_text("theorem b_one (a b : Nat) (h : a = b) : b = a := by simp [h]\n")
        (folder / "list").write_text("plain.lean\n")
        for turn in ("first", "second"):
            for way in (("plain.lean",), ("--json", "plain.lean"), ("--all", "list"), ("--json", "--all", "list")):
                run = subprocess.run([ROOT / "bin" / "leanforth", "elab", "--seeds", seeds, "--kept", *way], text=True, cwd=folder,
                                     env=environment, timeout=1800, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
                said = run.stdout
                holds = run.returncode == 0 and not any(word in said for word in WORDS)
                if turn == "second" and "--json" in way:   # (kept proofs are believed all the same: the file is used)
                    holds = holds and ("importedKept" in said or "libraryKept" in said)
                print(f"{turn} turn, --kept {' '.join(way)}: {'as wanted' if holds else 'FAILED'}", flush=True)
                if not holds:
                    print(said, flush=True)
                    bad.append(way)
    print(f"elab checked: {len(bad)} failures")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
