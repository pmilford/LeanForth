#!/usr/bin/env python3
"""bin/leanforth run against pinned Lean's #eval on tests/il/fixtures (an end-to-end test).

  python3 tests/il/run-fixtures.py

Runs each case of tests/il/fixtures/run.expected (scripts/il_fixtures.py made it from Run.lean) with
`bin/leanforth run --seed tests/il/fixtures/run.seed NAME ARG...` and compares the output with what
pinned Lean printed. A case whose run stops at a runtime word not written yet (the stub runtime of
tests/il/stub-rt.fs until part P1 lands) is counted as such, not as a failure; any other difference,
or a run that stops for another reason, fails. Exit 0 when no case fails, 1 otherwise.
"""
import json
import pathlib
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent.parent
FIX = ROOT / "tests/il/fixtures"


def cases():
    lines = (FIX / "run.expected").read_text(encoding="utf-8").splitlines()
    for case, want in zip(lines[0::2], lines[1::2]):
        assert case.startswith("case ") and want.startswith("want "), (case, want)
        yield case[5:].split("\t"), json.loads(want[5:])


def main():
    agree = missing = 0
    failed = []
    for args, want in cases():
        run = subprocess.run([str(ROOT / "bin/leanforth"), "run", "--seed", str(FIX / "run.seed"), *args],
                             capture_output=True, text=True)
        got = run.stdout.rstrip("\n")
        if run.returncode == 0 and got == want:
            agree += 1
        elif "runtime word not yet written" in run.stdout + run.stderr:
            missing += 1
        else:
            failed.append(f"{' '.join(args)}: want {want!r}, got {got!r} (exit {run.returncode}) {run.stderr[-300:]}")
    print(f"run-fixtures: {agree} agree with pinned Lean, {missing} need runtime words not written yet, "
          f"{len(failed)} fail")
    for f in failed:
        print("  " + f)
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
