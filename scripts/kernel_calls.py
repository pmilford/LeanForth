#!/usr/bin/env python3
"""Hand-built declarations through Lean's kernel entry point, pinned Lean against bin/leanforth run
(translation route slice 4a; docs/development/BRIDGE.md, "Adding declarations").

Usage (from the repository root):
  python3 scripts/kernel_calls.py --make [LEAN]       # the seed and Lean's lines
  python3 scripts/kernel_calls.py --seed-dir DIR      # LeanForth's run against them

--make dumps tests/kernel-calls/KernelCalls.lean's own module into kernel-calls.seed
(scripts/dump_ir.lean --own, as scripts/il_fixtures.py does) and writes lean.expected: the lines
`lean --run` prints for `kernelCalls 0` (one per case: accepted, or refused and the exception's
constructor). --seed-dir runs `bin/leanforth run` on DIR/init.seed, DIR/std.seed, DIR/lean.seed and
kernel-calls.seed (GFORTH= as for bin/leanforth) and compares its lines with lean.expected: a line
may differ only as tests/kernel-calls/differences.txt lists (`CASE<TAB>LeanForth's line<TAB>why`),
and a listed difference that is no longer one fails too (the list stays exact). Prints the counts.
Exit 0 when all agree, 1 on a difference, a failed run or a stale entry, 2 on a usage error.
"""
import pathlib
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parents[1]
DIR = ROOT / "tests/kernel-calls"
SOURCE = DIR / "KernelCalls.lean"
SEED = DIR / "kernel-calls.seed"
EXPECTED = DIR / "lean.expected"
DIFFERENCES = DIR / "differences.txt"
sys.path.insert(0, str(ROOT / "scripts"))
import il_fixtures  # noqa: E402  (its dump and default_lean)


def case_lines(text):
    """The case lines of a run's output (NAME: ...), in order."""
    return [line for line in text.splitlines() if ": " in line and not line.startswith(('"', "leanforth"))]


def make(lean):
    if il_fixtures.dump(lean, SEED, SOURCE, "--own"):
        return 1
    main = SOURCE.read_text(encoding="utf-8") + "\nunsafe def main : IO Unit := IO.println (kernelCalls 0)\n"
    scratch = DIR / ".KernelCallsMain.lean"
    scratch.write_text(main, encoding="utf-8")
    try:
        run = subprocess.run([lean, "--run", str(scratch)], capture_output=True, text=True, cwd=ROOT)
    finally:
        scratch.unlink()
    lines = case_lines(run.stdout)
    if run.returncode or not run.stdout.rstrip().endswith("done") or not lines:
        sys.stderr.write(run.stdout + run.stderr)
        return 1
    EXPECTED.write_text("\n".join(lines) + "\n", encoding="utf-8")
    print(f"kernel_calls: {len(lines)} cases, seed {SEED.stat().st_size} bytes")
    return 0


def differences():
    listed = {}
    for line in DIFFERENCES.read_text(encoding="utf-8").splitlines():
        if line.strip() and not line.startswith("#"):
            case, ours, _why = line.split("\t")
            listed[case] = ours
    return listed


def compare(seed_dir):
    seeds = [seed_dir / f"{name}.seed" for name in ("init", "std", "lean")] + [SEED]
    command = [str(ROOT / "bin/leanforth"), "run"] + [x for s in seeds for x in ("--seed", str(s))]
    run = subprocess.run(command + ["kernelCalls", "0"], capture_output=True, text=True, timeout=600)
    ours = case_lines(run.stdout)
    want = EXPECTED.read_text(encoding="utf-8").splitlines()
    if run.returncode or len(ours) != len(want):
        sys.stderr.write(f"kernel_calls: the run failed (exit {run.returncode}, {len(ours)} of {len(want)} "
                         f"lines)\n{run.stdout[-2000:]}{run.stderr[-2000:]}")
        return 1
    same, known, problems = judge(want, ours, differences())
    for problem in problems:
        print(f"kernel_calls: {problem}", file=sys.stderr)
    print(f"kernel_calls: {len(want)} cases, {same} equal to pinned Lean, {known} known differences "
          f"(differences.txt), {len(problems)} failing")
    return 1 if problems else 0


def judge(want, ours, listed):
    """(equal, known, problems) of Lean's lines want and LeanForth's ours, listed the differences."""
    same, known, problems = 0, 0, []
    for lean_line, our_line in zip(want, ours):
        case = lean_line.split(": ", 1)[0]
        if case in listed:
            if our_line == lean_line or our_line != f"{case}: {listed[case]}":
                problems.append(f"{case}: listed as {listed[case]!r}, LeanForth gave {our_line!r}, "
                                f"Lean {lean_line!r}")
            else:
                known += 1
        elif our_line != lean_line:
            problems.append(f"{case}: Lean {lean_line!r}, LeanForth {our_line!r}")
        else:
            same += 1
    return same, known, problems


def main(argv):
    if len(argv) >= 2 and argv[1] == "--make":
        return make(argv[2] if len(argv) > 2 else il_fixtures.default_lean())
    if len(argv) == 3 and argv[1] == "--seed-dir":
        return compare(pathlib.Path(argv[2]))
    print(__doc__, file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv))
