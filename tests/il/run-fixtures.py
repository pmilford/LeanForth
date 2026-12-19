#!/usr/bin/env python3
"""bin/leanforth run against pinned Lean's #eval (an end-to-end test).

  python3 tests/il/run-fixtures.py [--expected FILE --seed-dir DIR] [--jobs N]

Runs each case of tests/il/fixtures/run.expected (scripts/il_fixtures.py made it from Run.lean) with
`bin/leanforth run --seed tests/il/fixtures/run.seed NAME ARG...` and compares the output with what
pinned Lean printed. With --expected FILE --seed-dir DIR, the cases of FILE instead
(tests/il/fixtures/init-eval.expected, made by scripts/il_init_cases.py), each run on the seeds
of DIR its `seeds` line names (`init`, `init std`: DIR/init.seed, DIR/std.seed). A case whose run
stops at a runtime word not written yet (one src/rt lacks) is counted as such, not as a failure;
any other difference, or a run that stops for another reason, fails, and the failures are counted
by reason. Exit 0 when no case fails, 1 otherwise.
"""
import argparse
import collections
import concurrent.futures
import json
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent.parent
FIX = ROOT / "tests/il/fixtures"


def cases(path):
    """(args, seed names or None, want) for each case of an expected file."""
    lines = path.read_text(encoding="utf-8").splitlines()
    i = 0
    while i < len(lines):
        case, seeds = lines[i], None
        if lines[i + 1].startswith("seeds "):
            seeds, i = lines[i + 1][6:].split(), i + 1
        want = lines[i + 1]
        assert case.startswith("case ") and want.startswith("want "), (case, want)
        yield case[5:].split("\t"), seeds, json.loads(want[5:])
        i += 2


def reason(code, out):
    """Why a run that did not agree failed, in a few words."""
    if code == 0:
        return "a different value"
    for key in ("runtime word not yet written", "INTERNAL PANIC", "unbalanced", "not of its type",
                "did not compile", "no signature", "THROW"):
        if key in out:
            return f"exit {code}: {key}"
    return f"exit {code}"


def run_case(case, seed_dir):
    args, seeds, want = case
    files = [str(FIX / "run.seed")] if seeds is None else [str(seed_dir / f"{s}.seed") for s in seeds]
    command = [str(ROOT / "bin/leanforth"), "run"] + [x for f in files for x in ("--seed", f)] + args
    run = subprocess.run(command, capture_output=True, text=True, timeout=300)
    got = run.stdout.rstrip("\n")
    if run.returncode == 0 and got == want:
        return "agree", None
    word = re.search(r"runtime word not yet written: (\S+)", run.stdout + run.stderr)
    if word:
        return "missing", f"{args[0]}: {word.group(1)}"
    return reason(run.returncode, run.stdout + run.stderr), \
        f"{' '.join(args)}: want {want!r}, got {got!r} (exit {run.returncode}) {run.stderr[-300:]}"


def main(argv):
    parser = argparse.ArgumentParser()
    parser.add_argument("--expected", type=pathlib.Path)
    parser.add_argument("--seed-dir", type=pathlib.Path)
    parser.add_argument("--jobs", type=int, default=1)
    opts = parser.parse_args(argv)
    if (opts.expected is None) != (opts.seed_dir is None):
        parser.error("--expected and --seed-dir go together")
    path = opts.expected or FIX / "run.expected"
    todo = list(cases(path))
    with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, opts.jobs)) as pool:
        results = list(pool.map(lambda c: run_case(c, opts.seed_dir), todo))
    tally = collections.Counter(kind for kind, _ in results)
    failed = [(kind, text) for kind, text in results if kind not in ("agree", "missing")]
    print(f"run-fixtures: {tally['agree']} of {len(todo)} agree with pinned Lean, {tally['missing']} need "
          f"runtime words not written yet, {len(failed)} fail")
    for kind, count in collections.Counter(k for k, _ in failed).most_common():
        print(f"  {count} {kind}")
    for _, text in failed:
        print("  " + text)
    for kind, text in results:
        if kind == "missing":
            print("  missing runtime word, " + text)
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
