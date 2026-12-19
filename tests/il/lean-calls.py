#!/usr/bin/env python3
"""Lean's own functions run by bin/leanforth run on the seeds of Init, Std and Lean (part P3a).

  python3 tests/il/lean-calls.py --seed-dir DIR [--jobs N]

Each group of tests/il/LeanCalls.lean is run once, `bin/leanforth run --seed DIR/init.seed --seed
DIR/std.seed --seed DIR/lean.seed --seed tests/il/fixtures/lean-calls.seed GROUP 0 0 N`, the
program's own seed on top of the library's, and each line of its result (one call) is compared with
pinned Lean's (tests/il/fixtures/lean-calls.expected, made by scripts/il_fixtures.py). A run that
stops (a runtime word not written yet, a panic) is cut in halves until each failing call is found
alone, so that one call's failure costs no other its result. Prints "lean-calls: N of M calls equal
pinned Lean's" and the failures by reason; exit 0 when all M are equal, 1 otherwise, 2 for a
missing seed. Each run loads the three seeds (about 20 s and 2.1 GiB with gforth-fast): --jobs N
runs N at a time.
"""
import argparse
import collections
import concurrent.futures
import importlib.util
import json
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent.parent
FIX = ROOT / "tests/il/fixtures"
LIBRARY = ("init", "std", "lean")
spec = importlib.util.spec_from_file_location("run_fixtures", ROOT / "tests/il/run-fixtures.py")
run_fixtures = importlib.util.module_from_spec(spec)
spec.loader.exec_module(run_fixtures)

ESCAPES = {"n": "\n", "t": "\t", "r": "\r", "\\": "\\", '"': '"'}


def unquote(text):
    """The String that Lean's String.quote (as run prints a String) wrote as text, else None."""
    if len(text) < 2 or text[0] != '"' or text[-1] != '"':
        return None
    out, i, body = [], 0, text[1:-1]
    while i < len(body):
        if body[i] != "\\":
            out.append(body[i])
            i += 1
        elif body[i + 1:i + 2] == "x":
            out.append(chr(int(body[i + 2:i + 4], 16)))
            i += 4
        else:
            out.append(ESCAPES.get(body[i + 1:i + 2], body[i + 1:i + 2]))
            i += 2
    return "".join(out)


def groups(path):
    """[(GROUP, [want, ...])] of an expected file."""
    out = []
    for line in path.read_text(encoding="utf-8").splitlines():
        if line.startswith("group "):
            out.append((line.split()[1], []))
        elif line.startswith("want "):
            out[-1][1].append(json.loads(line[5:]))
    return out


def run(seeds, group, lo, hi):
    """(lines or None, why) of one run of calls lo .. hi-1."""
    command = [str(ROOT / "bin/leanforth"), "run"] + [x for s in seeds for x in ("--seed", str(s))] \
        + [group, "0", str(lo), str(hi)]
    done = subprocess.run(command, capture_output=True, text=True, timeout=600)
    text = unquote(done.stdout.rstrip("\n")) if done.returncode == 0 else None
    if text is not None:
        return text.split("\n"), None
    word = re.search(r"runtime word not yet written: (\S+)", done.stdout + done.stderr)
    why = f"runtime word not yet written: {word.group(1)}" if word else \
        run_fixtures.reason(done.returncode, done.stdout + done.stderr)
    return None, why


def check(seeds, group, wants, lo, hi, results):
    """Each call lo .. hi-1 of group into results (index -> why, None when equal)."""
    lines, why = run(seeds, group, lo, hi)
    if lines is None and hi - lo > 1:
        mid = (lo + hi) // 2
        check(seeds, group, wants, lo, mid, results)
        check(seeds, group, wants, mid, hi, results)
        return
    for i in range(lo, hi):
        got = lines[i - lo] if lines is not None and i - lo < len(lines) else None
        results[i] = why if lines is None else (None if got == wants[i] else
                                                f"a different value: want {wants[i]!r}, got {got!r}")


def main(argv):
    parser = argparse.ArgumentParser()
    parser.add_argument("--seed-dir", type=pathlib.Path, required=True)
    parser.add_argument("--jobs", type=int, default=1)
    opts = parser.parse_args(argv[1:])
    seeds = [opts.seed_dir / f"{s}.seed" for s in LIBRARY] + [FIX / "lean-calls.seed"]
    if not all(s.exists() for s in seeds):
        print(f"lean-calls: needs {', '.join(map(str, seeds))}", file=sys.stderr)
        return 2
    todo = groups(FIX / "lean-calls.expected")
    results = {g: {} for g, _ in todo}
    with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, opts.jobs)) as pool:
        for job in [pool.submit(check, seeds, g, w, 0, len(w), results[g]) for g, w in todo]:
            job.result()
    total = sum(len(w) for _, w in todo)
    bad = [(g, i, why) for g, _ in todo for i, why in sorted(results[g].items()) if why]
    by_reason = collections.Counter(why.split(": want")[0] for _, _, why in bad)
    print(f"lean-calls: {total - len(bad)} of {total} calls equal pinned Lean's")
    for why, n in by_reason.most_common():
        print(f"  {n} {why}")
    for g, i, why in bad:
        label = dict(todo)[g][i].split(":")[0]
        print(f"  {g} {i} ({label}): {why}", file=sys.stderr)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
