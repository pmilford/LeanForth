#!/usr/bin/env python3
"""Files that import Mathlib, run by bin/leanforth run and by pinned Lean (an end-to-end test).

  python3 tests/il/mathlib-cases.py LEAN --seed-dir DIR --mathlib DIR [--daily] [--jobs N] [--only NAME..]

Each case of tests/il/mathlib/cases.lean (its header gives the format) is written to a scratch folder
and run twice: `lean FILE`, and `checkFile FILE` (tests/il/fixtures/CheckFile.lean, which runs
Lean.Elab.runFrontend) by bin/leanforth run on the seeds of Init, Std and Lean in --seed-dir with
tests/il/fixtures/check-file.seed on top. Both find the module files of a built Mathlib checkout
(--mathlib: its .lake/build and those of .lake/packages) on LEAN_PATH, and only read them. The
standard outputs must be equal byte for byte, and checkFile's result "ok" when lean's exit status is
0 and "failed" when it is 1. A case with a `-- want: TEXT` line (what LeanForth refuses by design)
must print TEXT and give "failed". Prints for each case its verdict, the seconds and the peak
memory (GB) of both runs, then the counts. GFORTH names the engine of bin/leanforth.
Exit 0 when every case is as it should be, 1 otherwise, 4 for a folder without what it must hold.
"""
import argparse
import concurrent.futures
import difflib
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = pathlib.Path(__file__).resolve().parent.parent.parent
CASES = ROOT / "tests/il/mathlib/cases.lean"
CHECK_FILE = "tests/il/fixtures/check-file.seed"
CASE = re.compile(r"^-- case (\S+)(.*)\n((?:(?!-- case ).*\n)*)", re.M)
WANT = re.compile(r"^-- want: (.*)\n", re.M)
TIMEOUT = 1200


def cases(text, daily, only=()):
    """(name, flags, Lean text, wanted text or None) of each case that runs."""
    found = []
    for name, flags, body in CASE.findall(text):
        flags, want = flags.split(), WANT.search(body)
        if name in only or (not only and (daily or "daily" not in flags)):
            found.append((name, flags, WANT.sub("", body), want and want.group(1)))
    return found


def library_path(mathlib):
    """The module folders of a built Mathlib checkout: its own, then its packages'."""
    lakes = [mathlib / ".lake", *(p / ".lake" for p in sorted((mathlib / ".lake/packages").glob("*")))]
    return [str(p / "build/lib/lean") for p in lakes if (p / "build/lib/lean").is_dir()]


def damaged(kind, mathlib, scratch):
    """A copy of the package Qq's module files with Qq/Typ.ir spoiled; its folder."""
    copy = scratch / kind
    shutil.copytree(mathlib / ".lake/packages/Qq/.lake/build/lib/lean", copy)
    file = copy / "Qq/Typ.ir"
    data = file.read_bytes()
    file.unlink()
    file.write_bytes(b"garbage" if kind == "garbage" else data[:1000])
    return str(copy)


def measured(command, env):
    """A command's exit status, standard output, standard error, seconds and peak memory in GB."""
    with tempfile.TemporaryFile() as out, tempfile.TemporaryFile() as err:
        start = time.monotonic()
        process = subprocess.Popen(command, stdout=out, stderr=err, env=env, cwd=ROOT,
                                   stdin=subprocess.DEVNULL)
        _, status, usage = os.wait4(process.pid, 0)
        process.returncode = os.waitstatus_to_exitcode(status)
        seconds = time.monotonic() - start
        out.seek(0)
        err.seek(0)
        texts = (out.read().decode(errors="replace"), err.read().decode(errors="replace"))
    return process.returncode, *texts, seconds, usage.ru_maxrss / 1e6


def verdict(ours, lean, want):
    """What is wrong with a case ('' when nothing): ours and lean are (exit, output, errors)."""
    code, out, err = ours
    body, _, result = out.rstrip("\n").rpartition("\n")
    body = body + "\n" if body else ""
    if code != 0 or result not in ('"ok"', '"failed"'):
        return f"bin/leanforth run stopped with status {code}\n{out[-1000:]}{err[-1000:]}"
    if want is not None:
        good = want in body and result == '"failed"'
        return "" if good else f"not refused as pinned ({want}):\n{out[-1000:]}"
    if result != ('"ok"' if lean[0] == 0 else '"failed"'):
        return f"checkFile gives {result}, lean's exit status is {lean[0]}"
    return "" if body == lean[1] else "".join(difflib.unified_diff(
        lean[1].splitlines(True), body.splitlines(True), "lean", "leanforth"))[:3000]


def run_case(case, args, scratch):
    name, flags, text, want = case
    file = scratch / f"{name}.lean"
    file.write_text(text, encoding="utf-8")
    kinds = [f.partition("=")[2] for f in flags if f.startswith("damage=")]
    path = [damaged(kinds[0], args.mathlib, scratch)] if kinds else library_path(args.mathlib)
    env = {**os.environ, "LEAN_PATH": os.pathsep.join(path)}
    seeds = [s for f in ("init", "std", "lean") for s in ("--seed", str(args.seed_dir / f"{f}.seed"))]
    prefix = subprocess.run([args.lean, "--print-prefix"], capture_output=True, text=True, check=True)
    library = str(pathlib.Path(prefix.stdout.strip()) / "lib/lean")
    ours = measured(["timeout", str(TIMEOUT), "bin/leanforth", "run", "--lean-path", library, *seeds,
                     "--seed", CHECK_FILE, "checkFile", str(file)], env)
    lean = measured([args.lean, str(file)], env)
    return name, verdict(ours[:3], lean[:3], want and want.replace("%s", path[0])), want, ours, lean


def main(argv):
    parser = argparse.ArgumentParser()
    parser.add_argument("lean")
    parser.add_argument("--seed-dir", type=pathlib.Path, required=True)
    parser.add_argument("--mathlib", type=pathlib.Path, required=True)
    parser.add_argument("--daily", action="store_true")
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--only", nargs="*", default=())
    args = parser.parse_args(argv)
    if not (args.seed_dir / "lean.seed").exists() or len(library_path(args.mathlib)) < 2:
        print("mathlib-cases: --seed-dir needs init.seed, std.seed and lean.seed, --mathlib a built"
              " Mathlib checkout with its packages", file=sys.stderr)
        return 4
    chosen = cases(CASES.read_text(encoding="utf-8"), args.daily, args.only)
    failed = refused = 0
    with tempfile.TemporaryDirectory() as tmp, \
            concurrent.futures.ThreadPoolExecutor(args.jobs) as pool:
        for name, wrong, want, ours, lean in pool.map(
                lambda c: run_case(c, args, pathlib.Path(tmp)), chosen):
            print(f"{name}: {'WRONG' if wrong else 'refused as pinned' if want else 'same'}  leanforth"
                  f" {ours[3]:.1f} s {ours[4]:.2f} GB  lean {lean[3]:.1f} s {lean[4]:.2f} GB", flush=True)
            if wrong:
                print(wrong)
            failed += bool(wrong)
            refused += want is not None and not wrong
    print(f"mathlib-cases: {len(chosen) - failed - refused} same as pinned Lean, {refused} refused as"
          f" pinned, {failed} wrong, of {len(chosen)}")
    return 1 if failed or not chosen else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
