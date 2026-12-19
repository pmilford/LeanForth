#!/usr/bin/env python3
"""Time the translation route's programs three ways on this machine (docs/user/RUN.md,
"Sizes and speed").

  python3 scripts/il_bench.py SEED_DIR OUT_DIR [LEAN] [--repeat R] [--only NAME,...]

The programs are tests/il/bench/Bench.lean's, each a function Nat -> Nat run on the size of
the PROGRAMS table. The three ways are pinned Lean's native code (`lean -c`, then `leanc
-O3`), Lean's interpreter (`lean --run`) and `bin/leanforth run` on SEED_DIR's init.seed
and std.seed and the program file's own seed (scripts/dump_ir.lean --file), with GFORTH as
bin/leanforth takes it. OUT_DIR gets the C file, the native program and the seed.

Every time is the best of R runs (default 3), in seconds. Lean's two print the
computation's own time (IO.monoMsNow around it). For LeanForth the computation's time is
the whole run's less the best time of loading the same seeds with no NAME, and the whole
run is shown beside it. All three results must agree, or the line says which differ.
Prints a Markdown table; exit 0 when every result agrees, 1 otherwise.
"""
import argparse
import pathlib
import re
import subprocess
import sys
import time

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from il_fixtures import ROOT, default_lean  # noqa: E402

SOURCE = ROOT / "tests/il/bench/Bench.lean"
PROGRAMS = [("treeLoop", 200000, "a search tree, 200,000 insertions"),
            ("sharedLoop", 200000, "the same, old trees kept alive"),
            ("collatzN", 300000, "300,000 Collatz sequences on UInt64"),
            ("mapFold", 1000000, "List.range, map and fold, 1,000,000"),
            ("arrayPush", 1000000, "Array.push, 1,000,000"),
            ("qsortN", 100000, "Array.qsort, 100,000"),
            ("strings", 100000, "Nat.repr, intercalate and splitOn, 100,000"),
            ("stateLoop", 1000000, "a StateT over ExceptT loop, 1,000,000"),
            ("hashMapN", 100000, "Std.HashMap insert and find, 100,000")]


def timed(command, **kw):
    """The process's output and its wall time in seconds."""
    start = time.monotonic()
    run = subprocess.run(command, capture_output=True, text=True, **kw)
    return run, time.monotonic() - start


def lean_ms(run):
    """The result and the computation's seconds that Bench.lean's main prints."""
    m = re.search(r"ms (\d+)", run.stderr)
    return run.stdout.strip(), (int(m.group(1)) / 1000 if m else None)


def build(lean, out):
    """The program's seed and native program in out; their paths."""
    seed, c, exe = out / "bench.seed", out / "bench.c", out / "bench"
    rel = SOURCE.relative_to(ROOT)
    for command in ([lean, "--run", "scripts/dump_ir.lean", str(seed), "--file", str(rel)],
                    [lean, "-c", str(c), str(rel)],
                    [str(pathlib.Path(lean).parent / "leanc"), "-O3", "-o", str(exe), str(c)]):
        run = subprocess.run(command, capture_output=True, text=True, cwd=ROOT)
        if run.returncode:
            sys.exit(f"il_bench: {' '.join(command)} failed\n{run.stderr}")
    return seed, exe


def secs(x, places):
    """x seconds to places decimals, or a dash for a run that gave no time."""
    return "-" if x is None else f"{x:.{places}f}"


def best(r, measure):
    """The best of r runs of measure () -> (result, seconds)."""
    runs = [measure() for _ in range(r)]
    return runs[0][0], min(s for _, s in runs if s is not None) if all(s is not None for _, s in runs) else None


def main(argv):
    parser = argparse.ArgumentParser()
    parser.add_argument("seed_dir", type=pathlib.Path)
    parser.add_argument("out", type=pathlib.Path)
    parser.add_argument("lean", nargs="?", default=default_lean())
    parser.add_argument("--repeat", type=int, default=3)
    parser.add_argument("--only", default="")
    a = parser.parse_args(argv)
    a.out.mkdir(parents=True, exist_ok=True)
    seed, exe = build(a.lean, a.out)
    forth = [str(ROOT / "bin/leanforth"), "run", "--seed", str(a.seed_dir / "init.seed"),
             "--seed", str(a.seed_dir / "std.seed"), "--seed", str(seed)]
    _, load = best(a.repeat, lambda: ("", timed(forth)[1]))
    print(f"Loading the Init, Std and program seeds: {load:.2f} s (left out of the LeanForth column)\n")
    print("| program | Lean -O3 native | `lean --run` | LeanForth | LeanForth, whole run |")
    print("|---|---:|---:|---:|---:|")
    agree = True
    only = set(filter(None, a.only.split(",")))
    for name, n, what in PROGRAMS:
        if only and name not in only:
            continue
        native = best(a.repeat, lambda: lean_ms(timed([str(exe), name, str(n)])[0]))
        interp = best(1 if n >= 1000000 else a.repeat,
                      lambda: lean_ms(timed([a.lean, "--run", str(SOURCE.relative_to(ROOT)), name, str(n)],
                                            cwd=ROOT)[0]))

        def lf():
            run, s = timed(forth + [name, str(n)])
            return (run.stdout.strip() if run.returncode == 0 else f"exit {run.returncode}"), s
        mine = best(a.repeat, lf)
        same = native[0] == interp[0] == mine[0]
        agree &= same
        note = "" if same else f" (results differ: {native[0]!r}, {interp[0]!r}, {mine[0]!r})"
        print(f"| {what}{note} | {secs(native[1], 3)} | {secs(interp[1], 2)} | {secs(mine[1] - load, 2)} "
              f"| {secs(mine[1], 2)} |")
    return 0 if agree else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
