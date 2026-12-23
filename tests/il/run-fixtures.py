#!/usr/bin/env python3
"""bin/leanforth run against pinned Lean's #eval (an end-to-end test).

  python3 tests/il/run-fixtures.py [--expected FILE --seed-dir DIR] [--lean-path LIB] [--jobs N]

Runs each case of tests/il/fixtures/run.expected (scripts/il_fixtures.py made it from Run.lean) with
`bin/leanforth run --seed tests/il/fixtures/run.seed NAME ARG...` and compares the output with what
pinned Lean printed, and each case of init-fail.expected (from InitFail.lean) on init-fail.seed: a
case with a `status N` line after its want must stop with exit status N and print no result, only
run's messages (a constant's initialiser fails, so the run stops before NAME; review tr-s1 H1). With --expected FILE --seed-dir DIR, the cases of FILE instead
(tests/il/fixtures/init-eval.expected, made by scripts/il_init_cases.py; frontend.expected and
import.expected, whose cases import Init and so need --lean-path LIB, the folder of the toolchain's
module files: bin/leanforth run --lean-path LIB), each run on the seeds
of DIR its `seeds` line names (`init`, `init std`: DIR/init.seed, DIR/std.seed; a name with a `/`
is a seed of the checkout, tests/il/fixtures/frontend.seed after the library's). A case whose run
stops at a runtime word not written yet (one src/rt lacks) is counted as such, not as a failure;
any other difference, or a run that stops for another reason, fails, and the failures are counted
by reason. A case FILE's differences file (the same name with `.differences`, as
tests/il/fixtures/frontend.differences) lists, `ARGS<TAB>LeanForth's output as a JSON string<TAB>why`,
must give exactly that output, exit 0, and still differ from Lean's: it is counted as a listed
difference, never as agreeing; any other output, an output equal to Lean's (the entry is then
stale) or an entry that names no case fails. With --seed-dir, every DIR/*.seed is first checked for the dumper's order of
initialisation: each constant with an init function (an `N` record) must come after that function
(slice S1: the Lean seed once had 206 constants before it, and their initialisers read closed
constants not yet made), and a module's init declarations must come in the order they were
declared, the order of its N records of one kind (part P3a: 3,397 did not in the Lean seed, and
the attribute of the builtin simproc reduceIte ran before its registration). Without --expected, `run --stats` of each seed of STATS (no NAME) must
also print its pinned line and exit 5: init-fail.seed's initialisation stops at its first failure,
as Lean's EmitC returns at the first error (the review of the S1 fix round, M1); `run --keep-going
--stats` must list every failure and still exit 5, and a --keep-going run of a NAME must stop with
status 5 before it (a development aid that departs from Lean on purpose); and the run of
each seed of STDERR must print its line on standard error and exit 5 (an initialiser's IO error
printed as Lean's main prints it). Exit 0 when no
case fails, the order holds and the pinned lines are printed, 1 otherwise.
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


# The fixtures run without --seed-dir: each expected file and its seed.
FIXTURES = (("run.expected", "run.seed"), ("init-fail.expected", "init-fail.seed"),
            ("init-error.expected", "init-error.seed"), ("sync.expected", "sync.seed"),
            ("options.expected", "options.seed"), ("tasks.expected", "tasks.seed"),
            ("init-imports.expected", "init-imports.seed"))
# A seed run with options and no NAME, and the lines its output must hold: init-fail.seed makes
# its four constants of Init that are not closed terms (System.Platform.numBits, Nat.reprArray, a
# boxed constant, and IO.stdGenRef, whose initialiser every file seed holds: Lean's main runs every
# imported module's, review tr-p3a M4), then k's initialiser fails (it reads its closed term, which
# calls dbgSleep, here without a runtime word) and no later one runs (withErrRet); its 39 closed terms, the 28 that
# IO.Error.toString reads among them, are read at their first use, never initialised (M3); with --keep-going (a development aid
# that departs from Lean on purpose) every later one runs too and each failure is listed, and the
# run still exits 5.
# run.seed holds the Lean functions of Init that export an extern's C name (lean_string_pushn is
# String.Internal.pushnImpl; the dumper follows an extern to them), so load binds them and no
# runtime word is missing (the done check of the bridge, 2026-12-19: toString of an Option met
# four missing). The exit status each run must end with is last.
STATS = ((["--stats"], "init-fail.seed", ["initialised 4 failed 1"], 5),
         (["--keep-going", "--stats"], "init-fail.seed",
          ["initialised 4 failed 2",
           "initialisation failed: kn (THROW -4410, runtime word not yet written: il-test-gone)"], 5),
         (["--stats"], "run.seed", ["exports bound as runtime words 8", "runtime words missing 0 uses 0"],
          0))
# A seed run with --keep-going and a NAME: it stops with status 5 before NAME, never a result.
KEEP_GOING = (("init-fail.seed", ["useK", "5"]),)
# A seed run with no NAME, and the line its standard error must hold: init-error.seed's second
# initialiser fails with an IO error, which Lean's main prints so (lean_io_result_show_error).
STDERR = (("init-error.seed", "uncaught exception: boom"),)


def cases(path, seed=None):
    """(args, seed names or None, want, status or None, seed file or None) for each case of an
    expected file."""
    lines = path.read_text(encoding="utf-8").splitlines()
    i = 0
    while i < len(lines):
        case, seeds, status = lines[i], None, None
        if lines[i + 1].startswith("seeds "):
            seeds, i = lines[i + 1][6:].split(), i + 1
        want = lines[i + 1]
        assert case.startswith("case ") and want.startswith("want "), (case, want)
        if i + 2 < len(lines) and lines[i + 2].startswith("status "):
            status, i = int(lines[i + 2][7:]), i + 1
        yield case[5:].split("\t"), seeds, json.loads(want[5:]), status, seed
        i += 2


def early_inits(path):
    """The constants of a seed that come before their init function (N records)."""
    first, early = {}, []
    with open(path, encoding="utf-8") as f:
        for k, line in enumerate(f):
            if line.startswith(("F ", "E ")):
                first.setdefault(line.split(" ", 2)[1], k)
            elif line.startswith("N "):
                _, _, const, fn = line.split()
                if first.get(const, -1) < first.get(fn, -1):
                    early.append(const)
    return early


def unordered_inits(path):
    """The init declarations of a seed that come before one of their module declared before them:
    a module's N records of one kind are in declaration order (the init attributes keep it), and
    the initialisers' effects depend on it (a builtin simproc's attribute needs its registration)."""
    first, last, late = {}, {}, []
    with open(path, encoding="utf-8") as f:
        for k, line in enumerate(f):
            if line.startswith("M "):
                last = {}
            elif line.startswith(("F ", "E ")):
                first.setdefault(line.split(" ", 2)[1], k)
            elif line.startswith("N "):
                _, kind, decl, _ = line.split()
                at = first.get(decl, -1)
                if at < last.get(kind, -1):
                    late.append(decl)
                last[kind] = max(at, last.get(kind, -1))
    return late


def reason(code, out):
    """Why a run that did not agree failed, in a few words."""
    if code == 0:
        return "a different value"
    for key in ("runtime word not yet written", "INTERNAL PANIC", "unbalanced", "not of its type",
                "did not compile", "no signature", "THROW"):
        if key in out:
            return f"exit {code}: {key}"
    return f"exit {code}"


def stopped(run, status):
    """Whether a run ended with the exit status a case pins and printed no result."""
    lines = run.stdout.splitlines()
    return run.returncode == status and all(line.startswith("leanforth run: ") for line in lines)


def differences(expected):
    """{ARGS: LeanForth's output} of the differences file beside the case file expected, or {}."""
    path = expected.with_suffix(".differences")
    listed = {}
    for line in path.read_text(encoding="utf-8").splitlines() if path.exists() else []:
        if line.strip() and not line.startswith("#"):
            args, ours, _why = line.split("\t")
            listed[args] = json.loads(ours)
    return listed


def listed_kind(case, run, listed):
    """("listed", None) when a run gives the output its case's differences entry lists and that
    output still differs from Lean's; otherwise a failure."""
    args, want, ours, got = " ".join(case[0]), case[2], listed[" ".join(case[0])], run.stdout.rstrip("\n")
    if run.returncode == 0 and got == ours and got != want:
        return "listed", None
    if run.returncode == 0 and got == want:
        return "agrees, but listed as a difference", f"{args}: remove its differences entry"
    return "not the listed difference", f"{args}: listed {ours!r}, got {got!r} (exit {run.returncode}), " \
        f"Lean prints {want!r}"


def run_case(case, seed_dir, lean_path=None, listed=None):
    args, seeds, want, status, seed = case
    files = [str(seed)] if seeds is None else [str(ROOT / s if "/" in s else seed_dir / f"{s}.seed")
                                                for s in seeds]
    command = [str(ROOT / "bin/leanforth"), "run"] + (["--lean-path", lean_path] if lean_path else []) \
        + [x for f in files for x in ("--seed", f)] + args
    run = subprocess.run(command, capture_output=True, text=True, timeout=300)
    got = run.stdout.rstrip("\n")
    if listed and " ".join(args) in listed:
        return listed_kind(case, run, listed)
    if status is not None:
        if stopped(run, status):
            return "agree", None
        return f"not stopped with status {status}", \
            f"{' '.join(args)}: Lean prints {want!r}; got {got!r} (exit {run.returncode})"
    if run.returncode == 0 and got == want:
        return "agree", None
    word = re.search(r"runtime word not yet written: (\S+)", run.stdout + run.stderr)
    if word:
        return "missing", f"{args[0]}: {word.group(1)}"
    return reason(run.returncode, run.stdout + run.stderr), \
        f"{' '.join(args)}: want {want!r}, got {got!r} (exit {run.returncode}) {run.stderr[-300:]}"


def stats_differ():
    """A message for each seed of STATS whose `run --stats` lacks its line or does not exit with its
    status, and of STDERR whose run lacks its line on standard error or does not exit 5."""
    bad = []
    for flags, seed, want, status in STATS:
        command = [str(ROOT / "bin/leanforth"), "run"] + flags + ["--seed", str(FIX / seed)]
        run = subprocess.run(command, capture_output=True, text=True, timeout=300)
        lines = run.stdout.splitlines()
        if run.returncode != status or any(line not in lines for line in want):
            bad.append(f"{' '.join(flags)} {seed}: want {want!r} and exit {status}, got exit "
                       f"{run.returncode}: {run.stdout!r}")
    for seed, args in KEEP_GOING:
        command = [str(ROOT / "bin/leanforth"), "run", "--keep-going", "--seed", str(FIX / seed)] + args
        run = subprocess.run(command, capture_output=True, text=True, timeout=300)
        if not stopped(run, 5):
            bad.append(f"--keep-going {seed} {' '.join(args)}: want exit 5 and no result, got exit "
                       f"{run.returncode}: {run.stdout!r}")
    for seed, line in STDERR:
        command = [str(ROOT / "bin/leanforth"), "run", "--seed", str(FIX / seed)]
        run = subprocess.run(command, capture_output=True, text=True, timeout=300)
        if run.returncode != 5 or line not in run.stderr.splitlines():
            bad.append(f"{seed}: want {line!r} on stderr and exit 5, got exit {run.returncode}: {run.stderr!r}")
    return bad


def main(argv):
    parser = argparse.ArgumentParser()
    parser.add_argument("--expected", type=pathlib.Path)
    parser.add_argument("--seed-dir", type=pathlib.Path)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--lean-path", help="the folder of module files the cases import (bin/leanforth "
                        "run --lean-path)")
    opts = parser.parse_args(argv)
    if (opts.expected is None) != (opts.seed_dir is None):
        parser.error("--expected and --seed-dir go together")
    early = 0
    for seed in sorted(opts.seed_dir.glob("*.seed")) if opts.seed_dir else []:
        consts = early_inits(seed)
        early += len(consts)
        if consts:
            print(f"run-fixtures: {seed.name}: {len(consts)} constants before their init function, "
                  f"first {consts[0]}")
        late = unordered_inits(seed)
        early += len(late)
        if late:
            print(f"run-fixtures: {seed.name}: {len(late)} init declarations before one declared "
                  f"before them, first {late[0]}")
    if opts.expected:
        todo, listed = list(cases(opts.expected)), differences(opts.expected)
    else:
        todo, listed = [c for expected, seed in FIXTURES for c in cases(FIX / expected, FIX / seed)], {}
    with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, opts.jobs)) as pool:
        results = list(pool.map(lambda c: run_case(c, opts.seed_dir, opts.lean_path, listed), todo))
    named = {" ".join(c[0]) for c in todo}
    results += [("a differences entry of no case", key) for key in listed if key not in named]
    tally = collections.Counter(kind for kind, _ in results)
    failed = [(kind, text) for kind, text in results if kind not in ("agree", "missing", "listed")]
    print(f"run-fixtures: {tally['agree']} of {len(todo)} agree with pinned Lean, {tally['listed']} differ "
          f"as their differences file lists, {tally['missing']} need runtime words not written yet, "
          f"{len(failed)} fail")
    for kind, count in collections.Counter(k for k, _ in failed).most_common():
        print(f"  {count} {kind}")
    for _, text in failed:
        print("  " + text)
    for kind, text in results:
        if kind == "missing":
            print("  missing runtime word, " + text)
    stats = [] if opts.expected else stats_differ()
    for text in stats:
        print("run-fixtures: " + text)
    return 1 if failed or early or stats else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
