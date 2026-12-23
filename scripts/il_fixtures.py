#!/usr/bin/env python3
"""Make the fixtures of tests/il/ from tests/il/fixtures/*.lean with pinned Lean (development only).

  python3 scripts/il_fixtures.py [--only STEM] [LEAN]

LEAN defaults to the pinned toolchain's lean (.tools of the main checkout, or LEANFORTH_TOOLS). With
--only STEM it makes that fixture alone (`sync`: sync.seed and sync.expected; `lean-calls`). It writes:

- tests/il/fixtures/run.seed: the seed of Run.lean (scripts/dump_ir.lean --file), its declarations and
  the Init declarations they reach;
- tests/il/fixtures/run.expected: for each `-- run: NAME ARG...` line of Run.lean, a line `case NAME`
  with the arguments after it separated by tabs, then a line `want OUTPUT` (OUTPUT a JSON string): what `#eval NAME ARG...`
  prints in pinned Lean (a top-level String argument quoted for Lean, as run takes it unquoted);
- the same, init-fail.seed and init-fail.expected, of InitFail.lean, whose run lines end in
  `-- status N`: the case gets a line `status N` after its want, the exit status bin/leanforth run
  must stop with, printing no result (a constant's initialiser fails; review tr-s1 H1);
- the same, init-error.seed and init-error.expected, of InitError.lean (an initialiser's IO error);
- the same, sync.seed and sync.expected, of Sync.lean (mutexes, condition variables, promises);
- the same, options.seed and options.expected, of Options.lean (the option overrides), dumped with
  --reached (Lean.Shell's initialisers are most of Lean: only those its code reaches);
- the same, tasks.seed and tasks.expected, of Tasks.lean (tasks, promises, cancellation), whose
  wants come from the compiled program, not #eval: the file with a `main` that runs every case is
  compiled (`lean -c`, `leanc`) and run five times, and every run must print the same (a result
  that depended on the timing of Lean's threads could not be compared: such a case fails here);
- the same, natively, init-imports.seed and init-imports.expected of InitImports.lean, which imports
  InitOrderA.lean: compiled first in a scratch folder (lean -o, lean -c), found on LEAN_PATH by the
  dumper and lean -c, and linked into the program (an imported module's initialisers, review M4);
- the same, frontend.seed and frontend.expected, of Frontend.lean (Lean.Elab.runFrontend on a file
  of `prelude` and `#check`, part P3c): its own module alone (--own), each case with a `seeds` line
  (the library's seeds, then its own), its wants from `lean --run` of the file with a main;
- tests/il/fixtures/check-file.seed, of CheckFile.lean (Lean's front end on a named file), its own
  module alone; no expected file: tests/il/mathlib-cases.py compares its runs with `lean FILE`;
- tests/il/fixtures/lean-calls.seed, the seed of tests/il/LeanCalls.lean's own module alone
  (scripts/dump_ir.lean --file ... --own), to load on top of the seeds of Init, Std and Lean, and
  lean-calls.expected: for each group `def GROUP (k lo hi : Nat) : String` of the file, a line
  `group GROUP N` and then N lines `want LINE` (LINE a JSON string), the lines of pinned Lean's
  `GROUP 0 0 N`, one call each.

tests/il/run-fixtures.py compares bin/leanforth run with these (docs/development/SEED.md, step 6),
tests/il/lean-calls.py with the last.
Exit 0 when done, 1 when Lean fails, 4 for a malformed run line.
"""
import json
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
FIX = ROOT / "tests/il/fixtures"
TOOLCHAIN = ".tools/elan/toolchains/leanprover--lean4---v4.35.0/bin/lean"


def default_lean():
    for base in (ROOT, ROOT.parents[2] if len(ROOT.parents) > 2 else ROOT,
                 pathlib.Path(os.environ.get("LEANFORTH_TOOLS", "/nonexistent")).parent):
        candidate = base / TOOLCHAIN
        if candidate.exists():
            return str(candidate)
    return "lean"


def split_args(text):
    """Arguments separated by spaces outside brackets, parentheses and quotes."""
    args, depth, quote, start = [], 0, None, None
    for i, c in enumerate(text + " "):
        if quote:
            quote = None if c == quote else quote
        elif c in "\"'":
            quote = c
        elif c in "[(":
            depth += 1
        elif c in "])":
            depth -= 1
        if start is None and c != " ":
            start = i
        if start is not None and c == " " and depth == 0 and not quote:
            args.append(text[start:i])
            start = None
    return args


def signatures(seed):
    """NAME -> list of Lean types (prefix form, the result last) from the Y records."""
    sigs = {}
    for line in seed.read_text(encoding="utf-8").splitlines():
        if line.startswith("Y "):
            fields = line.split(" ")
            sigs[fields[1]] = fields[3:]
    return sigs


def lean_arg(arg, kind):
    """An argument as Lean source: a top-level String quoted, any other parenthesized."""
    return '"' + arg.replace("\\", "\\\\").replace('"', '\\"') + '"' if kind == "String" else f"({arg})"


# Each fixture: its Lean source and the stem of its seed and expected file.
FIXTURES = (("Run.lean", "run"), ("InitFail.lean", "init-fail"), ("InitError.lean", "init-error"),
            ("Sync.lean", "sync"), ("Options.lean", "options"), ("Tasks.lean", "tasks"),
            ("InitImports.lean", "init-imports"), ("Frontend.lean", "frontend"), ("Import.lean", "import"),
            ("CheckFile.lean", "check-file"))
# The fixtures whose wants come from the native program (native_outputs), and its runs.
NATIVE = {"tasks", "init-imports"}
# The modules of tests/il/fixtures a fixture imports: compiled first (lean -o, found on LEAN_PATH by
# the dumper and by lean -c), and linked into its native program.
IMPORTS = {"init-imports": ("InitOrderA.lean",)}
# The dumper's flags of a fixture: Options.lean imports Lean.Shell, whose initialisers are most of
# Lean (24 MB of seed): its seed keeps only those its code reaches (SEED.md, the file mode).
FLAGS = {"options": ("--reached",), "frontend": ("--own",), "import": ("--own",),
         "check-file": ("--own",)}
# The fixtures whose seed is their own module alone (--own), run on top of the library seeds: the
# `seeds` line of each case (tests/il/run-fixtures.py --seed-dir DIR: DIR/init.seed, ...), and
# whose wants come from `lean --run` of the file with a main (Lean's own code, natively compiled,
# run by its interpreter: Lean.Elab.runFrontend, part P3c), with LEAN_PATH the toolchain's module
# files (lib/lean; slice 5a: their `import Init`, and Import.lean's importModules, read them).
SEEDS = {"frontend": "init std lean tests/il/fixtures/frontend.seed",
         "import": "init std lean tests/il/fixtures/import.seed"}
# The C names a fixture's seed must hold no runtime word for, each with the made-up one it gets
# there (pinned Lean, which prints the wants, has the real one).
MISSING = {"init-fail": ((b"lean_dbg_sleep", b"lean_il_test_gone"),)}
NATIVE_RUNS = 5
RUN_LINE = re.compile(r"-- run: (\S+)(.*?)(?:\s+-- status (\d+))?$")


CALLS = ROOT / "tests/il/LeanCalls.lean"
GROUP_LINE = re.compile(r"^def (\w+) \(k lo hi : Nat\) : String", re.M)


def main(argv):
    only = None
    if len(argv) > 2 and argv[1] == "--only":
        only, argv = argv[2], argv[:1] + argv[3:]
    lean = argv[1] if len(argv) > 1 else default_lean()
    for source, stem in FIXTURES:
        code = make(lean, FIX / source, stem) if only in (None, stem) else 0
        if code:
            return code
    return make_calls(lean) if only in (None, "lean-calls") else 0


def dump(lean, seed, source, *flags, env=None):
    """Run scripts/dump_ir.lean --file on source into seed; its exit status."""
    # Paths relative to the checkout, so that the seed's first line names no machine's folders.
    run = subprocess.run([lean, "--run", "scripts/dump_ir.lean", str(seed.relative_to(ROOT)), "--file",
                          str(source.relative_to(ROOT)), *flags], capture_output=True, text=True,
                         cwd=ROOT, env=env)
    sys.stderr.write(run.stderr)
    return run.returncode


def make_calls(lean):
    """lean-calls.seed and lean-calls.expected of tests/il/LeanCalls.lean; the exit status."""
    seed = FIX / "lean-calls.seed"
    if dump(lean, seed, CALLS, "--own"):
        return 1
    source = CALLS.read_text(encoding="utf-8")
    groups = GROUP_LINE.findall(source)
    evals = "".join(f'#eval IO.println "--8<-- {g}"\n#eval IO.println ({g} 0 0 100000)\n' for g in groups)
    with tempfile.TemporaryDirectory() as tmp:
        path = pathlib.Path(tmp) / "CallsEval.lean"
        path.write_text(source + "\n" + evals, encoding="utf-8")
        run = subprocess.run([lean, str(path)], capture_output=True, text=True)
    outputs = re.split(r"^--8<-- \w+\n", run.stdout, flags=re.M)[1:]
    if run.returncode != 0 or len(outputs) != len(groups):
        sys.stderr.write(run.stdout + run.stderr)
        return 1
    lines, total = [], 0
    for group, out in zip(groups, outputs):
        wants = out.rstrip("\n").split("\n")
        lines.append(f"group {group} {len(wants)}")
        lines += ["want " + json.dumps(w, ensure_ascii=False) for w in wants]
        total += len(wants)
    (FIX / "lean-calls.expected").write_text("\n".join(lines) + "\n", encoding="utf-8")
    print(f"il_fixtures: LeanCalls.lean: {len(groups)} groups, {total} calls, seed {seed.stat().st_size} bytes")
    return 0


def compiled(lean, lib, names):
    """The modules names (files of tests/il/fixtures) compiled in lib, each NAME.olean and NAME.c, in
    order; the environment that finds them (LEAN_PATH), or None when Lean fails."""
    for name in names:
        stem = pathlib.Path(name).stem
        shutil.copy(FIX / name, lib)
        run = subprocess.run([lean, "-o", f"{stem}.olean", "-c", f"{stem}.c", name],
                             capture_output=True, text=True, cwd=lib)
        if run.returncode != 0:
            sys.stderr.write(run.stdout + run.stderr)
            return None
    return {**os.environ, "LEAN_PATH": lib}


def make(lean, source, stem):
    """The seed and expected file of one fixture source; the exit status."""
    with tempfile.TemporaryDirectory() as lib:
        env = compiled(lean, lib, IMPORTS.get(stem, ()))
        if env is None:
            return 1
        links = [str(pathlib.Path(lib) / f"{pathlib.Path(n).stem}.c") for n in IMPORTS.get(stem, ())]
        return make_in(lean, source, stem, env, links)


def without_words(stem, seed):
    """The dumped seed (bytes) with the C names of MISSING changed to ones no runtime word has."""
    for name, gone in MISSING.get(stem, ()):
        if seed.count(name) != 1:
            raise ValueError(f"{stem}.seed names {name} {seed.count(name)} times, not once")
        seed = seed.replace(name, gone)
    return seed


def make_in(lean, source, stem, env, links):
    """make, with the imports compiled: env finds them, links are their C files."""
    seed = FIX / f"{stem}.seed"
    if dump(lean, seed, source, *FLAGS.get(stem, ()), env=env):
        return 1
    text = without_words(stem, seed.read_bytes())
    seed.unlink()    # (the dumper made it read-only)
    seed.write_bytes(text)
    sigs = signatures(seed)
    cases = []
    for line in source.read_text(encoding="utf-8").splitlines():
        m = RUN_LINE.match(line)
        if m:
            name, args = m.group(1), split_args(m.group(2).strip())
            if name not in sigs:
                print(f"il_fixtures: {name} has no Y record", file=sys.stderr)
                return 4
            cases.append((name, args, [t for t in sigs[name][:-1] if t != "type"], m.group(3)))
    if not cases:       # check-file: its runs are tests/il/mathlib-cases.py's
        print(f"il_fixtures: {source.name}: seed {seed.stat().st_size} bytes")
        return 0
    calls = []
    for name, args, top, _ in cases:
        lean_args = [lean_arg(a, top[i] if i < len(top) else "") for i, a in enumerate(args)]
        calls.append(f'{name} {" ".join(lean_args)}')
    outputs = (native_outputs(lean, source, calls, env, links) if stem in NATIVE
               else run_outputs(lean, source, calls) if stem in SEEDS
               else eval_outputs(lean, source, calls))
    if outputs is None:
        return 1
    lines = []
    for (name, args, _, status), out in zip(cases, outputs):
        lines.append("case " + "\t".join([name, *args]))
        if stem in SEEDS:
            lines.append("seeds " + SEEDS[stem])
        lines.append("want " + json.dumps(out.rstrip("\n"), ensure_ascii=False))
        if status:
            lines.append(f"status {status}")
    (FIX / f"{stem}.expected").write_text("\n".join(lines) + "\n", encoding="utf-8")
    print(f"il_fixtures: {source.name}: {len(cases)} cases, seed {seed.stat().st_size} bytes")
    return 0


def split_outputs(text, n):
    """The outputs of n cases, each after its `--8<-- k` line; None, with a message, when not n."""
    outputs = re.split(r"^--8<-- \d+\n", text, flags=re.M)[1:]
    if len(outputs) != n:
        sys.stderr.write(f"il_fixtures: {len(outputs)} outputs for {n} cases\n" + text)
        return None
    return outputs


def eval_outputs(lean, source, calls):
    """What `#eval CALL` prints for each call in the elaborated source; None when Lean fails."""
    evals = "".join(f'#eval IO.println "--8<-- {k}"\n#eval {c}\n' for k, c in enumerate(calls))
    with tempfile.TemporaryDirectory() as tmp:
        path = pathlib.Path(tmp) / "FixtureEval.lean"
        path.write_text(source.read_text(encoding="utf-8") + "\n" + evals, encoding="utf-8")
        run = subprocess.run([lean, str(path)], capture_output=True, text=True)
    if run.returncode != 0:
        sys.stderr.write(run.stdout + run.stderr)
        return None
    return split_outputs(run.stdout, len(calls))


def with_main(source, calls):
    """The source with a main that prints each call's value as #eval shows it (repr), in order."""
    main = "".join(f'  IO.println "--8<-- {k}"\n  IO.println (repr ({c}))\n' for k, c in enumerate(calls))
    return source.read_text(encoding="utf-8") + "\nunsafe def main : IO Unit := do\n" + main


def module_dir(lean):
    """The folder of the toolchain's module files (PREFIX/lib/lean), which LEAN_PATH names for the
    fixtures that import (tests/il/run-fixtures.py --lean-path gives bin/leanforth the same)."""
    run = subprocess.run([lean, "--print-prefix"], capture_output=True, text=True, check=True)
    return str(pathlib.Path(run.stdout.strip()) / "lib" / "lean")


def run_outputs(lean, source, calls):
    """What `lean --run` of the source with that main prints for each call; None when it fails."""
    env = {**os.environ, "LEAN_PATH": module_dir(lean)}
    with tempfile.TemporaryDirectory() as tmp:
        path = pathlib.Path(tmp) / "FixtureRun.lean"
        path.write_text(with_main(source, calls), encoding="utf-8")
        run = subprocess.run([lean, "--run", str(path)], capture_output=True, text=True, timeout=600,
                             env=env)
    if run.returncode != 0:
        sys.stderr.write(run.stdout + run.stderr)
        return None
    return split_outputs(run.stdout, len(calls))


def native_outputs(lean, source, calls, env=None, links=()):
    """What the compiled source prints for each call, as #eval shows a value (repr), with a main
    that runs them in order; run NATIVE_RUNS times, every run printing the same. None when Lean or
    leanc fails, or a case's output differs between runs (named). env finds the modules it
    imports, links are their C files."""
    leanc = str(pathlib.Path(lean).with_name("leanc"))
    with tempfile.TemporaryDirectory() as tmp:
        path, c_file, exe = (pathlib.Path(tmp) / n for n in ("FixtureMain.lean", "main.c", "main"))
        path.write_text(with_main(source, calls), encoding="utf-8")
        for command in ([lean, "-c", str(c_file), str(path)],
                        [leanc, str(c_file), *links, "-o", str(exe)]):
            run = subprocess.run(command, capture_output=True, text=True, cwd=tmp, env=env)
            if run.returncode != 0:
                sys.stderr.write(run.stdout + run.stderr)
                return None
        runs = [subprocess.run([str(exe)], capture_output=True, text=True, timeout=300)
                for _ in range(NATIVE_RUNS)]
    if any(r.returncode != 0 for r in runs):
        sys.stderr.write("il_fixtures: the compiled program failed\n" + runs[0].stderr)
        return None
    outputs = [split_outputs(r.stdout, len(calls)) for r in runs]
    if any(o is None for o in outputs):
        return None
    unstable = [calls[k] for k in range(len(calls)) if len({o[k] for o in outputs}) > 1]
    if unstable:
        sys.stderr.write(f"il_fixtures: {source.name}: not the same in {NATIVE_RUNS} runs: {unstable}\n")
        return None
    return outputs[0]


if __name__ == "__main__":
    sys.exit(main(sys.argv))
