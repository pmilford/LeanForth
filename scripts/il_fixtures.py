#!/usr/bin/env python3
"""Make the fixtures of tests/il/ from tests/il/fixtures/*.lean with pinned Lean (development only).

  python3 scripts/il_fixtures.py [LEAN]

LEAN defaults to the pinned toolchain's lean (.tools of the main checkout, or LEANFORTH_TOOLS). It writes:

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
- the same, options.seed and options.expected, of Options.lean (the option overrides).

tests/il/run-fixtures.py compares bin/leanforth run with these (docs/development/SEED.md, step 6).
Exit 0 when done, 1 when Lean fails, 4 for a malformed run line.
"""
import json
import os
import pathlib
import re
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
            ("Sync.lean", "sync"), ("Options.lean", "options"))
RUN_LINE = re.compile(r"-- run: (\S+)(.*?)(?:\s+-- status (\d+))?$")


def main(argv):
    lean = argv[1] if len(argv) > 1 else default_lean()
    for source, stem in FIXTURES:
        code = make(lean, FIX / source, stem)
        if code:
            return code
    return 0


def make(lean, source, stem):
    """The seed and expected file of one fixture source; the exit status."""
    seed = FIX / f"{stem}.seed"
    # Paths relative to the checkout, so that the seed's first line names no machine's folders.
    dump = subprocess.run([lean, "--run", "scripts/dump_ir.lean", str(seed.relative_to(ROOT)), "--file",
                           str(source.relative_to(ROOT))], capture_output=True, text=True, cwd=ROOT)
    sys.stderr.write(dump.stderr)
    if dump.returncode != 0:
        return 1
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
    evals = []
    for k, (name, args, top, _) in enumerate(cases):
        lean_args = [lean_arg(a, top[i] if i < len(top) else "") for i, a in enumerate(args)]
        evals.append(f'#eval IO.println "--8<-- {k}"\n#eval {name} {" ".join(lean_args)}')
    with tempfile.TemporaryDirectory() as tmp:
        path = pathlib.Path(tmp) / "FixtureEval.lean"
        path.write_text(source.read_text(encoding="utf-8") + "\n" + "\n".join(evals) + "\n", encoding="utf-8")
        run = subprocess.run([lean, str(path)], capture_output=True, text=True)
    if run.returncode != 0:
        sys.stderr.write(run.stdout + run.stderr)
        return 1
    outputs = re.split(r"^--8<-- \d+\n", run.stdout, flags=re.M)[1:]
    if len(outputs) != len(cases):
        sys.stderr.write(f"il_fixtures: {len(outputs)} outputs for {len(cases)} cases\n" + run.stdout)
        return 1
    lines = []
    for (name, args, _, status), out in zip(cases, outputs):
        lines.append("case " + "\t".join([name, *args]))
        lines.append("want " + json.dumps(out.rstrip("\n"), ensure_ascii=False))
        if status:
            lines.append(f"status {status}")
    (FIX / f"{stem}.expected").write_text("\n".join(lines) + "\n", encoding="utf-8")
    print(f"il_fixtures: {source.name}: {len(cases)} cases, seed {seed.stat().st_size} bytes")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
