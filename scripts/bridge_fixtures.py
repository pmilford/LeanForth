#!/usr/bin/env python3
"""Make the fixtures of tests/bridge/ with pinned Lean (development only; docs/development/BRIDGE.md).
  python3 scripts/bridge_fixtures.py [LEAN] [COUNT]
LEAN defaults to the pinned toolchain's lean (.tools of the main checkout, or LEANFORTH_TOOLS); COUNT
(default 200) is the number of Init constants make_cases.lean takes. It writes:
- tests/bridge/fixtures/BridgeTest.lean: tests/bridge/fixtures/Bridge.lean with its CASES line
  replaced by the cases of `lean --run tests/bridge/make_cases.lean` (a string literal);
- tests/bridge/fixtures/bridge.seed: its seed (scripts/dump_ir.lean --file), the Lean code the
  test runs in Forth;
- tests/bridge/fixtures/bridge.expected: what `#eval IO.println (BridgeTest.report ())` prints in
  pinned Lean, one line a result (Lean's C++ under test).
tests/bridge/run-bridge.py compares bin/leanforth run of BridgeTest.report with it.
Exit 0 when done, 1 when Lean fails.
"""
import os
import pathlib
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
FIX = ROOT / "tests/bridge/fixtures"
TOOLCHAIN = ".tools/elan/toolchains/leanprover--lean4---v4.35.0/bin/lean"


def default_lean():
    for base in (ROOT, ROOT.parents[2] if len(ROOT.parents) > 2 else ROOT,
                 pathlib.Path(os.environ.get("LEANFORTH_TOOLS", "/nonexistent")).parent):
        candidate = base / TOOLCHAIN
        if candidate.exists():
            return str(candidate)
    return "lean"


def run(cmd, **kw):
    done = subprocess.run(cmd, capture_output=True, text=True, cwd=ROOT, **kw)
    sys.stderr.write(done.stderr)
    return done


def main(argv):
    lean = argv[1] if len(argv) > 1 else default_lean()
    count = argv[2] if len(argv) > 2 else "200"
    with tempfile.TemporaryDirectory() as tmp:
        cases = pathlib.Path(tmp) / "cases.txt"
        if run([lean, "--run", "tests/bridge/make_cases.lean", str(cases), count]).returncode != 0:
            return 1
        text = cases.read_text(encoding="utf-8")
        literal = '"' + text.replace("\n", "\\n") + '"'
        template = (FIX / "Bridge.lean").read_text(encoding="utf-8")
        source = FIX / "BridgeTest.lean"
        source.write_text(template.replace("\nCASES\n", "\n" + literal + "\n", 1), encoding="utf-8")
        seed = FIX / "bridge.seed"
        dump = run([lean, "--run", "scripts/dump_ir.lean", str(seed.relative_to(ROOT)), "--file",
                    str(source.relative_to(ROOT))])
        if dump.returncode != 0:
            return 1
        probe = pathlib.Path(tmp) / "BridgeEval.lean"
        probe.write_text(source.read_text(encoding="utf-8")
                         + "\n#eval IO.println (BridgeTest.report ())\n", encoding="utf-8")
        evaluated = run([lean, str(probe)])
        if evaluated.returncode != 0:
            sys.stderr.write(evaluated.stdout[-2000:])
            return 1
    (FIX / "bridge.expected").write_text(evaluated.stdout, encoding="utf-8")
    print(f"bridge_fixtures: {len(evaluated.stdout.splitlines())} lines of {text.count(chr(10))} cases")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
