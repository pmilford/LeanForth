#!/usr/bin/env python3
"""The bridge's differential test (docs/development/BRIDGE.md): bin/leanforth run of the Lean
function BridgeTest.report (or another, with --name) on tests/bridge/fixtures/bridge.seed, its
lines against pinned Lean's in tests/bridge/fixtures/bridge.expected (scripts/bridge_fixtures.py).
  python3 tests/bridge/run-bridge.py [--name NAME] [--only WORD...] [--deep]
--only compares only the expected lines whose first word is one of WORD (and `case`), for a
report of fewer lines (BridgeTest.dataReport prints `case` and `data`). --deep runs
BridgeTest.deepCheck on the depth of tests/bridge/fixtures/bridge-deep.expected (a million) and
compares its line: the term fits only run's stacks (the re-check's L1, BRIDGE.md "Recursion").
Prints `N of M lines equal` and the first differences; exit 0 when all are equal, 1 otherwise,
2 when the run fails.
GFORTH names the engine as for bin/leanforth.
"""
import argparse
import pathlib
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent.parent
FIX = ROOT / "tests/bridge/fixtures"
ESCAPES = {"n": "\n", "t": "\t", "\\": "\\", '"': '"', "r": "\r"}


def unquote(text):
    """A String as Lean's #eval prints it: quoted, with \\n, \\t, \\\\, \\" and \\xHH escapes."""
    text = text.strip()
    if not (text.startswith('"') and text.endswith('"')):
        return None
    out, i, body = [], 0, text[1:-1]
    while i < len(body):
        c = body[i]
        if c == "\\" and i + 1 < len(body):
            e = body[i + 1]
            if e == "x":
                out.append(chr(int(body[i + 2:i + 4], 16)))
                i += 4
                continue
            if e == "u":
                end = body.index("}", i)
                out.append(chr(int(body[i + 3:end], 16)))
                i = end + 1
                continue
            out.append(ESCAPES.get(e, e))
            i += 2
            continue
        out.append(c)
        i += 1
    return "".join(out)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--name", default="BridgeTest.report")
    ap.add_argument("--only", nargs="*")
    ap.add_argument("--deep", action="store_true")
    args = ap.parse_args()
    expected, arg = FIX / "bridge.expected", "0"
    if args.deep:
        expected = FIX / "bridge-deep.expected"
        args.name, arg = "BridgeTest.deepCheck", expected.read_text(encoding="utf-8").split()[1]
    run = subprocess.run([str(ROOT / "bin/leanforth"), "run", "--seed", str(FIX / "bridge.seed"),
                          args.name, arg], capture_output=True, text=True)
    got = unquote(run.stdout) if run.returncode == 0 else None
    if got is None:
        print(f"run-bridge: bin/leanforth run exited {run.returncode}: {(run.stderr or run.stdout)[-800:]}")
        return 2
    want = expected.read_text(encoding="utf-8").splitlines()
    if args.only:
        keep = set(args.only) | {"case"}
        want = [w for w in want if w.split(" ", 1)[0] in keep]
    got = got.splitlines()
    same = sum(1 for g, w in zip(got, want) if g == w)
    print(f"run-bridge: {args.name}: {same} of {len(want)} lines equal" +
          ("" if len(got) == len(want) else f" ({len(got)} lines printed)"))
    shown, case = 0, "?"
    for g, w in zip(got, want):
        if w.startswith("case "):
            case = w
        if g != w and shown < 12:
            print(f"  {case}\n    want {w[:300]}\n    got  {g[:300]}")
            shown += 1
    return 0 if same == len(want) == len(got) else 1


if __name__ == "__main__":
    sys.exit(main())
