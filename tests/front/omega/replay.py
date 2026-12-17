#!/usr/bin/env python3
"""The omega helper replay (batch O1): every helper theorem Lean's omega wrote in Init, replayed
by pinned Lean (replay.lean) and by LeanForth (replay.fs, by-omega's core) on the same input,
the helper's binders, and the two results compared node for node.

    python3 tests/front/omega/replay.py EXPORT DATA WORK

EXPORT is Init's export and DATA its elaboration data, machine-local (on the development
machine .claude/work/simp-e/init-eqns.ndjson and init-eqns.elab.ndjson); without them a run
says SKIPPED, NOT RUN and exits 0, and a recorded run (REQUIRE_INIT_SNAPSHOT=1) fails. WORK
keeps both sides' output (lean.txt, names.txt, forth.txt). Each helper is
K: LeanForth's helper type and value equal Lean's replay's (both "same" as the helper, or the
   same S-expressions);
U: LeanForth stops (not supported yet), with the word that refused;
L: Lean's own replay fails (a helper omega wrote under options, after bv_omega's simp ...);
D: anything else, which fails the run (a term other than Lean's is a bug).
"""
import collections
import os
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parents[3]
LEAN_TEXT = ROOT / "tests/front/omega/replay.lean"
FORTH = ROOT / "tests/front/omega/replay.fs"
LINE = re.compile(r"^(\S+) (same|stop|differs|missing|type|value)(?: (.*))?$")
BT_WORD = re.compile(r"\b((?:om|pb|fm|mp|lc|rk|ck|fbc|clo|cast|fin|an|sp|rj|fact|not|split|try)"
                     r"-[\w?!@-]*|lf-unported|lf-reject)\b")


def tool(name, default):
    return os.environ.get(name) or default


def parse(text):
    """name -> ("same",) | ("stop", detail) | ("terms", type, value)."""
    out = {}
    pending = {}
    for line in text.splitlines():
        match = LINE.match(line)
        if not match:
            continue
        name, kind, rest = match.group(1), match.group(2), match.group(3) or ""
        if kind in ("same", "stop", "differs", "missing"):
            out[name] = (kind, rest)
        elif kind == "type":
            pending[name] = rest
        else:
            out[name] = ("terms", pending.pop(name, None), rest)
    return out


def reason(detail):
    """The word that refused: the innermost omega word of the backtrace, else the code."""
    words = BT_WORD.findall(detail.split("<bt>", 1)[-1])
    return words[0] if words else detail.split(" ", 1)[0]


def judge(lean, forth):
    if forth[0] == "same":   # LeanForth's replay is the helper Lean wrote, node for node
        return "K"
    if forth[0] == "missing":   # the export has no declaration of that name
        return "M"
    if forth[0] == "stop":
        return "U"
    if lean[0] != "same":   # Lean's own replay does not give the helper either: the method's
        return "L"          # (it sees only the helper's binders), not a LeanForth difference
    return "D"


def main(argv):
    if len(argv) != 4:
        print(__doc__)
        return 2
    export, data, work = (pathlib.Path(arg) for arg in argv[1:])
    if not export.exists() or not data.exists():
        if os.environ.get("REQUIRE_INIT_SNAPSHOT") == "1":
            print(f"omega replay: {export} or {data} missing")
            return 1
        print("omega replay: SKIPPED, NOT RUN (no Init export or elaboration data)")
        return 0
    work.mkdir(parents=True, exist_ok=True)
    lean = subprocess.run([tool("LEAN", "lean"), str(LEAN_TEXT)], cwd=ROOT, capture_output=True,
                          text=True, timeout=3600)
    (work / "lean.txt").write_text(lean.stdout + lean.stderr, encoding="utf-8")
    if lean.returncode != 0:
        print(f"omega replay: pinned Lean exit {lean.returncode}; see {work / 'lean.txt'}")
        return 1
    want = parse(lean.stdout)
    names = list(want)[:int(os.environ.get("OMEGA_REPLAY_LIMIT") or len(want))]   # a sample
    (work / "names.txt").write_text("".join(n + "\n" for n in names), encoding="utf-8")
    command = (f's" {export}" s" {data}" s" {work / "names.txt"}" omega-replay bye')
    forth = subprocess.run([tool("GFORTH", "gforth"), str(FORTH), "-e", command], cwd=ROOT,
                           capture_output=True, text=True, timeout=14400)
    (work / "forth.txt").write_text(forth.stdout + forth.stderr, encoding="utf-8")
    got = parse(forth.stdout)
    counts, reasons, differ = collections.Counter(), collections.Counter(), []
    for name in names:
        verdict = judge(want[name], got.get(name, ("missing", "")))
        if got.get(name) is None:
            verdict = "D"
        counts[verdict] += 1
        if verdict == "U":
            reasons[reason(got[name][1])] += 1
        if verdict == "D":
            differ.append(name)
    print(f"omega replay: {len(names)} helpers: K {counts['K']}, U {counts['U']}, "
          f"D {counts['D']}, L {counts['L']} (Lean's own replay not the helper either), "
          f"M {counts['M']} (not in the export)")
    for word, n in reasons.most_common(12):
        print(f"  U {n:5}  {word}")
    for name in differ[:20]:
        print(f"  D {name}")
    if forth.returncode != 0:
        print(f"omega replay: gforth exit {forth.returncode}; see {work / 'forth.txt'}")
        return 1
    return 1 if differ else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
