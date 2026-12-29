#!/usr/bin/env python3
"""LeanForth's parser against pinned Lean, node for node (converter slice 1a;
docs/user/PARSE.md, docs/programming/SYNTAX_DATA.md).

The syntax data is made first, by scripts/export-syntax.sh for Init (no
export bound: `-`), unless --data names a file. Then each input is parsed
twice: by pinned Lean 4.35.0 (tests/syntax/lean-trees.lean) and by
`bin/leanforth parse --all --syntax DATA`, and the two outputs are compared
command by command: every node, atom, identifier and position of a tree; for
a command with a parse error, its position (LeanForth's messages are not
Lean's words). A harness self-test first checks that a changed tree is told
apart.

  hand   the hand files tests/front/hand/*.lean, a copy of the first with CR LF
         line ends, tests/syntax/errors.lean, a file of parse errors, and
         two files with a `prelude` and a `module` header, and
         tests/syntax/commands.lean (commands other than theorems) and
         tests/syntax/open-in/*.lean (`open X in` with X's scoped syntax)
         (make reference-parse-hand): every command equal, every error at
         Lean's position, and exit 4 exactly for the files with an error;
         then the files of tests/syntax/refused/, which LeanForth stops in:
         exit 2, the commands before the stop equal, the stop inside the
         command Lean reads next.
  init   every theorem of Init proved by a `by` block of two or more tactics,
         one after the other (lean-trees.lean's corpus; make
         reference-parse-init, daily): the counts equal, different and
         refused (by cause), and exit 1 on any difference or refusal.

Usage: LEAN=... GFORTH=... python3 tests/syntax/check_parse.py (hand|init)
       [--data FILE] [--work DIR]
Untrusted test tooling: it compares parse trees only; nothing is elaborated
or checked.
"""
import argparse
import os
import pathlib
import re
import subprocess
import sys
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[2] / "scripts"))
import lean_pin  # noqa: E402  $LEAN or the pinned Lean, refused unrun when an elan proxy

ROOT = pathlib.Path(__file__).resolve().parents[2]
GFORTH = os.environ.get("GFORTH", "gforth")
LIMIT = 1800
TREES = "tests/syntax/lean-trees.lean"


def run(cmd, **kw):
    return subprocess.run(cmd, cwd=ROOT, stdin=subprocess.DEVNULL, capture_output=True,
                          text=True, timeout=LIMIT, **kw)


def lean_run(args):
    """lean --run TREES ARGS with the toolchain's bin first on PATH."""
    lean = lean_pin.pinned_lean()
    env = dict(os.environ)
    prefix = run([lean, "--print-prefix"]).stdout.strip()
    env["PATH"] = f"{prefix}/bin:{env.get('PATH', '')}"
    out = run([lean, "-DwarningAsError=true", "--run", TREES] + args, env=env)
    if out.returncode != 0:
        sys.exit(f"check_parse: Lean failed ({out.returncode}): {out.stderr[-2000:]}")
    return out


def syntax_data(work, given):
    if given:
        return given
    data = work / "init.syntax.ndjson"
    env = dict(os.environ, LEAN=lean_pin.pinned_lean())
    out = run(["bash", "scripts/export-syntax.sh", str(data), "-", "Init"], env=env)
    if out.returncode != 0:
        sys.exit(f"check_parse: scripts/export-syntax.sh failed: {out.stderr[-2000:]}")
    return data


def forth_parse(data, path):
    env = dict(os.environ, GFORTH=GFORTH)
    return run(["bin/leanforth", "parse", "--all", "--syntax", str(data), str(path)], env=env)


def commands(text):
    """The commands of an output: each a list of lines, an error by its position."""
    out = []
    for line in text.splitlines():
        if line.startswith("command "):
            out.append([line])
        elif line.startswith("error "):
            out.append([" ".join(line.split()[:2])])
        elif line.strip() and out and out[-1][0].startswith("command "):
            out[-1].append(line.rstrip())
    return out


def first_difference(a, b):
    for i, (x, y) in enumerate(zip(a + ["<end>"], b + ["<end>"])):
        if x != y:
            return i, x, y
    return None


def compare(lean, forth):
    """(equal, [(lean command, line, Lean's, LeanForth's)]) of two outputs."""
    a, b = commands(lean), commands(forth)
    equal, diffs = 0, []
    for k in range(max(len(a), len(b))):
        x = a[k] if k < len(a) else ["<none>"]
        y = b[k] if k < len(b) else ["<none>"]
        if x == y:
            equal += 1
        else:
            diffs.append((x[0],) + first_difference(x, y))
    return equal, diffs


def self_test():
    tree = "command 1:0\nnode k\n  atom \"a\" @0\n  ident \"x\" @2\n"
    assert compare(tree, tree) == (1, [])
    for wrong in (tree.replace("@2", "@3"), tree.replace("node k", "node j"),
                  tree.replace("  ident \"x\" @2\n", ""), tree + "command 2:0\nmissing\n",
                  "error 1:4 unexpected token\n"):
        assert compare(tree, wrong)[1], wrong
    assert compare("error 3:1 expected term\n", "error 3:1 unexpected token\n") == (1, [])


AT_ONCE = 12    # Lean keeps some 0.4 GB for each file until it ends: all 64 in one run took 25 GB (2026-12-28)


def lean_files(files):
    """[(path, Lean's trees)] of the files, a run of Lean for each AT_ONCE of them."""
    lean = "".join(lean_run(["file"] + [str(f) for f in files[i:i + AT_ONCE]]).stdout
                   for i in range(0, len(files), AT_ONCE))
    parts = re.split(r"^file (.*)\n", lean, flags=re.M)[1:]
    if len(parts) != 2 * len(files):
        sys.exit(f"check_parse: Lean printed {len(parts) // 2} of {len(files)} files")
    return list(zip(parts[0::2], parts[1::2]))


def position(cmd):
    line, col = cmd[0].split()[1].split(":")
    return int(line), int(col)


def refused(data):
    """The files LeanForth stops in: the number of them that did not stop as they should."""
    files = sorted((ROOT / "tests/syntax/refused").glob("*.lean"))
    bad = 0
    for path, trees in lean_files([f.relative_to(ROOT) for f in files]):
        forth = forth_parse(data, path)
        a, b = commands(trees), commands(forth.stdout)
        k = len(b) - 1
        ok = (forth.returncode == 2 and k >= 0 and b[:k] == a[:k]
              and re.search(r"^error \S+ stopped: unsupported: ", forth.stdout, re.M)
              and (k + 1 >= len(a) or position(b[k]) < position(a[k + 1])))
        bad += not ok
        print(f"{pathlib.Path(path).name}: {'stopped after' if ok else 'NOT stopped as expected after'} "
              f"{k} equal commands, exit {forth.returncode} {forth.stdout.splitlines()[-1:]}")
    return bad


def hand(data, work):
    crlf = work / "crlf.lean"
    first = sorted((ROOT / "tests/front/hand").glob("*.lean"))[0]
    crlf.write_bytes(first.read_bytes().replace(b"\r\n", b"\n").replace(b"\n", b"\r\n"))
    files = sorted((ROOT / "tests/front/hand").glob("*.lean")) + [crlf] + [
        ROOT / "tests/syntax" / n for n in ("errors.lean", "header-prelude.lean", "header-module.lean",
                                            "commands.lean")] + sorted(
        (ROOT / "tests/syntax/open-in").glob("*.lean"))
    bad = 0
    for path, trees in lean_files(files):
        forth = forth_parse(data, path)
        equal, diffs = compare(trees, forth.stdout)
        want = 4 if "\nerror " in "\n" + trees else 0
        name = pathlib.Path(path).name
        if diffs or forth.returncode != want:
            bad += 1
            print(f"{name}: {equal} equal, {len(diffs)} different, exit {forth.returncode} "
                  f"(expected {want}); first: {diffs[:1]} {forth.stderr[-300:]}")
        else:
            print(f"{name}: {equal} commands equal, exit {want}")
    print(f"check_parse hand: {len(files) - bad} of {len(files)} files equal")
    stops = refused(data)
    return 1 if bad or stops else 0


def init(data, work):
    corpus = work / "init-corpus.lean"
    lean = lean_run(["corpus", str(corpus)])
    forth = forth_parse(data, corpus)
    equal, diffs = compare(lean.stdout, forth.stdout)
    causes = {}
    for d in diffs:
        cause = "different"
        m = re.search(r"stopped: (\w+)", forth.stdout) if d[3].startswith("error") else None
        if m:
            cause = "refused: " + m.group(1)
        causes[cause] = causes.get(cause, 0) + 1
    print(f"check_parse init: {lean.stderr.strip()}")
    print(f"check_parse init: {equal} equal, {len(diffs)} not ({causes}), LeanForth exit "
          f"{forth.returncode}")
    for d in diffs[:10]:
        print("  ", d)
    return 1 if diffs or forth.returncode != 0 else 0


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("mode", choices=["hand", "init"])
    ap.add_argument("--data")
    ap.add_argument("--work", default=None)
    args = ap.parse_args()
    self_test()
    work = pathlib.Path(args.work or ROOT / ".claude/work" / f"parse-{args.mode}")
    work.mkdir(parents=True, exist_ok=True)
    data = syntax_data(work, args.data)
    return hand(data, work) if args.mode == "hand" else init(data, work)


if __name__ == "__main__":
    sys.exit(main())
