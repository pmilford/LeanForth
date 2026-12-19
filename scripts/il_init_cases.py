#!/usr/bin/env python3
"""Make tests/il/fixtures/init-eval.expected: Init's and Std's own functions run by pinned Lean (development only).

  python3 scripts/il_init_cases.py SEED_DIR [LEAN]

SEED_DIR holds init.seed and std.seed (docs/development/SEED.md, step 3); LEAN defaults to the
pinned toolchain's lean. It picks every compiled function (an F record) of the two seeds whose
signature (its Y record) has only types `bin/leanforth run` reads and prints (no Float, no type
argument), leaving out the compiler's own names (`_private`, `match_`, `_closed`, `_redArg`, ...);
gives each one or two calls with arguments made from a fixed table per type; and asks pinned
Lean for `#eval NAME ARG...` of each. A call Lean itself refuses (a private or protected name, an
instance it cannot find), one it warns about (a deprecation) and one that panics (its message
carries the machine's backtrace) are dropped and counted. It writes, per call, a line `case NAME` with the
arguments after it separated by tabs, a line `seeds init` or `seeds init std`, and a line `want
OUTPUT` (OUTPUT a JSON string), the format of tests/il/fixtures/run.expected; run-fixtures.py
--expected FILE --seed-dir SEED_DIR compares bin/leanforth run with it (make test-il-init).
Exit 0 when done, 1 when Lean fails.
"""
import json
import pathlib
import re
import subprocess
import sys
import tempfile

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from il_fixtures import ROOT, default_lean, lean_arg  # noqa: E402

OUT = ROOT / "tests/il/fixtures/init-eval.expected"
INTERNAL = re.compile(r"_private|\._|match_|_closed|_redArg|_lambda|_spec|proof_|_boxed|_unsafe|_aux|"
                      r"Impl$|\.go$|\.loop$|Unchecked$|hugeFuel|Test\.")
# Arguments as bin/leanforth run takes them (a String at the top unquoted), per type.
VALUES = {
    "Nat": ["0", "3", "10", "37"], "Int": ["-7", "0", "42"], "Bool": ["true", "false"],
    "String": ["hello world", "", "  Lean4 ", "12", "abc"], "Char": ["'a'", "'Z'", "'7'", "' '"],
    "UInt8": ["0", "200"], "UInt16": ["70", "65535"], "UInt32": ["4000000000", "7"],
    "UInt64": ["9223372036854775813", "5"], "USize": ["12345", "0"], "Unit": ["()"],
}
COMPOUND = {"List": 1, "Array": 1, "Option": 1, "Prod": 2}
ELEMENTS = {"Nat": ["3", "1", "2"], "Int": ["-1", "4"], "Bool": ["true", "false"], "Char": ["'a'", "'b'"],
            "String": ['"ab"', '"cd"'], "UInt8": ["1", "255"]}


def parse(types, i=0):
    """The type at i of a prefix-form list: (tree, next index); tree a name or (name, args)."""
    name = types[i]
    if name in COMPOUND:
        args, j = [], i + 1
        for _ in range(COMPOUND[name]):
            arg, j = parse(types, j)
            args.append(arg)
        return (name, args), j
    return name, i + 1


def printable(tree):
    if isinstance(tree, str):
        return tree in VALUES
    name, args = tree
    return all(printable(a) for a in args) and (name == "Prod" or isinstance(args[0], str))


def value(tree, k, top):
    """The k-th argument of a type (a String quoted unless at the top)."""
    if isinstance(tree, str):
        vals = VALUES[tree]
        v = vals[k % len(vals)]
        return v if top or tree != "String" else '"' + v + '"'
    name, args = tree
    if name == "Prod":
        return f"({value(args[0], k, False)}, {value(args[1], k + 1, False)})"
    if name == "Option":
        return "none" if k % 2 else "some " + value(args[0], k, False)
    elems = ELEMENTS.get(args[0], [value(args[0], k, False)])[: 1 + k % 3]
    return ("#[" if name == "Array" else "[") + ", ".join(elems) + "]"


def candidates(seed):
    fdecls, sigs = set(), {}
    for line in seed.read_text(encoding="utf-8").splitlines():
        if line.startswith("F "):
            fdecls.add(line.split(" ")[1])
        elif line.startswith("Y "):
            fields = line.split(" ")
            sigs[fields[1]] = fields[3:]
    for name in sorted(sigs):
        if name not in fdecls or INTERNAL.search(name) or "type" in sigs[name]:
            continue
        trees, i, types = [], 0, sigs[name]
        while i < len(types):
            tree, i = parse(types, i)
            trees.append(tree)
        if all(printable(t) for t in trees):
            yield name, trees[:-1]


def main(argv):
    if len(argv) < 2:
        print(__doc__.strip().splitlines()[2], file=sys.stderr)
        return 1
    seeds, lean = pathlib.Path(argv[1]), argv[2] if len(argv) > 2 else default_lean()
    cases = []
    for part in ("init", "std"):
        for name, params in candidates(seeds / f"{part}.seed"):
            for k in range(1 if not params else 2):
                args = [value(t, k + i, True) for i, t in enumerate(params)]
                kinds = [t if isinstance(t, str) else "" for t in params]
                cases.append((name, args, kinds, "init" if part == "init" else "init std"))
    evals = []
    for k, (name, args, kinds, _) in enumerate(cases):
        shown = " ".join(lean_arg(a, kinds[i]) for i, a in enumerate(args))
        evals.append(f'#eval IO.println "--8<-- {k}"\n#eval {name} {shown}')
    with tempfile.TemporaryDirectory() as tmp:
        path = pathlib.Path(tmp) / "InitEval.lean"
        path.write_text("import Std\n" + "\n".join(evals) + "\n", encoding="utf-8")
        run = subprocess.run([lean, str(path)], capture_output=True, text=True, timeout=1800)
    pieces = re.split(r"^--8<-- (\d+)\n", run.stdout, flags=re.M)
    outputs = {int(pieces[i]): pieces[i + 1] for i in range(1, len(pieces) - 1, 2)}
    lines, dropped, warned, panicked = [], 0, 0, 0
    for k, (name, args, _, part) in enumerate(cases):
        out = outputs.get(k)
        if out is None or re.search(r"\.lean:\d+:\d+: error", out):
            dropped += 1
            continue
        if re.search(r"\.lean:\d+:\d+: warning", out):   # a deprecation note: not #eval's value
            warned += 1
            continue
        if "PANIC" in out or "backtrace:" in out:   # a panic: its message carries this machine's backtrace
            panicked += 1
            continue
        lines += ["case " + "\t".join([name, *args]), "seeds " + part,
                  "want " + json.dumps(out.rstrip("\n"), ensure_ascii=False)]
    if not lines:
        sys.stderr.write(run.stdout + run.stderr)
        return 1
    OUT.write_text("\n".join(lines) + "\n", encoding="utf-8")
    print(f"il_init_cases: {len(cases)} calls, {len(lines) // 3} written, {dropped} refused by Lean, "
          f"{warned} with a warning, {panicked} panicked")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
