#!/usr/bin/env python3
"""Make the fixtures of tests/bridge/ with pinned Lean (development only; docs/development/BRIDGE.md).
  python3 scripts/bridge_fixtures.py [LEAN] [COUNT]
LEAN defaults to the pinned toolchain's lean (.tools of the main checkout, or LEANFORTH_TOOLS); COUNT
(default 200) is the number of Init constants make_cases.lean takes. It writes:
- tests/bridge/fixtures/BridgeTest.lean: tests/bridge/fixtures/Bridge.lean with its CASES line
  replaced by the cases of `lean --run tests/bridge/make_cases.lean`, the review's probe cases
  (probe_cases below) and the re-check's (recheck_cases), as a string literal;
- tests/bridge/fixtures/bridge.seed: its seed (scripts/dump_ir.lean --file --reached), the Lean code the
  test runs in Forth;
- tests/bridge/fixtures/bridge.expected: what `#eval IO.println (BridgeTest.report 0)` prints in
  pinned Lean, one line a result (Lean's C++ under test);
- tests/bridge/fixtures/bridge-deep.expected: what `BridgeTest.deepCheck DEEP` prints (a term a
  million levels deep through instantiate1 and eqv: run's stacks).
tests/bridge/run-bridge.py compares bin/leanforth run of BridgeTest.report with the first, and
with --deep of BridgeTest.deepCheck with the second.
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
# The depth of BridgeTest.deepCheck's term: past what bin/leanforth run's stacks held before the
# re-check's L1 (-d 16M -r 16M: THROW -5 near 500,000 levels for instantiate1, -3 near 600,000
# for eqv), within what they hold now (2-3 million, docs/development/BRIDGE.md "Recursion").
DEEP = 1000000


def default_lean():
    for base in (ROOT, ROOT.parents[2] if len(ROOT.parents) > 2 else ROOT,
                 pathlib.Path(os.environ.get("LEANFORTH_TOOLS", "/nonexistent")).parent):
        candidate = base / TOOLCHAIN
        if candidate.exists():
            return str(candidate)
    return "lean"


def probe_cases():
    """The review's probe cases (docs/development/forth-reviews/2026-12-19-translation-bridge.md,
    finding M1), in Bridge.lean's encoding: bvars at and past 2^16 and 2^20, mdata of each data
    value, projections, lets of both nondep values, literals at 2^62, 2^64 and past, levels of
    every kind with mvars, names for the orders, terms with the mvars of context 7, and fvars for
    abstract."""
    def nm(s):
        return "N 1 s" + s
    t = f"c {nm('T')} 0"
    out = [f"b {i}" for i in (0, 1, 2, 65535, 65536, 65537, 100000, 1048571)]
    for i in (65535, 1048571):
        out += [f"l {nm('x')} 0 {t} b {i}", f"p {nm('x')} 1 b {i} b {i}",
                f"l {nm('x')} 2 {t} l {nm('y')} 3 b {i} a b {i} b 1"]
    out += [f"d 1 {nm('k')} vn 1 b 0", f"d 2 {nm('a')} vs hi {nm('b')} vb 1 a c {nm('f')} 0 b 0",
            "d 0 b 0", f"d 1 {nm('k')} vN {nm('q')} d 1 {nm('k')} vn 2 b 1",
            f"d 1 {nm('k')} vn 1 m {nm('a')}", f"l {nm('x')} 0 {t} d 1 {nm('k')} vs % a b 0 m {nm('b')}"]
    out += [f"d 1 {nm(k)} {v} b 0" for k, v in
            (("k", "vb 0"), ("k", "vb 1"), ("k", "vs b"), ("k", "vs a"), ("j", "vs a"))]
    out += [f"d 2 {nm('k')} vn 3 {nm('j')} vn {j} b 0" for j in (1, 2)]
    out += [f"j {nm('Prod')} 0 b 0", f"j {nm('Prod')} 1 a c {nm('f')} 0 b 2", f"j {nm('P')} 1000 b 0",
            f"j {nm('P')} 0 m {nm('b')}", f"j {nm('Q')} 0 b 0",
            f"l {nm('x')} 0 {t} j {nm('P')} 0 a m {nm('d1')} b 0 b 0"]
    for nd in "01":
        out += [f"t {nm('y')} {t} b 0 b 0 {nd}", f"t {nm('y')} b 1 b 2 a b 0 b 3 {nd}",
                f"l {nm('x')} 0 {t} t {nm('y')} b 0 m {nm('a')} a b 1 b 0 {nd}"]
    out.append(f"t {nm('z')} b 1 b 2 a b 0 b 3 0")
    out += [f"n {v}" for v in ("0", "18446744073709551615", "18446744073709551616",
                               "340282366920938463463374607431768211456", "4611686018427387903",
                               "4611686018427387904")]
    out += [f"S {s}" for s in ("%", "abc", "%E2%82%AC", "abd")]

    def u(s):
        return "u " + nm(s)

    def v(s):
        return "v " + nm(s)
    levels = ["0", "+ 0", f"M {u('u')} {u('v')}", f"I {u('u')} 0", f"I 0 {u('u')}", "M + + 0 + 0", v('m'),
              f"M {v('u')} {v('u')}", f"M {v('w')} + 0", f"I {v('w')} {v('v')}", f"I {v('v')} + {v('m')}",
              f"M {u('p')} {v('v')}", f"M + {v('w')} {v('w')}", f"I + 0 {v('u')}",
              f"M {v('v')} M {v('v')} {u('p')}", f"M M {v('w')} {u('p')} {v('w')}", f"+ + {v('w')}",
              f"M + + {v('w')} {v('w')}", f"I {u('p')} {v('w')}"]
    out += [f"s {lv}" for lv in levels]
    out += [f"c {nm('C')} 3 {u('u')} {v('w')} M 0 {v('v')}", f"c {nm('C')} 3 {v('u')} 0 0",
            f"c {nm('C')} 3 0 0 {v('u')}", f"c {nm('C')} 0"]
    out += [f"c {n} 0" for n in ("N 2 sNat n1", "N 2 sNat sadd", "N 1 sNat", "N 3 sNat sadd n0",
                                 "N 2 n3 sx", "N 2 n3 n4", "N 0", "N 2 sNat sadd")]
    for n in ("N 2 sx n1", "N 2 sx n2", "N 1 sx", "N 2 sx sa"):
        out += [f"f {n}", f"m {n}"]
    out += [f"l {nm('z')} 0 {t} a a m {nm('d1')} b 0 b 0", f"a a a m {nm('d6')} b 0 b 1 b 2",
            f"l {nm('z')} 0 {t} a m {nm('d2')} a c {nm('S')} 0 b 0", f"a m {nm('k')} b 0",
            f"a a m {nm('f')} b 0 b 1", f"a a a m {nm('f')} b 0 b 1 b 2", f"a m {nm('md')} b 3",
            f"s v {nm('m')}", f"a m {nm('s')} b 0", f"p {nm('a')} 1 m {nm('s')} a m {nm('d2')} b 0",
            f"a m {nm('d8')} m {nm('a')}", f"a m {nm('d7')} f {nm('x')}"]
    for k in range(1, 5):
        e = f"a a f N 2 sx n0 f N 2 sx n{k - 1} b {k}"
        for j in range(k):
            e = f"l {nm('a')} 0 b {j} " + e
        out.append(e)
    out += [f"l {nm('a')} 0 {t} a m N 2 sx n0 f N 2 sx n0", f"p {nm('a')} 0 {t} p {nm('b')} 0 b 0 a b 1 b 2",
            f"l {nm('a')} 0 {t} l {nm('b')} 0 {t} l {nm('c')} 0 {t} l {nm('d')} 0 {t} a a a b 0 b 1 b 4 b 5",
            f"l {nm('a')} 0 {t} t {nm('y')} b 0 b 1 a b 0 b 2 1",
            f"a c {nm('Nat')} 0 b 0", f"l {nm('a')} 0 c {nm('Nat')} 0 a c {nm('Nat')} 0 b 1"]
    return out + recheck_cases()


def recheck_cases():
    """The re-check's term cases (docs/development/forth-reviews/
    2026-12-19-translation-bridge-recheck.md): binders over bvars at 2^16 and 70000, a let under a
    lambda, a projection at 2^32, mdata of two values, a constant with three levels, a beta redex."""
    return ["l N 1 sx 0 c N 1 sT 0 l N 1 sy 0 b 1 a a b 0 b 1 b 2",
            "t N 1 sl b 0 b 1 l N 1 sx 1 b 0 j N 1 sP 2 b 3 0",
            "d 1 N 1 sk vn 5 l N 1 sx 0 b 0 a b 1 b 70000",
            "p N 1 sx 0 s M v N 1 su u N 1 sp l N 1 sy 0 b 0 b 2",
            "a b 65537 b 65536",
            "l N 1 sx 3 b 65536 t N 1 sl b 0 b 70001 b 2 1",
            "j N 1 sQ 4294967296 a b 0 b 1",
            "c N 2 sA sb 2 I v N 1 sw 0 M + 0 u N 1 sq",
            "a l N 1 sx 0 b 0 b 0 n 3",
            "l N 1 sx 2 b 0 l N 1 sy 0 b 1 d 2 N 1 sa vb 1 N 1 sb vs %E2%80%8Bab a b 2 b 0"]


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
        text = cases.read_text(encoding="utf-8") + "".join(c + "\n" for c in probe_cases())
        literal = '"' + text.replace("\n", "\\n") + '"'
        template = (FIX / "Bridge.lean").read_text(encoding="utf-8")
        source = FIX / "BridgeTest.lean"
        source.write_text(template.replace("\nCASES\n", "\n" + literal + "\n", 1), encoding="utf-8")
        seed = FIX / "bridge.seed"
        # --reached: of Lean's initialisers (most of Lean) only those the test's code reaches.
        dump = run([lean, "--run", "scripts/dump_ir.lean", str(seed.relative_to(ROOT)), "--file",
                    str(source.relative_to(ROOT)), "--reached"])
        if dump.returncode != 0:
            return 1
        probe = pathlib.Path(tmp) / "BridgeEval.lean"
        probe.write_text(source.read_text(encoding="utf-8")
                         + f"\n#eval IO.println (BridgeTest.deepCheck {DEEP})\n"
                         + "#eval IO.println (BridgeTest.report 0)\n", encoding="utf-8")
        evaluated = run([lean, str(probe)])
        if evaluated.returncode != 0:
            sys.stderr.write(evaluated.stdout[-2000:])
            return 1
    deep, report = evaluated.stdout.split("\n", 1)
    (FIX / "bridge-deep.expected").write_text(deep + "\n", encoding="utf-8")
    (FIX / "bridge.expected").write_text(report, encoding="utf-8")
    print(f"bridge_fixtures: {len(report.splitlines())} lines of {text.count(chr(10))} cases; {deep}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
