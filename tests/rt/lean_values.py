#!/usr/bin/env python3
"""Pinned Lean's values for the runtime's words (src/rt; docs/development/RUNTIME.md).

Writes a Lean program of a few hundred calls -- Nat and Int, small and big, the
fixed-width families at their edges, Float -- runs it with pinned Lean 4.35.0
(`lean --run`), and writes its output, tests/rt/lean-values.txt: one line per
call, itself Forth that tests/rt/lean-values.fs replays (a kind word, the
runtime word, the arguments and Lean's result, all decimal; fixed-width values
and Float as their bit patterns). Python and Lean are used only to make the
fixture; the replay is Forth.

Usage: python3 tests/rt/lean_values.py [--check] LEAN   (--check: make reference-rt)
"""
import pathlib
import random
import struct
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent
rng = random.Random(20261218)

SMALL = [0, 1, 2, 3, 7, 255, 256, 65535, 2**31 - 1, 2**31, 2**32, 2**62, 2**63 - 1]
BIG = [2**63, 2**64 - 1, 2**64, 2**64 + 1, 2**100 + 12345, 3**80, 10**30 + 7]


def nats(k):
    pool = SMALL + BIG
    return [rng.choice(pool) if rng.random() < 0.6 else rng.getrandbits(rng.choice([8, 40, 70, 130]))
            for _ in range(k)]


def ints(k):
    return [n if rng.random() < 0.5 else -n for n in nats(k)]


lines = []   # (Lean expression printing the line)


def emit(kind, word, args, lean_args, result):
    shown = " ".join(str(a) for a in args)
    lines.append(f'  IO.println s!"{kind} {word} {shown} {{{result}}}"')


NAT2 = [("nat-add", "a + b"), ("nat-sub", "a - b"), ("nat-mul", "a * b"), ("nat-div", "a / b"),
        ("nat-mod", "a % b"), ("nat-gcd", "Nat.gcd a b"), ("nat-land", "a &&& b"),
        ("nat-lor", "a ||| b"), ("nat-lxor", "a ^^^ b")]
NATB = [("nat-dec-eq", "decide (a = b)"), ("nat-dec-lt", "decide (a < b)"), ("nat-dec-le", "decide (a <= b)")]
INT2 = [("int-add", "a + b"), ("int-sub", "a - b"), ("int-mul", "a * b"), ("int-div", "Int.tdiv a b"),
        ("int-mod", "Int.tmod a b"), ("int-ediv", "a / b"), ("int-emod", "a % b")]
INTB = [("int-dec-eq", "decide (a = b)"), ("int-dec-lt", "decide (a < b)"), ("int-dec-le", "decide (a <= b)")]


def nat(v):
    return f"({v} : Nat)"


def int_(v):
    return f"({v} : Int)"


def bool_(e):
    return f"(if {e} then 1 else 0)"


for word, op in NAT2:
    for a, b in zip(nats(12), nats(12)):
        emit("nn-n", word, [a, b], None, f"let a := {nat(a)}; let b := {nat(b)}; {op}")
for word, op in NATB:
    for a, b in list(zip(nats(6), nats(6))) + [(5, 5), (2**64, 2**64)]:
        emit("nn-b", word, [a, b], None, f"let a := {nat(a)}; let b := {nat(b)}; {bool_(op)}")
for a in nats(10):
    emit("n-n", "nat-log2", [a], None, f"Nat.log2 {nat(a)}")
for a, s in [(rng.choice(SMALL + BIG), rng.choice([0, 1, 5, 63, 64, 65, 130])) for _ in range(16)]:
    emit("nn-n", "nat-shiftl", [a, s], None, f"{nat(a)} <<< {nat(s)}")
    emit("nn-n", "nat-shiftr", [a, s], None, f"{nat(a)} >>> {nat(s)}")
for a, e in [(rng.choice([0, 1, 2, 3, 10, 2**40, 2**64 + 1]), rng.choice([0, 1, 2, 7, 64, 100]))
             for _ in range(12)]:
    emit("nn-n", "nat-pow", [a, e], None, f"{nat(a)} ^ {nat(e)}")
for word, op in INT2:
    for a, b in list(zip(ints(12), ints(12))) + [(7, 0), (-7, 0), (-2**31, -1), (-7, 2), (7, -2)]:
        emit("ii-i", word, [a, b], None, f"let a := {int_(a)}; let b := {int_(b)}; {op}")
for word, op in INTB:
    for a, b in zip(ints(6), ints(6)):
        emit("ii-b", word, [a, b], None, f"let a := {int_(a)}; let b := {int_(b)}; {bool_(op)}")
for a in ints(8):
    emit("i-i", "int-neg", [a], None, f"- {int_(a)}")
    emit("i-n", "nat-abs", [a], None, f"Int.natAbs {int_(a)}")

# The fixed-width families: arguments and results are bit patterns (toBitVec.toNat).
FAMILIES = [("uint8", "UInt8", 8, False), ("uint16", "UInt16", 16, False), ("uint32", "UInt32", 32, False),
            ("uint64", "UInt64", 64, False), ("usize", "USize", 64, False), ("int8", "Int8", 8, True),
            ("int16", "Int16", 16, True), ("int32", "Int32", 32, True), ("int64", "Int64", 64, True)]
FIX2 = [("add", "a + b"), ("sub", "a - b"), ("mul", "a * b"), ("div", "a / b"), ("mod", "a % b"),
        ("land", "a &&& b"), ("lor", "a ||| b"), ("xor", "a ^^^ b"), ("shift-left", "a <<< b"),
        ("shift-right", "a >>> b")]
FIXB = [("dec-eq", "decide (a = b)"), ("dec-lt", "decide (a < b)"), ("dec-le", "decide (a <= b)")]


def pattern(bits):
    edges = [0, 1, 2, 2**(bits - 1) - 1, 2**(bits - 1), 2**bits - 1, 2**bits - 2]
    return rng.choice(edges) if rng.random() < 0.5 else rng.getrandbits(bits)


def fixed(lean_type, bits, signed, v):
    if signed and v >= 2**(bits - 1):
        v -= 2**bits
    return f"({v} : {lean_type})"


for name, lean_type, bits, signed in FAMILIES:
    for op, expr in FIX2:
        for _ in range(3):
            a, b = pattern(bits), pattern(bits)
            if op in ("div", "mod") and rng.random() < 0.3:
                b = 0
            emit("ww-w", f"{name}-{op}", [a, b], None,
                 f"let a := {fixed(lean_type, bits, signed, a)}; let b := {fixed(lean_type, bits, signed, b)};"
                 f" ({expr}).toBitVec.toNat")
    for op, expr in FIXB:
        for _ in range(2):
            a, b = pattern(bits), pattern(bits)
            emit("ww-b", f"{name}-{op}", [a, b], None,
                 f"let a := {fixed(lean_type, bits, signed, a)}; let b := {fixed(lean_type, bits, signed, b)};"
                 f" {bool_(expr)}")
    for _ in range(2):
        a = pattern(bits)
        emit("w-w", f"{name}-neg", [a], None, f"(- {fixed(lean_type, bits, signed, a)}).toBitVec.toNat")
        emit("w-w", f"{name}-complement", [a], None,
             f"(~~~ {fixed(lean_type, bits, signed, a)}).toBitVec.toNat")
    if not signed:
        a = pattern(bits)
        emit("w-w", f"{name}-log2", [a], None, f"({lean_type}.log2 {fixed(lean_type, bits, signed, a)}).toNat")

# Float: arguments and results as their bit patterns (Float.toBits).
FLOATS = ["1.5", "2.25", "-3.0", "0.1", "1e300", "-1e-300", "0.0", "123456.789"]
for op, expr in [("add", "a + b"), ("sub", "a - b"), ("mul", "a * b"), ("div", "a / b")]:
    for _ in range(4):
        a, b = rng.choice(FLOATS), rng.choice(FLOATS)
        lines.append(f'  IO.println (let a : Float := {a}; let b : Float := {b}; '
                     f's!"ff-f float-{op} {{a.toBits.toNat}} {{b.toBits.toNat}} {{({expr}).toBits.toNat}}")')
for target in ["uint8", "uint64", "int8", "int32"]:
    for a in ["-3.7", "300.5", "1e300", "-1e300", "127.9"]:
        lean_t = {"uint8": "UInt8", "uint64": "UInt64", "int8": "Int8", "int32": "Int32"}[target]
        lines.append(f'  IO.println (let a : Float := {a}; '
                     f's!"f-w float-to-{target} {{a.toBits.toNat}} {{(a.to{lean_t}).toBitVec.toNat}}")')

# Strings (src/rt/string.fs): arguments and results as the hex of their UTF-8 bytes ("-"
# for ""), made in Lean from code points; positions in bytes, inside characters and past
# the end too; hashes of 200 strings and 200 names.
POINTS = [0x61, 0x62, 0x7a, 0x41, 0x20, 0x30, 0xe9, 0x3b1, 0x3b2, 0x2200, 0x4e2d, 0x1d538,
          0x1f600, 0x301, 0x7f, 0x80, 0x7ff, 0x800, 0xffff, 0x10000, 0x10ffff, 0xfffd]


def text():
    return "".join(chr(rng.choice(POINTS)) for _ in range(rng.choice([0, 1, 2, 3, 5, 8, 13, 40])))


def hx(s):
    return s.encode("utf-8").hex() or "-"


def lstr(s):
    return "(mk [" + ",".join(str(ord(c)) for c in s) + "])"


def spos(s):
    return rng.randrange(len(s.encode("utf-8")) + 3)


def semit(kind, word, shown, result):
    lines.append(f'  IO.println s!"{kind} {word} {shown} {{{result}}}"')


for _ in range(30):
    s = text()
    semit("s-n", "string-length", hx(s), f"{lstr(s)}.length")
    semit("s-n", "string-utf8-byte-size", hx(s), f"{lstr(s)}.utf8ByteSize")
for _ in range(200):
    s = text()
    semit("s-w", "string-hash", hx(s), f"{lstr(s)}.hash")
for _ in range(20):
    s, t, c = text(), text(), rng.choice(POINTS)
    semit("ss-s", "string-append", f"{hx(s)} {hx(t)}", f"hx ({lstr(s)} ++ {lstr(t)})")
    semit("sw-s", "string-push", f"{hx(s)} {c}", f"hx ({lstr(s)}.push (Char.ofNat {c}))")
    i, c = spos(s), rng.choice(POINTS)
    semit("snw-s", "string-utf8-set", f"{hx(s)} {i} {c}",
          f"hx (String.Pos.Raw.set {lstr(s)} ⟨{i}⟩ (Char.ofNat {c}))")
for _ in range(30):
    s = text()
    i = spos(s)
    semit("sn-w", "string-utf8-get", f"{hx(s)} {i}", f"(String.Pos.Raw.get {lstr(s)} ⟨{i}⟩).toNat")
    semit("sn-n", "string-utf8-next", f"{hx(s)} {i}", f"(String.Pos.Raw.next {lstr(s)} ⟨{i}⟩).byteIdx")
    semit("sn-n", "string-utf8-prev", f"{hx(s)} {i}", f"(String.Pos.Raw.prev {lstr(s)} ⟨{i}⟩).byteIdx")
    semit("sn-w", "string-utf8-at-end", f"{hx(s)} {i}",
          f"(if String.Pos.Raw.atEnd {lstr(s)} ⟨{i}⟩ then 1 else 0)")
    b, e = spos(s), spos(s)
    semit("snn-s", "string-utf8-extract", f"{hx(s)} {b} {e}",
          f"hx (String.Pos.Raw.extract {lstr(s)} ⟨{b}⟩ ⟨{e}⟩)")
for _ in range(15):
    s = text()
    t = s if rng.random() < 0.3 else (s[:-1] if s and rng.random() < 0.3 else text())
    for word, op in [("string-dec-eq", "decide (a = b)"), ("string-dec-lt", "decide (a < b)")]:
        semit("ss-w", word, f"{hx(s)} {hx(t)}", f"let a := {lstr(s)}; let b := {lstr(t)}; {bool_(op)}")
    semit("ss-w", "string-compare", f"{hx(s)} {hx(t)}",
          f"match compare {lstr(s)} {lstr(t)} with | .lt => 0 | .eq => 1 | .gt => 2")
for a in nats(10):
    semit("n-s", "nat-repr", str(a), f"hx (toString {nat(a)})")
NUMS = [0, 1, 5, 17, 2**32, 2**63 - 1, 2**63, 2**64 - 1, 2**64, 2**70 + 3]
for _ in range(200):
    parts = [("s", text()) if rng.random() < 0.7 else ("n", rng.choice(NUMS))
             for _ in range(rng.choice([1, 1, 2, 3, 4]))]
    shown = " ".join(f"s {hx(v)}" if k == "s" else f"n {v}" for k, v in parts)
    expr = "Lean.Name.anonymous"
    for k, v in parts:
        expr = f"(Lean.Name.mkStr {expr} {lstr(v)})" if k == "s" else f"(Lean.Name.mkNum {expr} {v})"
    semit("nm-w", "name-hash", f"{len(parts)} {shown}", f"{expr}.hash")

# Arrays (src/rt/array.fs): an Array Nat as its size and elements in decimal; a ByteArray
# as the hex of its bytes ("-" for none).


def arr():
    return [rng.randrange(20) for _ in range(rng.choice([0, 1, 2, 3, 5, 8]))]


def sa(a):
    return str(len(a)) + "".join(f" {x}" for x in a)


def la(a):
    return "(#[" + ",".join(map(str, a)) + "] : Array Nat)"


def bts():
    return bytes(rng.randrange(256) for _ in range(rng.choice([0, 1, 2, 3, 7, 8, 9, 12, 16, 17])))


def lba(b):
    return "(ByteArray.mk #[" + ",".join(map(str, b)) + "])"


for _ in range(20):
    a, v, i, j = arr(), rng.randrange(20), rng.randrange(10), rng.randrange(10)
    semit("av-a", "array-push", f"{sa(a)} {v}", f"ha ({la(a)}.push {v})")
    semit("anv-a", "array-set", f"{sa(a)} {i} {v}", f"ha ({la(a)}.set! {i} {v})")
    semit("ann-a", "array-swap", f"{sa(a)} {i} {j}", f"ha ({la(a)}.swapIfInBounds {i} {j})")
    semit("an-n", "array-get", f"{sa(a)} {i}", f"{la(a)}[{i}]!")
for _ in range(8):
    a, n, v = arr(), rng.randrange(6), rng.randrange(20)
    semit("a-a", "array-pop", sa(a), f"ha {la(a)}.pop")
    semit("nv-a", "mk-array", f"{n} {v}", f"ha (Array.replicate {n} {v})")
for _ in range(40):
    b = bts()
    semit("b-w", "byte-array-hash", b.hex() or "-", f"{lba(b)}.hash")
for _ in range(40):
    s, d, exact = bts(), bts(), rng.randrange(2)
    so, do, n = rng.randrange(len(s) + 3), rng.randrange(len(d) + 3), rng.randrange(20)
    semit("bnbnnw-b", "byte-array-copy-slice", f"{s.hex() or '-'} {so} {d.hex() or '-'} {do} {n} {exact}",
          f"hba ({lba(s)}.copySlice {so} {lba(d)} {do} {n} {'true' if exact else 'false'})")

# Number gaps (src/rt/math.fs): Nat.powMod; Floats as bit patterns, results through
# Float.toBits (NaN canonical); Float.toString as the hex of its text. cbrt (made of pow and
# a Newton step) and the Float32 functions (computed in binary64, rounded once) are checked
# to within one unit in the last place (fm1-f, fm32-f), and their exact matches counted.


def f64(x):
    return struct.unpack("<Q", struct.pack("<d", x))[0]


def f32(x):
    return struct.unpack("<I", struct.pack("<f", x))[0]


FSPECIAL = [0, 2**63, 0x7ff0000000000000, 0xfff0000000000000, 0x7ff8000000000000, 1,
            0x000fffffffffffff, 0x7fefffffffffffff] + [f64(x) for x in [
            1.0, 0.1, 2.5, -2.5, 1 / 128, 3 / 128, -5 / 128, 1e-7, 5e-7, 4.9999995e-7, 1e22, 2.0**60,
            123456.789, 0.0000015, 999999.9999995, -0.0000004]]


def fpick():
    r = rng.random()
    if r < 0.15:
        return rng.choice(FSPECIAL)
    if r < 0.25:
        return rng.getrandbits(64)
    return f64(rng.choice([-1, 1]) * rng.uniform(1, 2) * 2.0**rng.randrange(-40, 80))


for _ in range(200):
    u = fpick()
    semit("f-s", "float-to-string", str(u), f"hx (Float.ofBits {u}).toString")
for _ in range(15):
    u = f32(rng.choice([-1, 1]) * rng.uniform(1, 2) * 2.0**rng.randrange(-20, 40))
    semit("f-s", "float32-to-string", str(u), f"hx (Float32.ofBits {u}).toString")
for _ in range(30):
    b, e, m = rng.choice(nats(1) + [2, 3, 10]), rng.choice([0, 1, 5, 64, 200, 2**70 + 1]), \
        rng.choice([0, 1, 7, 1000, 10**9 + 7, 2**64 + 13, 3**50])
    e = 5 if m == 0 and e > 200 else e   # b ^ 2^70 is Lean's internal panic
    semit("nnn-n", "nat-powmod", f"{b} {e} {m}", f"Nat.powMod {b} {e} {m}")
for _ in range(25):
    u = fpick()
    semit("f-fi", "float-frexp", str(u),
          f"(Float.frExp (Float.ofBits {u})).1.toBits}} {{(Float.frExp (Float.ofBits {u})).2")
for _ in range(30):
    u, i = fpick(), rng.choice([0, 1, -1, 5, -60, 1000, -1074, -1100, 2000, 2**40, -2**40])
    semit("fi-f", "float-scaleb", f"{u} {i}", f"(Float.scaleB (Float.ofBits {u}) ({i} : Int)).toBits")
MATH1 = [("sin", 10), ("cos", 10), ("tan", 3), ("asin", 1.5), ("acos", 1.5), ("atan", 50),
         ("sinh", 20), ("cosh", 20), ("tanh", 5), ("asinh", 100), ("acosh", 100), ("atanh", 1.2),
         ("exp", 30), ("exp2", 40), ("log", 1000), ("log2", 1e6), ("log10", 1e6), ("sqrt", 1e6),
         ("cbrt", 1e6), ("ceil", 1e3), ("floor", 1e3), ("round", 1e3), ("abs", 1e3)]
for name, span in MATH1:
    word = "fabs" if name == "abs" else name
    vals = [rng.uniform(-span, span) for _ in range(6)] + [rng.choice([0.5, -0.5, 2.5, 8.0, 27.0, -0.0, 1.0])]
    for x in vals:
        u = f64(x)
        semit("fm1-f" if name == "cbrt" else "fm-f", word, str(u), f"(Float.{name} (Float.ofBits {u})).toBits")
    u = f32(vals[0])
    semit("fm32-f", word + "f", str(u), f"(Float32.{name} (Float32.ofBits {u})).toBits")
for name in ["atan2", "pow"]:
    for _ in range(6):
        u, v = f64(rng.uniform(-5, 5)), f64(rng.choice([rng.uniform(-5, 5), 2.0, 0.5, 3.0]))
        semit("ffm-f", name, f"{u} {v}", f"(Float.{name} (Float.ofBits {u}) (Float.ofBits {v})).toBits")

# Conversions at their edges (review M4; no random choice, so the rows above stay as they
# were): Int and Nat, Nat and Int to each fixed width, each width to Nat or Int, across
# widths, and the signed and unsigned operations at their edges.
INT_EDGES = [0, 1, -1, 2**31 - 1, 2**31, -2**31, -2**31 - 1, 2**63 - 1, -2**63, 2**63, -2**63 - 1,
             2**64, -(2**64) - 3]
for a in INT_EDGES:
    emit("i-i", "int-neg", [a], None, f"- {int_(a)}")
    emit("i-n", "nat-abs", [a], None, f"Int.natAbs {int_(a)}")
    emit("i-n", "int-to-nat", [a], None, f"Int.toNat {int_(a)}")
for a in [0, 1, 2**31 - 1, 2**31, 2**32, 2**63 - 1, 2**63, 2**64]:
    emit("n-i", "nat-to-int", [a], None, f"Int.ofNat {nat(a)}")
for a in [0, 1, 2**31 - 1, 2**31, 2**63 - 1, 2**63]:
    emit("n-i", "int-neg-succ-of-nat", [a], None, f"Int.negSucc {nat(a)}")
UNSIGNED = [f for f in FAMILIES if not f[3]]
SIGNED = [f for f in FAMILIES if f[3]] + [("isize", "ISize", 64, True)]
NAT_EDGES = [0, 255, 256, 65535, 65536, 2**32 - 1, 2**32, 2**63, 2**64 - 1, 2**64, 2**64 + 5,
             2**100 + 7]
SIGNED_INTS = [-1, -128, -129, 127, 128, -32768, -32769, 2**31, -2**31 - 1, -2**63, -2**63 - 1,
               2**63, 2**64 - 1, -(2**64) - 1, 2**100 + 3, -(2**100) - 3]
for name, lean_type, bits, _ in UNSIGNED:
    for v in NAT_EDGES:
        emit("n-w", f"{name}-of-nat", [v], None, f"({lean_type}.ofNat {nat(v)}).toNat")
    for v in [0, 1, 2**(bits - 1), 2**bits - 1]:
        emit("w-n", f"{name}-to-nat", [v], None, f"(({v} : {lean_type})).toNat")
for name, lean_type, bits, _ in SIGNED:
    for v in NAT_EDGES:
        emit("n-w", f"{name}-of-nat", [v], None, f"({lean_type}.ofNat {nat(v)}).toBitVec.toNat")
    for v in SIGNED_INTS:
        emit("i-w", f"{name}-of-int", [v], None, f"({lean_type}.ofInt {int_(v)}).toBitVec.toNat")
    for v in [0, 2**bits - 1, 2**(bits - 1), 2**(bits - 1) - 1]:
        emit("w-i", f"{name}-to-int", [v], None, f"({fixed(lean_type, bits, True, v)}).toInt")
FAMILY = {f[0]: f for f in FAMILIES + [("isize", "ISize", 64, True)]}
for src, dst in [("uint64", "uint8"), ("uint8", "uint64"), ("uint32", "uint16"), ("uint16", "uint32"),
                 ("int8", "int64"), ("int64", "int8"), ("int16", "int32"), ("int32", "int16"),
                 ("int64", "isize")]:
    _, lean_type, bits, signed = FAMILY[src]
    to_type = FAMILY[dst][1]
    for v in [0, 2**bits - 1, 2**(bits - 1), 2**(bits - 1) - 1, 0x17F & (2**bits - 1)]:
        emit("w-w", f"{src}-to-{dst}", [v], None,
             f"({fixed(lean_type, bits, signed, v)}.to{to_type}).toBitVec.toNat")
EDGE_OPS = [("div", "a / b"), ("mod", "a % b"), ("shift-right", "a >>> b"), ("shift-left", "a <<< b"),
            ("mul", "a * b")]
for name, lean_type, bits, signed in FAMILIES:
    top = 2**(bits - 1)
    pairs = ([(top, 2**bits - 1), (2**bits - 7, 2), (7, 2**bits - 2), (top, bits - 1), (top, bits),
              (1, bits + 1), (1, 2**bits - 1), (top - 1, 2**bits - 1)] if signed else
             [(1, bits + 1), (2**bits - 1, 2 * bits - 1), (2**bits - 1, 0), (top, bits - 1)])
    for op, expr in EDGE_OPS + ([("dec-lt", "decide (a < b)")] if signed else []):
        for a, b in pairs:
            args = f"let a := {fixed(lean_type, bits, signed, a)}; let b := {fixed(lean_type, bits, signed, b)};"
            if op == "dec-lt":
                emit("ww-b", f"{name}-{op}", [a, b], None, f"{args} {bool_(expr)}")
            else:
                emit("ww-w", f"{name}-{op}", [a, b], None, f"{args} ({expr}).toBitVec.toNat")

PRELUDE = ("def mk (cs : List Nat) : String := String.ofList (cs.map Char.ofNat)\n"
           "def hb (b : UInt8) : String :=\n"
           "  let d := Nat.toDigits 16 b.toNat\n"
           "  String.ofList (if d.length == 1 then '0' :: d else d)\n"
           "def hx (s : String) : String :=\n"
           "  if s.isEmpty then \"-\" else s.toUTF8.toList.foldl (fun acc b => acc ++ hb b) \"\"\n"
           "def hba (b : ByteArray) : String :=\n"
           "  if b.size == 0 then \"-\" else b.toList.foldl (fun acc x => acc ++ hb x) \"\"\n"
           "def ha (a : Array Nat) : String := a.foldl (fun s x => s ++ \" \" ++ toString x) (toString a.size)\n\n")

# Int arguments are shown with their sign, fixed-width ones as unsigned patterns.
# In parts of 40 lines: one long do block exceeds Lean's recursion depth.
PARTS = [lines[i:i + 40] for i in range(0, len(lines), 40)]
program = PRELUDE + "".join(f"def part{k} : IO Unit := do\n" + "\n".join(part) + "\n\n"
                            for k, part in enumerate(PARTS))
program += "def main : IO Unit := do\n" + "\n".join(f"  part{k}" for k in range(len(PARTS))) + "\n"


def main():
    args = sys.argv[1:]
    check = args[:1] == ["--check"]
    args = args[1:] if check else args
    if not args:
        sys.exit("usage: lean_values.py [--check] LEAN")
    lean = args[0]
    out = ROOT / "lean-values.txt"
    with tempfile.TemporaryDirectory() as tmp:
        src = pathlib.Path(tmp) / "RtValues.lean"
        src.write_text(program)
        run = subprocess.run([lean, "-DwarningAsError=true", "--run", str(src)], capture_output=True,
                             text=True)
        if run.returncode != 0:
            sys.exit(f"lean failed:\n{run.stderr}{run.stdout}")
    header = ("\\ Pinned Lean 4.35.0's values of the runtime's words, written by tests/rt/lean_values.py\n"
              "\\ (make reference-rt); replayed by tests/rt/lean-values.fs. Do not edit by hand.\n")
    count = len(run.stdout.splitlines())
    if check:
        if out.read_text() != header + run.stdout:
            sys.exit(f"{out}: differs from pinned Lean's values made again ({count})")
        print(f"{out}: the same as pinned Lean's {count} values made again")
        return
    out.write_text(header + run.stdout)
    print(f"{out}: {count} values")


if __name__ == "__main__":
    main()
