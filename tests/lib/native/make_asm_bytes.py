#!/usr/bin/env python3
"""Make tests/lib/native/asm-bytes.txt: what src/lib/native/asm.fs lays down for each form of
instruction, over registers, offsets and numbers, read back by GNU objdump.

Usage (from the repository root; needs binutils, which no test and no user needs):
  GFORTH=.../gforth-fast python3 tests/lib/native/make_asm_bytes.py [--write]

Each line below is a piece of Forth and the instructions it must be, as objdump prints them.
The assembler writes all of them into its region; objdump reads the bytes. Any difference is
printed and nothing is written (exit 1). With --write and no difference the file gets a line
for each piece, its bytes and its Forth text, and asm.fs's test compares with it.
"""
import os
import re
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(HERE)))
R = "rax rcx rdx rbx rsp rbp rsi rdi r8 r9 r10 r11 r13 r14 r15".split()
LOW = {"rax": "al", "rcx": "cl", "rdx": "dl", "rbx": "bl", "rsp": "spl", "rbp": "bpl",
       "rsi": "sil", "rdi": "dil"}


def low(r):
    return LOW.get(r, r + "b")


def word(r):
    return r[1:] if r in LOW else r + "w"


def long(r):
    return "e" + r[1:] if r in LOW else r + "d"


PAIRS = [(R[i], R[(i + k) % 15]) for k in (1, 7) for i in range(15)]
CC = {"cc-u<": "b", "cc-u>=": "ae", "cc-=": "e", "cc-<>": "ne", "cc-u<=": "be", "cc-u>": "a",
      "cc-0<": "s", "cc-0>=": "ns", "cc-<": "l", "cc->=": "ge", "cc-<=": "le", "cc->": "g"}
NUMBERS = (1, -1, 127, 128, -129, 2147483647, -2147483648)
OFFSETS = (0, 8, -8, 127, 128, -128, -129, 2147483647)


def x(n):
    """A number as objdump prints an immediate one, of 64 bits."""
    return "$" + hex(n & 0xffffffffffffffff)


def x32(n):
    """The same of 32 bits."""
    return "$" + hex(n & 0xffffffff)


def m(disp, base, index=None):
    d = "" if disp == 0 else ("-" if disp < 0 else "") + hex(abs(disp))
    return f"{d}(%{base}{',%' + index + ',1' if index else ''})"


def pieces():
    for name in "mov add sub and or xor cmp test".split():
        for s, d in PAIRS:
            yield f"{s} {d} {name},", [f"{name} %{s},%{d}"]
    for s, d in PAIRS:
        yield f"{s} {d} xchg,", [f"xchg %{s},%{d}"]
        yield f"{s} {d} imul,", [f"imul %{s},%{d}"]
        yield f"{s} -5 {d} imul#,", [f"imul {x(-5)},%{s},%{d}"]
        yield f"{s} 100000 {d} imul#,", [f"imul {x(100000)},%{s},%{d}"]
        if d != "rsp":
            yield f"{s} {d} rdx lea+,", [f"lea {m(0, s, d)},%rdx"]
            yield f"{s} {d} r9 lea+,", [f"lea {m(0, s, d)},%r9"]
    for i, (cc, name) in enumerate(CC.items()):
        s, d = PAIRS[i]
        yield f"{cc} {R[i]} bool,", [f"set{name} %{low(R[i])}", f"movzbq %{low(R[i])},%{R[i]}"]
        yield f"{s} {d} {cc} cmov,", [f"cmov{name} %{s},%{d}"]
        yield (f"{cc} {R[i]} flag,", [f"set{name} %{low(R[i])}", f"movzbq %{low(R[i])},%{R[i]}",
                                      f"neg %{R[i]}"])
        yield f"code-base 5 + {cc} jump-if,", [f"j{name} 5"]
        yield f"{cc} jump-if-later, code-base 9 + swap lands-at", [f"j{name} 9"]
    for i, r in enumerate(R):
        for name in "add sub and or xor cmp test".split():
            for n in NUMBERS:
                yield f"{n} {r} {name}#,", [f"{name} {x(n)},%{r}"]
        for name in "shl shr sar".split():
            for n in (1, 5, 63):
                yield f"{n} {r} {name}#,", [f"{name} {x(n)},%{r}"]
            yield f"{r} {name}-cl,", [f"{name} %cl,%{r}"]
        for name in "not neg push".split():
            yield f"{r} {name},", [f"{name} %{r}"]
        yield f"0 {r} lit,", [f"xor %{long(r)},%{long(r)}"]
        yield f"0 {r} keep-lit,", [f"mov {x(0)},%{long(r)}"]
        for n in (1, 2147483648, 4294967295):
            yield f"{n} {r} lit,", [f"mov {x(n)},%{long(r)}"]
        for n in (-1, -2147483648):
            yield f"{n} {r} lit,", [f"mov {x(n)},%{r}"]
        for n in (4294967296, -2147483649, 81985529216486895):
            yield f"{n} {r} lit,", [f"movabs {x(n)},%{r}"]
        yield f"{r} pop,", [f"pop %{r}"]
        yield f"{r} bit0-tested,", [f"test $0x1,%{low(r)}"]
        yield f"code-base 24 + {r} ld-abs,", [f"mov 24,%{r}"]
        yield f"{r} {R[(i + 3) % 15]} low32,", [f"mov %{long(r)},%{long(R[(i + 3) % 15])}"]
        yield f"{r} {R[(i + 3) % 15]} low8,", [f"movzbq %{low(r)},%{R[(i + 3) % 15]}"]
        for n in (1, 127, 128, -1):
            yield f"{n} {r} sub32#,", [f"sub {x32(n)},%{long(r)}"]
        yield f"{r} jump-reg,", [f"jmp *%{r}"]
        yield f"code-base 16 + {r} lea-abs,", [f"lea 16,%{r}"]
        yield f"{r} lea-later, code-base 24 + swap lands-at", [f"lea 24,%{r}"]
        d = R[(i + 4) % 15]
        for n in OFFSETS:
            yield f"{n} {r} {d} ld,", [f"mov {m(n, r)},%{d}"]
            yield f"{n} {r} {d} ld32,", [f"mov {m(n, r)},%{long(d)}"]
            yield f"{n} {r} {d} ld16,", [f"movzwl {m(n, r)},%{long(d)}"]
            yield f"{n} {r} {d} ld8,", [f"movzbl {m(n, r)},%{long(d)}"]
            yield f"{d} {n} {r} st,", [f"mov %{d},{m(n, r)}"]
            yield f"{d} {n} {r} st32,", [f"mov %{long(d)},{m(n, r)}"]
            yield f"{d} {n} {r} st16,", [f"mov %{word(d)},{m(n, r)}"]
            yield f"{d} {n} {r} st8,", [f"mov %{low(d)},{m(n, r)}"]
            yield f"{n} {r} {d} lea,", [f"lea {m(n, r)},%{d}"]
            yield f"{d} {n} {r} add-to,", [f"add %{d},{m(n, r)}"]
            yield f"{n} {r} {d} cmp-with,", [f"cmp {m(n, r)},%{d}"]
            yield f"-7 {n} {r} st#,", [f"movq {x(-7)},{m(n, r)}"]
            yield f"{n} {r} jump-by,", [f"jmp *{m(n, r)}"]
            yield f"{n} {r} call-by,", [f"call *{m(n, r)}"]
            for k in (1, -1, 128, 100000):
                yield f"{k} {n} {r} add#-to,", [f"addq {x(k)},{m(n, r)}"]
                yield f"{k} {n} {r} add#-to32,", [f"addl {x32(k)},{m(n, r)}"]
                yield f"{k} {n} {r} cmp#-with32,", [f"cmpl {x32(k)},{m(n, r)}"]
    yield "ret,", ["ret"]
    yield "code-base 40 + call-abs,", ["call *40"]
    yield "code-base call,", ["call 0"]
    yield "code-base 3 + jump,", ["jmp 3"]
    yield "call-later, code-base 77 + swap lands-at", ["call 77"]
    yield "jump-later, code-base 78 + swap lands-at", ["jmp 78"]


def to_each(first, forth, instruction):
    """A line for the register `first`: the Forth text with each register after it on the stack."""
    listed = [instruction(first, r) for r in R]
    return f'{first} s" {forth}" to-each', [text for text in listed if text]


def all_pairs():
    """Every form of two registers, over all pairs of them."""
    for a in R:
        yield to_each(a, "mov,", lambda s, d: s != d and f"mov %{s},%{d}")
        for name in "add sub and or xor cmp test xchg imul".split():
            yield to_each(a, f"{name},", lambda s, d: f"{name} %{s},%{d}")
        yield to_each(a, "low32,", lambda s, d: f"mov %{long(s)},%{long(d)}")
        yield to_each(a, "low8,", lambda s, d: f"movzbq %{low(s)},%{d}")
        yield to_each(a, "7 swap imul#,", lambda s, d: f"imul {x(7)},%{s},%{d}")
        for cc, name in CC.items():
            yield to_each(a, f"{cc} cmov,", lambda s, d: f"cmov{name} %{s},%{d}")
        if a != "rsp":
            yield to_each(a, "swap rax lea+,", lambda i, b: f"lea {m(0, b, i)},%rax")
            yield to_each(a, "over swap lea+,", lambda s, d: f"lea {m(0, s, s)},%{d}")
        for n in (0, 8, 128):
            for name, text, operand in (("ld", "mov", str), ("ld32", "mov", long), ("lea", "lea", str),
                                        ("ld16", "movzwl", long), ("ld8", "movzbl", long),
                                        ("cmp-with", "cmp", str)):
                yield to_each(a, f"{n} -rot {name},", lambda b, d: f"{text} {m(n, b)},%{operand(d)}")
            for name, text, operand in (("st", "mov", str), ("st32", "mov", long), ("st16", "mov", word),
                                        ("st8", "mov", low), ("add-to", "add", str)):
                yield to_each(a, f"{n} rot {name},", lambda b, s: f"{text} %{operand(s)},{m(n, b)}")


def assembled(texts):
    """The bytes of each piece, as hex, all in one region from its beginning."""
    forth = [f"require {ROOT}/src/lib/native/asm.fs", f"include {HERE}/to-each.fs", "lf-native order+", "variable from",
             ": .new ( -- ) base @ hex code-here from @ ?do i c@ 0 <# # # #> type loop base ! cr ;",
             ": all ( -- )", *(f"  code-here from ! {t} .new" for t in texts), ";",
             "' all with-codes bye"]
    with tempfile.TemporaryDirectory() as folder:
        path = os.path.join(folder, "all.fs")
        with open(path, "w", encoding="ascii") as out:
            out.write("\n".join(forth) + "\n")
        run = subprocess.run([os.environ.get("GFORTH", "gforth-fast"), "-m", "64M", path],
                             stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=60)
    lines = run.stdout.splitlines()
    if run.returncode or len(lines) != len(texts):
        sys.exit(f"Gforth: {run.stderr[-600:]} ({len(lines)} of {len(texts)} pieces)")
    return lines


def read_back(code):
    """objdump's text of each instruction, by its place."""
    with tempfile.NamedTemporaryFile(suffix=".bin") as raw:
        raw.write(code)
        raw.flush()
        text = subprocess.run(["objdump", "-D", "-z", "-b", "binary", "-m", "i386:x86-64", raw.name],
                              capture_output=True, text=True, check=True).stdout
    found = {}
    for line in text.splitlines():
        parts = line.split("\t")
        if len(parts) == 3:
            found[int(parts[0].strip(" :"), 16)] = plain(parts[2])
    return found


def plain(text):
    """One spelling: no zero offset, targets as plain numbers, shifts by one with their number."""
    text = re.sub(r"\s+", " ", text.strip()).replace("0x0(", "(")
    text = re.sub(r"^(rex(\.[WRXB]+)?|ds) ", "", text)
    target = re.match(r"(\w+) (\*?)-?(?:0x[0-9a-f]+)?\(%rip\)((?:,%\w+)?) # (0x[0-9a-f]+)", text)
    if target:
        return f"{target[1]} {target[2]}{int(target[4], 16)}{target[3]}"
    text = re.sub(r"^((?:j\w+|call)) (0x[0-9a-f]+)$", lambda t: f"{t[1]} {int(t[2], 16)}", text)
    text = re.sub(r"^(shl|shr|sar) (?:\$1,)?(%\w+)$", r"\1 $0x1,\2", text)
    return re.sub(r"^movl? ", "mov ", text)


def same(got, want):
    if got == want or (got, want) == ("nop", "xchg %rax,%rax"):   # one and the same encoding
        return True
    swapped = re.fullmatch(r"(xchg|test) (%\w+),(%\w+)", want)   # either order is the same instruction
    return bool(swapped) and got == f"{swapped[1]} {swapped[3]},{swapped[2]}"


def main():
    listed = [*pieces(), *all_pairs()]
    lines = assembled([text for text, _ in listed])
    found, at, wrong = read_back(bytes.fromhex("".join(lines))), 0, 0
    for (text, wanted), line in zip(listed, lines):
        end, got, place = at + len(line) // 2, [], at
        while place < end:
            got.append(found.get(place, "(nothing begins here)"))
            place = min((p for p in found if p > place), default=end) if place in found else end
        if place != end or len(got) != len(wanted) or not all(map(same, got, wanted)):
            wrong += 1
            if wrong < 40:
                print(f"{text}: {line}: {got}, not {wanted}")
        at = end
    print(f"{len(listed)} pieces, {wrong} wrong")
    if wrong:
        return 1
    if "--write" in sys.argv[1:]:
        with open(os.path.join(HERE, "asm-bytes.txt"), "w", encoding="ascii") as out:
            out.writelines(f"{line} {text}\n" for (text, _), line in zip(listed, lines))
    return 0


if __name__ == "__main__":
    sys.exit(main())
