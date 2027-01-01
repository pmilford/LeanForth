#!/usr/bin/env python3
"""Random Forth words run as Forth and as the machine code that src/lib/native makes of them
(both-ways.fs compares), and what the comparison itself must notice.

Usage (from the repository root): GFORTH=.../gforth-fast python3 tests/lib/native/test_native.py
  [--seed N] [--words N]      one program of its own instead of the fixed tests

The fixed seeds together reach every primitive of the table in src/lib/native/prims.fs but those
in NOT_REACHED, each with its reason. A program is a few hundred words that call each other, of
stack, arithmetic, memory and return-stack words, locals, branches and loops, all balanced by the
script. On a Gforth without this machine code the words stay Forth and only that is checked.
"""
import argparse
import os
import random
import re
import subprocess
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
GFORTH = os.environ.get("GFORTH", "gforth-fast")
SEEDS = (4, 5, 6)
WORDS = 300

# What each piece takes and gives: items of the data stack.
PIECES = {
    "dup": (1, 2), "drop": (1, 0), "swap": (2, 2), "over": (2, 3), "nip": (2, 1), "tuck": (2, 3),
    "rot": (3, 3), "-rot": (3, 3), "2dup": (2, 4), "2drop": (2, 0), "2swap": (4, 4), "2over": (4, 6),
    "2nip": (4, 2), "2rot": (6, 6),
    "third": (3, 4), "fourth": (4, 5), "noop": (0, 0),
    "+": (2, 1), "-": (2, 1), "*": (2, 1), "and": (2, 1), "or": (2, 1), "xor": (2, 1), "invert": (1, 1),
    "negate": (1, 1), "1+": (1, 1), "1-": (1, 1), "char+": (1, 1), "2*": (1, 1), "2/": (1, 1),
    "cells": (1, 1), "sfloats": (1, 1), "cell+": (1, 1), "aligned": (1, 1), "min": (2, 1), "max": (2, 1),
    "umin": (2, 1), "umax": (2, 1), "7 +": (1, 1), "/string": (3, 2), "bounds": (2, 2),
    "0..63 lshift": (2, 1), "0..63 rshift": (2, 1), "0..63 arshift": (2, 1), "3 lshift": (1, 1),
    "5 rshift": (1, 1), "2 arshift": (1, 1),
    "=": (2, 1), "<>": (2, 1), "<": (2, 1), ">": (2, 1), "<=": (2, 1), ">=": (2, 1), "u<": (2, 1),
    "u>": (2, 1), "u<=": (2, 1), "u>=": (2, 1), "0=": (1, 1), "0<>": (1, 1), "0<": (1, 1), "0>": (1, 1),
    "0<=": (1, 1), "0>=": (1, 1), "within": (3, 1),
    "mbuf @": (1, 1), "mbuf !": (2, 0), "mbuf c@": (1, 1), "mbuf c!": (2, 0), "mbuf l@": (1, 1),
    "mbuf l!": (2, 0), "mbuf w@": (1, 1), "mbuf w!": (2, 0), "mbuf +!": (2, 0), "mbuf 2@": (1, 2),
    "mbuf 2!": (3, 0), "mbuf count": (1, 2), "19 buf !": (0, 0),
    "um*": (2, 2), "m*": (2, 2), "divisor /f": (2, 1), "divisor modf": (2, 1), "divisor /modf": (2, 2),
    "7 /": (1, 1), "10 mod": (1, 1), "divisor 0 swap um/mod": (2, 2), "divisor >r s>d r> sm/rem": (2, 2),
    "m+": (3, 2), "d+": (4, 2), "d-": (4, 2), "d=": (4, 1), "d0=": (2, 1), "d<": (4, 1), "du<": (4, 1), "abs": (1, 1),
    "d2/": (2, 2), "small-item pick": (3, 3), "byte toupper": (1, 1),
    "mbuf rot mbuf rot byte move": (3, 0), "mbuf 9 rot byte fill": (2, 0),
    "mbuf 9 rot mbuf 9 compare": (2, 1), "mbuf 40 rot byte scan nip": (2, 1),
    "base @": (0, 1), "up@ xor up@ xor": (1, 1), "token perform": (1, 1), "indirect": (1, 1),
    "['] 1- execute": (1, 1), "chosen": (1, 1), "name-kept count drop c@": (0, 1),
    ">in @ xor >in @ xor": (1, 1), "mbuf 0 type": (1, 0),
}
NUMBERS = ("0 1 -1 2 3 7 8 255 -128 127 128 2147483647 -2147483648 2147483648 4294967295 min-n max-n "
           "1234567890123").split()
NOT_REACHED = {
    "pagesize getenv strerror stdout stderr utime ntime cputime": "their results change from run to run",
    "open-file close-file create-file read-file write-file flush-file file-size file-status "
    "file-position reposition-file resize-file delete-file rename-file open-dir close-dir =mkdir "
    "get-dir open-pipe close-pipe": "the system's; run by the engine as all in that list",
    "(bye)": "ends the process",
    "lp@ lp-": "no local compiles them here; rules.fs has a word with both",
    "/modf-stage2m": "compiled for few constant divisors only; run by the engine",
}


class Program:
    """Words of random pieces; the depth of the data stack is known at every place."""

    def __init__(self, seed):
        self.random, self.words = random.Random(seed), []

    def number(self, names):
        return self.random.choice(names if names and self.random.random() < .3 else NUMBERS)

    def level(self, code, depth, wanted):
        """The code with what brings its depth to the one wanted."""
        return code + ["drop"] * (depth - wanted) + ["dup"] * (wanted - depth)

    def branch(self, depth, nested, names, loop):
        test, depth = self.random.choice((["if"], ["0= if"], ["0< if"], ["dup 3 > if"])), depth
        after = depth if test[0].startswith("dup") else depth - 1
        yes, d1 = self.code(after, nested, names, loop)
        no, d2 = self.code(after, nested, names, loop) if self.random.random() < .6 else ([], after)
        end = min(d1, d2)
        no = self.level(no, d2, end)
        return test + self.level(yes, d1, end) + (["else"] + no if no else []) + ["then"], end

    def counted(self, depth, nested, names, _loop):
        body, end = self.code(depth, nested, names, True)
        body = self.level(body, end, depth)
        low, high = sorted((self.random.randint(-9, 9), self.random.randint(-9, 9)))
        begin, close = self.random.choice((
            (f"{high} {low} ?do", "loop"), (f"{high + 1} {low} do", "loop"),
            (f"{high} {low} ?do", "3 +loop"), (f"{low} {high} do", "-4 +loop"),
            (f"{high} {low} ?do", f"{self.random.randint(1, 5)} dup drop +loop"),
            (f"{high + 1} {low} do", "i 5 = if leave then loop")))
        return [begin] + body + [close], depth

    def kept(self, depth, nested, names, _loop):
        body, end = self.code(depth - 1, nested, names, False)
        return [">r"] + body + [self.random.choice(("r>", "r@ r> +", "r@ rdrop"))], end + 1

    def kept_pair(self, depth, nested, names, _loop):
        body, end = self.code(depth - 2, nested, names, False)
        return ["2>r"] + body + [self.random.choice(("2r>", "2r@ 2r> d+", "r@ 2r> rot +", "2r@ 2rdrop"))], end + 2

    def repeated(self, depth, nested, names, _loop):
        body, end = self.code(depth, nested, names, False)
        return ([f"{self.random.randint(0, 4)} >r begin r@ 0> while r> 1- >r"]
                + self.level(body, end, depth) + ["repeat rdrop"]), depth

    def given(self, depth, _nested, _names, _loop):
        return [self.random.choice(("?dup if 1+ else 5 then", "?dup 0= if 9 then"))], depth

    def nested_index(self, depth, _nested, _names, _loop):
        return ["3 0 do 2 0 do i j * xor loop loop"], depth

    def code(self, depth, nested, names, loop):
        """Random pieces from this depth: the code and the depth after it."""
        out, choose = [], self.random.random
        forms = (self.branch, self.branch, self.counted, self.kept, self.kept_pair, self.repeated,
                 self.given, self.nested_index)
        for _ in range(self.random.randint(1, 7 if nested else 24)):
            r = choose()
            if depth < 4 or r < .12:
                out.append(self.number(names))
                depth += 1
            elif depth > 14:
                out.append("2drop")
                depth -= 2
            elif names and r < .18:
                name = self.random.choice(names)
                out.append(f"to {name}" if name[0] == "v" and choose() < .6 else name)
                depth += -1 if out[-1].startswith("to") else 1
            elif loop and r < .22:
                out.append("i")
                depth += 1
            elif nested < 3 and r < .32:
                piece, depth = self.random.choice(forms)(depth, nested + 1, names, loop)
                out += piece
            elif self.words and r < .37:
                name, takes, gives = self.random.choice(self.words)
                if depth >= takes:
                    out.append(name)
                    depth += gives - takes
            else:
                name = self.random.choice([p for p, (takes, _) in PIECES.items() if takes <= depth])
                out.append(name)
                depth += PIECES[name][1] - PIECES[name][0]
        return out, depth

    def short_word(self):
        """One that is put in place of its calls: at most nine cells, half of them with an EXIT."""
        name = f"word-{len(self.words)}"
        body, gives = self.random.choice((
            ("0< if -1 exit then 1", 1), ("dup 3 > if 2* exit then", 1), ("1+ dup 7 and", 2),
            ("dup if 1- then", 1), (">r i 1+ r> xor", 1), ("?dup 0= if 5 then", 1), ("dup 0= if drop 9 exit then 2*", 1)))
        self.words.append((name, 1, gives))
        return f": {name} ( 1 -- {gives} ) {body} ; {gives - 1} random-word"

    def word(self):
        if self.random.random() < .2:
            return self.short_word()
        takes, names, head = self.random.randint(1, 4), [], ""
        name, buffer = f"word-{len(self.words)}", False
        if self.random.random() < .5:
            many = 9 if self.random.random() < .1 else self.random.randint(1, takes)
            shared = self.random.random() < .3   # some locals by address
            names = [("a" if shared and k % 2 else "v") + str(k) for k in range(many)]
            head = "2dup 2dup 2dup 2dup " if many == 9 and takes == 1 else ""
            head += "2dup 2dup 2dup 2dup " if many == 9 and takes > 1 else ""
            buffer = self.random.random() < .2
            head += "{: " + " ".join(("W^ " if n[0] == "a" else "") + n for n in names)
            head += " | b[ 16 ] :}" if buffer else " :}"
            if many == 9:   # each written once: a store of its own for each of the first eight
                head += " " + " ".join(f"{n} 1+ to {n}" for n in names if n[0] == "v")
            takes = max(takes, 2) if many == 9 else takes
        depth = (takes + 8 if len(names) == 9 else takes) - len(names)
        reads = [n if n[0] == "v" else self.random.choice((f"{n} @", f"{n} dup @ over 1 swap +! drop"))
                 for n in names] + (["7 b[ ! b[ @", "999 b[ 8 + w! b[ 9 + c@"] if names and buffer else [])
        body, gives = self.code(depth, 0, reads, False)
        self.words.append((name, takes, gives))
        return f": {name} ( {takes} -- {gives} ) {head} {' '.join(body)} ; {gives - takes} random-word"

    def text(self, words):
        return "\n".join(self.word() for _ in range(words)) + "\n"


def run(words, plant="", after=""):
    """Gforth's report on these words; plant is Forth run before they are translated."""
    with tempfile.TemporaryDirectory() as folder:
        path = os.path.join(folder, "words.fs")
        with open(path, "w", encoding="ascii") as out:
            out.write(f"include {HERE}/both-ways.fs\n{words}{plant} both-ways {after} bye\n")
        done = subprocess.run([GFORTH, "-m", "64M", path], stdin=subprocess.DEVNULL, capture_output=True,
                              text=True, timeout=20)
    if done.returncode or "Backtrace" in done.stderr:
        raise AssertionError(done.stdout[-500:] + done.stderr[-1500:])
    return done.stdout


def field(report, name):
    return int(re.search(rf"\b{name} (-?\d+)", report)[1])


def line_of(report, name):
    return re.search(rf"^{name} (.*)$", report, re.MULTILINE)[1].split()


class NativeTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.reports = [run(Program(seed).text(WORDS)) for seed in SEEDS]
        if "no assembler" in cls.reports[0]:
            raise unittest.SkipTest("no assembler on this Gforth")
        cls.used = field(cls.reports[0], "translated") > 0

    def test_same_results(self):
        for seed, report in zip(SEEDS, self.reports):
            with self.subTest(seed=seed):
                self.assertEqual(field(report, "different"), 0, report[-400:])

    def test_nearly_all_are_translated(self):
        for report in self.reports:
            self.assertEqual(field(report, "coded"), WORDS, report[-400:])

    def planted(self, forth):
        """The first program's report when this Forth has run before the words are translated."""
        if not self.used:
            self.skipTest("this Gforth is not the one that the machine code is made for")
        return run(Program(SEEDS[0]).text(WORDS), f"lf-native order+ {forth} previous")

    def test_wrong_code_is_noticed(self):
        """u<= as u>: no small word has it, so the comparison has to see it."""
        report = self.planted("' u> op-of op-run @ ' u<= op-of op-run !")
        self.assertGreater(field(report, "translated"), 0)
        self.assertGreater(field(report, "different"), 5)

    def test_small_words_stop_wrong_code(self):
        """xor as or: the small words that run both ways differ, so no word is changed, and that is the reason."""
        report = self.planted(":noname ['] or, ['] or#, both ; ' xor op-of op-run !")
        self.assertEqual([field(report, name) for name in ("translated", "coded", "different")],
                         [-4148, 0, 0])

    def test_small_words_have_code(self):
        """Without machine code of one of them, a table without xor, nothing is changed, and the reason is given."""
        report = self.planted("' refuse ' xor op-of op-run !")
        self.assertEqual([field(report, name) for name in ("translated", "coded", "different")],
                         [-4146, 0, 0])

    def test_another_engine(self):
        """Its machine code is made all the same (unused.fs), and no word is changed."""
        report = self.planted("0 engines-known !")
        self.assertEqual([field(report, name) for name in ("translated", "coded", "different")], [-4147, WORDS, 0])

    def test_small_region(self):
        """When the region is full the words left stay Forth; without room for the first ones, all."""
        for size in range(140000, 250000, 10000):   # more than 10 words, not all
            report = self.planted(f"code-here {size} + code-end !")
            self.assertTrue("threaded -4140" in report, f"{size}: {report[-400:]}")
            self.assertGreater(field(report, "coded"), 10, size)
            self.assertEqual(field(report, "different"), 0, size)
        report = self.planted("code-here 900 + code-end !")
        self.assertEqual([field(report, name) for name in ("translated", "coded", "different")],
                         [-4140, 0, 0])

    def test_every_primitive_is_reached(self):
        """But for the operands' and calls' own cells, and those with a reason."""
        table = set(line_of(self.reports[0], "table"))
        reached = set().union(*(line_of(report, "reached") for report in self.reports))
        excused = set(" ".join(NOT_REACHED).split())
        self.assertEqual(sorted(table - reached - excused), [])
        self.assertEqual(sorted(excused & reached), [], "reached after all: take it out of NOT_REACHED")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--seed", type=int)
    parser.add_argument("--words", type=int, default=WORDS)
    options, tests = parser.parse_known_args()
    if options.seed is None:
        unittest.main(argv=sys.argv[:1] + tests)
    print(run(Program(options.seed).text(options.words)), end="")
