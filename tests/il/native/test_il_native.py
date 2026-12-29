#!/usr/bin/env python3
"""Random programs of Lean's intermediate language (random_il.py) run as emit.fs's Forth words and
as machine code (src/il/native/): the answers, the reference count of every object in them, the
heartbeats and the free memory must be the same, and what this comparison itself must notice.

Usage (from the repository root): GFORTH=.../gforth-fast python3 tests/il/native/test_il_native.py
  [BothWays.test_same ...]                   the tests, or those named
  [--seed N] [--count M] [--functions K]     M programs of their own from seed N on

On a Gforth without this machine code both ways are Forth, and only the programs are checked.
"""
import argparse
import os
import resource
import subprocess
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from grid_il import grid  # noqa: E402
from random_il import Program  # noqa: E402

GFORTH = os.environ.get("GFORTH", "gforth-fast")
SEEDS = range(1, 9)
FUNCTIONS = 60
CHECKING = "create lf-rt-check"   # the runtime that notices a wrong count (src/rt/words.fs)
MEMORY = 4_000_000 * 1024   # bytes of addresses for one run: a program without end stops there
MACHINE_CODE = "lean-functions-tried"   # on another Gforth only made (unused.fs)
STANDS_FOR = "lf-il-native order+\n' sum stands-for {}\norder-"   # the addition for this word


def limited():
    resource.setrlimit(resource.RLIMIT_AS, (MEMORY, MEMORY))


def printed(last, before="", way="", plant=()):
    """What one-way.fs prints, a line of Forth or a file last."""
    command = [GFORTH, "-m", "512M", "-r", "16M", "-d", "16M", "-l", "16M", "-e", before,
               os.path.join(HERE, "one-way.fs"), *(part for line in (*plant, way) for part in ("-e", line)),
               *last, "-e", "bye"]
    done = subprocess.run(command, stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=60,
                          preexec_fn=limited)
    if done.returncode or "Backtrace" in done.stderr:
        raise AssertionError(done.stdout[-500:] + done.stderr[-1500:])
    return done.stdout.splitlines()


def run(path, functions, **how):
    """What the program at path gives, a line for each run."""
    return printed(["-e", f's" {path}" program {functions} dup runs native-runs'], **how)


class Comparison:
    """One program: written once, run any number of ways."""

    def __init__(self, seed, functions=FUNCTIONS):
        self.folder = tempfile.TemporaryDirectory(ignore_cleanup_errors=True)
        self.path, self.functions = os.path.join(self.folder.name, "p.seed"), functions
        with open(self.path, "w", encoding="ascii") as out:
            out.write(Program(seed).text(functions))

    def run(self, **how):
        return run(self.path, self.functions, **how)

    def problems(self, threaded, native):
        """What is wrong with the two outputs, as text; empty when nothing is."""
        found = [f"threaded {a}\n  native {b}" for a, b in zip(threaded[:-1], native[:-1]) if a != b]
        if len(threaded) != self.functions + 1 or len(native) != len(threaded):
            found.append(f"{len(threaded)} and {len(native)} lines")
        for line in threaded[:-1]:
            fields = line.split()
            if "THROW" in line or len(fields) != 6 or fields[1] != fields[4]:
                found.append(f"the program itself is wrong: {line}")
        return found


def stay_forth(path):
    """The run words that apply a closure to more than 16 arguments: left to emit.fs."""
    left, name = set(), ""
    with open(path, encoding="ascii") as text:
        for fields in map(str.split, text):
            if fields[0] == "F":
                name = fields[1]
            elif fields[0] == "V" and fields[3] == "ap" and int(fields[5]) > 16:
                left.add(name)
    return sum(name.startswith("R.run") for name in left)


def machine_code_here():
    known = "include src/lib/native/noted.fs include src/lib/native/translate.fs lf-native order+ native-engine? . bye"
    done = subprocess.run([GFORTH, "-m", "64M", "-e", known], text=True,
                          stdin=subprocess.DEVNULL, capture_output=True, cwd=os.path.join(HERE, "../../.."))
    return done.stdout.strip() == "-1"


class BothWays(unittest.TestCase):
    def test_same(self):
        words = FUNCTIONS if machine_code_here() else 0
        for seed in SEEDS:
            with self.subTest(seed=seed):
                program = Comparison(seed)
                threaded, native = program.run(), program.run(way=MACHINE_CODE)
                self.assertEqual(program.problems(threaded, native), [])
                self.assertEqual(threaded[-1], "as machine code: 0 ")
                made = words - stay_forth(program.path) if words else 0
                self.assertEqual(native[-1], f"as machine code: {made} ")

    def test_words_by_value(self):
        """Each runtime word on numbers gives what the Forth word gives, for the numbers at every edge."""
        with tempfile.TemporaryDirectory() as folder:
            functions, calls = grid(folder)
            self.assertGreater(functions, 3000)
            self.assertGreater(calls, 50000)
            program = [os.path.join(folder, "g.fs")]
            threaded, native = printed(program), printed(program, way=MACHINE_CODE)
            self.assertGreater(len(threaded), functions)
            self.assertEqual([(a, b) for a, b in zip(threaded[:-1], native[:-1]) if a != b][:3], [])
            made = functions if machine_code_here() else 0
            self.assertEqual((threaded[-1], native[-1]), ("as machine code: 0 ", f"as machine code: {made} "))
            self.assertEqual(len(threaded), len(native))

    def test_kept_program(self):
        """The program that random.fs runs on every Gforth is the generator's."""
        with open(os.path.join(HERE, "fixtures", "random.seed"), encoding="ascii") as kept:
            self.assertEqual(kept.read(), Program(1).text(10))

    def test_programs_count_right(self):
        """The runtime that checks each object finds no fault with the programs."""
        for seed in SEEDS:
            with self.subTest(seed=seed):
                lines = Comparison(seed).run(before=CHECKING)
                self.assertEqual([line for line in lines if "THROW" in line], [])


@unittest.skipUnless(machine_code_here(), "no machine code on this Gforth")
class Planted(unittest.TestCase):
    """A wrong word in the machine code's table is noticed."""

    def noticed(self, plant):
        for seed in SEEDS:
            program = Comparison(seed)
            try:
                native = program.run(way=MACHINE_CODE, plant=plant)
            except (AssertionError, subprocess.TimeoutExpired):
                return True
            if program.problems(program.run(), native):
                return True
        return False

    def test_wrong_operation(self):
        for word in "uint64-sub uint8-land uint64-xor nat-sub usize-dec-lt uint32-dec-eq nat-dec-le".split():
            with self.subTest(word=word):
                self.assertTrue(self.noticed(STANDS_FOR.format(word).splitlines()))

    def test_nothing_planted(self):
        self.assertFalse(self.noticed(STANDS_FOR.format("uint64-add").splitlines()))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--seed", type=int)
    parser.add_argument("--count", type=int, default=1)
    parser.add_argument("--functions", type=int, default=FUNCTIONS)
    options, rest = parser.parse_known_args()
    if options.seed is None:
        unittest.main(argv=sys.argv[:1] + rest)
    wrong = 0
    for seed in range(options.seed, options.seed + options.count):
        program = Comparison(seed, options.functions)
        found = program.problems(program.run(), program.run(way=MACHINE_CODE))
        wrong += bool(found)
        for line in found[:3]:
            print(f"seed {seed}: {line}")
    print(f"{options.count} programs, {wrong} wrong")
    sys.exit(bool(wrong))


if __name__ == "__main__":
    main()
