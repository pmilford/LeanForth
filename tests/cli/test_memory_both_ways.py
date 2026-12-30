#!/usr/bin/env python3
"""After a check, all writable memory of a copy of the process that ran the product's machine code is that of one
that ran the Forth words (memory-both-ways.fs), whether or not a word reads it: a write that machine code makes
and Forth does not is seen here alone. A second copy that ran Forth says which cells change from run to run.

Usage (from the repository root): GFORTH=.../gforth-fast python3 tests/cli/test_memory_both_ways.py
  EXPORT...       these exports and no test, a line for each (evidence, by hand); LIST stands for @LIST's lines
Left out: the generator's list and region and the first cells of the bodies that it changed, and the stacks,
where both ways leave remnants of other calls.
"""
import contextlib
import os
import pathlib
import platform
import select
import signal
import struct
import subprocess
import sys
import tempfile
import time
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tests" / "support"))
import toolchain  # noqa: E402

FAST = pathlib.Path(toolchain.gforth()).with_name("gforth-fast")
PAGE, CHUNK = 4096, 256
LIMIT = 120   # seconds for one export's three copies
ACCEPTED = ["tests/reference/composition.ndjson", "tests/reference/inductive/blocks.ndjson"]
REFUSED = ["tests/core/check-declaration-cases/composition-wrong-argument.ndjson",
           "tests/core/check-block-cases/lie.indexed-then-unit-like.ndjson",
           "tests/core/check-block-cases/forged.pow-field.ndjson"]


def mappings(pid):
    """The writable ranges of a process's memory."""
    with open(f"/proc/{pid}/maps", encoding="ascii") as maps:
        lines = [line.split() for line in maps]
    return [(*(int(x, 16) for x in line[0].split("-")), line[5] if len(line) > 5 else "")
            for line in lines if "w" in line[1]]


def runs(pid):
    """Whether the process is there and has not ended."""
    try:
        return pathlib.Path(f"/proc/{pid}/stat").read_text().rpartition(")")[2].split()[0] != "Z"
    except OSError:
        return False


def present(pid, low, high):
    """The numbers of the pages between two addresses that the process has touched."""
    with open(f"/proc/{pid}/pagemap", "rb") as pages:
        pages.seek(low // PAGE * 8)
        data = pages.read((high - low) // PAGE * 8)
    return {low // PAGE + i for i, (entry,) in enumerate(struct.iter_unpack("<Q", data)) if entry >> 62}


def different(one, other, ranges):
    """The addresses of the cells in which two processes differ, and how many pages were compared."""
    cells, count = {}, 0
    with open(f"/proc/{one}/mem", "rb", 0) as a, open(f"/proc/{other}/mem", "rb", 0) as b:
        for low, high in ranges:
            pages = sorted(present(one, low, high) | present(other, low, high))
            count += len(pages)
            while pages:
                n = 1
                while n < min(len(pages), CHUNK) and pages[n] == pages[0] + n:
                    n += 1
                start, pages = pages[0] * PAGE, pages[n:]
                a.seek(start), b.seek(start)
                x, y = a.read(n * PAGE), b.read(n * PAGE)
                if x != y:
                    cells.update((start + i, (x[i:i + 8], y[i:i + 8])) for i in range(0, n * PAGE, 8)
                                 if x[i:i + 8] != y[i:i + 8])
    return cells, count


def on_one_processor():
    """The kernel writes the number of the processor that a program is on into its memory (rseq)."""
    os.sched_setaffinity(0, {max(os.sched_getaffinity(0))})


class Copies:
    """memory-both-ways.fs on a list of exports."""

    def __init__(self, exports, plant=0):
        self.folder = tempfile.TemporaryDirectory(prefix="lf-memory-")
        self.outs = [os.path.join(self.folder.name, f"out{i}") for i in range(3)]
        command = [str(FAST), "-m", "512M", "-r", "1M", "tests/cli/memory-both-ways.fs", str(plant), *self.outs]
        # (Without random addresses, so that a cell that is found can be looked for again.)
        self.process = subprocess.Popen(["setarch", "-R", *command, *exports], cwd=ROOT, stdin=subprocess.PIPE,
                                        stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, preexec_fn=on_one_processor)
        self.exports, self.held, self.own, self.bodies, self.stacks = exports, b"", [], set(), []

    def line(self, until, copies):
        """The next line, or None when the time is over or the program or one of the copies has ended."""
        while b"\n" not in self.held:
            if not select.select([self.process.stdout], [], [], 0.5)[0]:
                if time.monotonic() > until or not all(map(runs, copies)):
                    return None
                continue
            data = os.read(self.process.stdout.fileno(), 65536)
            if not data:
                return None
            self.held += data
        line, self.held = self.held.split(b"\n", 1)
        return line.decode("utf-8", "replace")

    def started(self):
        """The three copies' numbers, once all have ended their work; None when one ended before, or the time is over."""
        until, numbers, ready = time.monotonic() + LIMIT, None, 0
        while not numbers or ready < 3:
            line = self.line(until, numbers or [])
            if line is None:
                for number in numbers or []:
                    with contextlib.suppress(ProcessLookupError):
                        os.kill(number, signal.SIGKILL)   # (copies of ours that their parent has not let go)
                return None
            word, *rest = line.split() or [""]
            if word == "own":
                self.own.append((int(rest[0]), int(rest[1])))
            elif word == "body":
                self.bodies.add(int(rest[0]))
            elif word == "stack":
                self.stacks.append(int(rest[0]))
            elif word == "copies":
                numbers = [int(x) for x in rest]
            ready += word == "ready"
        return numbers

    def excused(self, cell):
        return cell in self.bodies or any(low <= cell < high for low, high in self.own)

    def compared(self):
        """(export, report, whether the reports are equal, pages, cells that differ by the way) for each export."""
        for export in self.exports:
            numbers = self.started()
            if numbers is None:
                yield export, "no answer, or not in time", False, 0, {}
                continue
            maps = [mappings(number) for number in numbers]
            ranges = [(low, high) for low, high, name in maps[0] if name != "[stack]"
                      and not any(low <= at < high for at in self.stacks)]
            by_way, pages = different(numbers[0], numbers[2], ranges)
            by_run = different(numbers[0], numbers[1], ranges)[0]
            cells = {at: pair for at, pair in by_way.items() if at not in by_run and not self.excused(at)}
            if maps[0] != maps[2]:
                cells["mappings"] = (len(maps[0]), len(maps[2]))
            first, _, machine = (pathlib.Path(out).read_bytes() for out in self.outs)
            yield export, machine.decode("utf-8", "replace"), first == machine, pages, cells
            for out in self.outs:
                os.truncate(out, 0)
            self.process.stdin.write(b"go!")
            self.process.stdin.flush()

    def close(self):
        self.process.stdin.close()
        self.process.stdout.close()
        self.process.wait(60)
        self.folder.cleanup()


def results(exports, plant=0):
    copies = Copies(exports, plant)
    try:
        yield from copies.compared()
    finally:
        copies.close()


@unittest.skipUnless(FAST.exists() and platform.machine() == "x86_64", "machine code is for gforth-fast on x86-64")
class SameMemory(unittest.TestCase):
    def test_same(self):
        for export, report, same, pages, cells in results(ACCEPTED + REFUSED):
            with self.subTest(export=export):
                self.assertIn("code 0" if export in ACCEPTED else "code 1", report)
                self.assertTrue(same, report)
                self.assertGreater(pages, 1000)
                self.assertEqual(cells, {})

    def test_one_cell_is_seen(self):
        [(_, _, same, _, cells)] = results(ACCEPTED[:1], plant=1)
        self.assertEqual((same, list(cells.values())), (True, [(struct.pack("<q", 0), struct.pack("<q", 1))]))


def main():
    exports = [name for arg in sys.argv[1:]
               for name in (pathlib.Path(arg[1:]).read_text().split() if arg[0] == "@" else [arg])]
    tried = wrong = refused = 0
    for export, report, same, pages, cells in results([os.path.abspath(name) for name in exports]):
        tried, wrong, refused = tried + 1, wrong + (not same or bool(cells)), refused + ("code 0" not in report)
        if not same or cells:
            print("differs:", export, "" if same else report[-200:], len(cells), "cells",
                  [(hex(at) if isinstance(at, int) else at, *pair) for at, pair in list(cells.items())[:4]], flush=True)
    print(f"{tried} exports, {refused} of them refused; {wrong} differ")
    sys.exit(bool(wrong))


if __name__ == "__main__":
    main() if sys.argv[1:] and not sys.argv[1].startswith(("-", "SameMemory")) else unittest.main()
