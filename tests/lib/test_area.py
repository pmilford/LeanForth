#!/usr/bin/env python3
"""src/lib/area.fs where the process ends: an area's word that returns, or that lets a THROW out,
ends Gforth with status 1 and the error on stderr; the switching side never goes on.

  GFORTH=... python3 tests/lib/test_area.py
"""
import os
import pathlib
import re
import resource
import subprocess
import unittest

SOURCES = pathlib.Path(__file__).resolve().parents[2] / "src"
LIBRARY = SOURCES / "lib/area.fs"
MADE = ": made ( xt -- area ) 65536 dup dup dup area-new throw ; "


def said(program, first="", memory=1 << 31):
    return subprocess.run([os.environ["GFORTH"], "-e", f"{first} require {LIBRARY} {program} bye"], stdin=subprocess.DEVNULL,
                          capture_output=True, text=True, timeout=30,
                          preexec_fn=lambda: resource.setrlimit(resource.RLIMIT_AS, (memory, memory)))


@unittest.skipUnless(said("areas? .").stdout.startswith("-1"), "this Forth has no areas")
class Ends(unittest.TestCase):
    def ended(self, word, before="", first=""):
        run = said(f"{MADE} : body {word} ; ' body made constant a "
                   f": goes {before} a area-go ; ' goes catch .( went on)", first)
        self.assertNotIn("went on", run.stdout + run.stderr)
        # Gforth's own end, with status 0, which scripts/gforth-strict.sh would turn into 1.
        self.assertNotIn("uncaught exception", run.stderr)
        return run.returncode, run.stderr

    def test_a_word_that_returns(self):
        status, error = self.ended("1 drop")
        self.assertEqual(status, 1)
        self.assertIn("-4103", error)

    def test_a_throw_let_out(self):
        status, error = self.ended("-13 throw")
        self.assertEqual(status, 1)
        self.assertIn("Undefined word", error)

    def test_a_throw_while_the_error_is_told(self):
        # The host's word for an error's text, as the library finds it, THROWs.
        status, _ = self.ended("-13 throw", first=": .error-string ( error -- ) drop -37 throw ;")
        self.assertEqual(status, 1)

    def test_a_throw_let_out_of_an_area_begun_in_an_area(self):
        status, error = self.ended("[: -13 throw ;] made area-go .\" went on\"")
        self.assertEqual(status, 1)
        self.assertIn("Undefined word", error)

    def test_no_memory_for_the_input_at_the_first_switch(self):
        # The heap is used up between area-new and area-go, the largest blocks first.
        status, error = self.ended("1 drop", "0 20 do begin 1 i lshift allocate nip until -1 +loop")
        self.assertEqual(status, 1)
        self.assertIn("allocate", error)


MOST = pathlib.Path("/proc/sys/vm/max_map_count")


@unittest.skipUnless(said("areas? .").stdout.startswith("-1"), "this Forth has no areas")
@unittest.skipUnless(MOST.exists() and int(MOST.read_text()) < 1 << 21, "no limit on mappings that a test can reach")
class Mappings(unittest.TestCase):
    def made(self, room):
        """The outcome of area-new when Linux gives the process only room mappings more."""
        run = said(f"require {SOURCES.parent}/tests/support/mappings.fs "
                   f": tries {room} used-up ['] noop 65536 dup dup dup area-new . 0<> . ; tries", memory=1 << 35)
        self.assertEqual(run.returncode, 0, run.stderr)
        return run.stdout.split()

    def test_an_area_without_all_its_guard_pages_is_refused(self):
        # The engine makes the block and says nothing; with 8 only the last page has no guard.
        for room in 0, 2, 4, 6, 8:
            with self.subTest(room=room):
                self.assertEqual(self.made(room), ["-4102", "0"])

    def test_an_area_that_has_them_is_made(self):
        self.assertEqual(self.made(30), ["0", "-1"])


class Callers(unittest.TestCase):
    def test_one_word_of_the_sources_switches(self):
        """Switches are counted by the one word that calls area-go, in src/rt/tasks.fs."""
        calls = []
        for path in sorted(SOURCES.rglob("*.fs")):
            if path != LIBRARY:
                code = re.sub(r"(?m)(?:^|\s)\\\s.*$|\s\(\s[^)]*\)", " ", path.read_text(errors="replace"))
                calls += [path.name] * code.lower().split().count("area-go")
        self.assertEqual(calls, ["tasks.fs"])


if __name__ == "__main__":
    unittest.main()
