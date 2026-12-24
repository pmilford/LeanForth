#!/usr/bin/env python3
"""The elab corpus's runner without its seeds. Its server (tests/elab/fork-server.fs, elab_corpus.py's
Server): every run's status reaches the caller, no ended process is left, and a run that does not
end is stopped. Its comparison with `#print axioms`: names that Lean reads only in «».

  GFORTH=... python3 tests/elab/test_fork_server.py
"""
import os
import pathlib
import re
import subprocess
import sys
import tempfile
import time
import unittest
from unittest import mock

import elab_corpus
from elab_corpus import HERE, OVER_LIMIT, Server, children, ended_children


class ForkServer(unittest.TestCase):
    def setUp(self):
        self.folder = tempfile.TemporaryDirectory()
        self.addCleanup(self.folder.cleanup)
        self.server = Server(os.environ["GFORTH"], pathlib.Path(self.folder.name),
                             script=HERE / "fork-server-double.fs", limit=5)

    def test_each_status_comes_and_no_ended_process_is_left(self):
        # Runs that end at once: before the process between has, now and then.
        for number in range(60):
            status, text = self.server.run(f"{number % 8} run{number}")
            self.assertEqual((status, text), (number % 8, f"run{number}\n"))
        self.assertEqual(ended_children(self.server.process.pid), [])
        self.server.close()

    def test_a_run_that_does_not_end_is_stopped(self):
        started = time.monotonic()
        status, text = self.server.run("0 waits")
        self.assertEqual(status, OVER_LIMIT)
        self.assertIn("waits\n\nthe run did not end in 5 s: 1 process(es) stopped\n", text)
        self.assertLess(time.monotonic() - started, 30)
        self.assertEqual(children(os.getpid()), [self.server.process.pid])
        self.assertEqual(self.server.run("3 next"), (3, "next\n"))
        self.server.close()

    def test_a_server_that_ends_is_said(self):
        self.addCleanup(self.server.out.close)
        self.server.process.stdin.close()
        with open(os.devnull, "wb") as self.server.process.stdin:
            with self.assertRaisesRegex(SystemExit, "the server ended"):
                self.server.run("0 none")


class EndedChildren(unittest.TestCase):
    """ended_children of a process whose child has ended, for certain, when it is looked at."""

    def parent(self, collects):
        """A process with an ended child, which it collects after 0.3 s or never; both ids."""
        process = subprocess.Popen([sys.executable, "-c", f"""if 1:
            import os, sys, time
            child = os.fork() or os._exit(0)
            os.waitid(os.P_PID, child, os.WEXITED | os.WNOWAIT)
            print(child, flush=True)
            if {collects}:
                time.sleep(0.3)
                os.waitpid(child, 0)
            sys.stdin.read()"""], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
        self.addCleanup(process.communicate)
        return process.pid, int(process.stdout.readline())

    def test_a_child_collected_late_does_not_count(self):
        self.assertEqual(ended_children(self.parent(True)[0]), [])

    def test_a_child_never_collected_counts(self):
        pid, child = self.parent(False)
        self.assertEqual(ended_children(pid), [child])

    def test_a_child_gone_since_it_was_listed_does_not_count(self):
        gone = subprocess.Popen(["true"])
        gone.wait()
        with mock.patch.object(elab_corpus, "children", lambda pid: [gone.pid]):
            self.assertEqual(ended_children(os.getpid()), [])


class AxiomNames(unittest.TestCase):
    """axiom_failures over a double of Lean that knows the names of `axioms`, and reads a part of a name
    that is no identifier only in «», as pinned Lean does (run 2026-12-23)."""
    axioms = {"t": "", "T.end": "propext", "commandTypes_,,": "", "x y": "", "x\ny": ""}

    def failures(self, *lines):
        def lean(_, path, *options):
            out = []
            for asked in re.findall(r"#print axioms ((?:«[^»]*»|[^«\n])*)", path.read_text()):
                parts = re.fullmatch(r"(?:(?:\w+|«[^»]*»)\.)*(?:\w+|«[^»]*»)", asked)
                name = re.sub("[«»]", "", asked)
                if not parts or name not in self.axioms:
                    out.append(f"error: Unknown constant `{asked}`")
                    continue
                shown = ".".join(p if re.fullmatch(r"\w+", p) else f"«{p}»" for p in name.split("."))
                out.append(f"'{shown}' depends on axioms: [{self.axioms[name]}]" if self.axioms[name]
                           else f"'{shown}' does not depend on any axioms")
            return 0, "\n".join(out)
        report = "".join(f"{line}; uses 1 imported constants\n" for line in lines)
        with tempfile.TemporaryDirectory() as folder, mock.patch.object(elab_corpus, "lean_run", lean):
            return elab_corpus.axiom_failures("lean", pathlib.Path(folder) / "T.lean", "", report)

    def test_a_name_that_needs_quotes_is_asked_for(self):
        self.assertEqual(self.failures("t: accepted; axioms: none", "T.end: accepted; axioms: propext",
                                       "commandTypes_,,: accepted; axioms: none", "x y: accepted; axioms: none"), [])

    def test_other_axioms_and_no_answer_are_failures(self):
        self.assertEqual(self.failures("commandTypes_,,: accepted; axioms: propext", "gone_,,: accepted; axioms: none"),
                         ["asked for the axioms, Lean ended with status 0 and said: '«commandTypes_,,»' does not "
                          "depend on any axioms\nerror: Unknown constant `«gone_,,»`",
                          "axioms of commandTypes_,,: LeanForth ['propext'], Lean []",
                          "axioms of gone_,,: LeanForth [], Lean ['?']"])

    def test_a_name_with_a_space_is_compared(self):
        self.assertEqual(self.failures("x y: accepted; axioms: propext"),
                         ["axioms of x y: LeanForth ['propext'], Lean []"])
        self.assertEqual(self.failures("x y: accepted; axioms: choice2"),
                         ["axioms of x y: LeanForth ['choice2'], Lean []",
                          "an axiom under the wrong heading: x y: accepted; axioms: choice2; "
                          "uses 1 imported constants"])

    def test_a_name_with_a_newline_is_asked_for_as_it_is(self):
        self.assertEqual(self.failures(r"x\ny: accepted; axioms: none"), [])
        self.assertEqual(self.failures(r"x\ny: accepted; axioms: propext"),
                         [r"axioms of x\ny: LeanForth ['propext'], Lean []"])

    def test_an_accepted_line_that_cannot_be_read_is_a_failure(self):
        self.assertEqual(self.failures("t: accepted; axioms: none", "t: accepted, no axioms"),
                         ["a line that cannot be compared: t: accepted, no axioms; uses 1 imported constants"])


if __name__ == "__main__":
    unittest.main()
