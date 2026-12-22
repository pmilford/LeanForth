#!/usr/bin/env python3
"""The server of the elab corpus without its seeds (tests/elab/fork-server.fs, elab_corpus.py's
Server): every run's status reaches the caller, no ended process is left, and a run that does not
end is stopped.

  GFORTH=... python3 tests/elab/test_fork_server.py
"""
import os
import pathlib
import tempfile
import time
import unittest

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


if __name__ == "__main__":
    unittest.main()
