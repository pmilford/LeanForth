#!/usr/bin/env python3
"""Tests of scripts/reads.py, the list of the files a run opened, on a small repository of their own: every way a
program can read a file of the tree is listed, and what the watch cannot follow makes the answer unknown."""
import importlib.util
import os
import pathlib
import shutil
import subprocess
import sys
import tempfile
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[2]
spec = importlib.util.spec_from_file_location("reads", ROOT / "scripts/reads.py")
reads = importlib.util.module_from_spec(spec)
spec.loader.exec_module(reads)

FILES = {"a.txt": "a\n", "b.txt": "b\n", "tool": "#!/bin/sh\necho tool\n", "lib/module.py": "X = 1\n",
         "lib/user.py": "import module\n", "deep/er/c.txt": "c\n", ".claude/agents/x.md": "x\n", "sp ace/ü.txt": "u\n"}


class Reads(unittest.TestCase):
    def setUp(self):
        self.top = tempfile.mkdtemp(prefix="lf-reads-test-")
        self.addCleanup(shutil.rmtree, self.top)
        for name, text in FILES.items():
            path = pathlib.Path(self.top, name)
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text, encoding="utf-8")
        os.chmod(os.path.join(self.top, "tool"), 0o755)
        for command in (["init", "-q"], ["add", "-A"]):
            subprocess.run(["git", *command], cwd=self.top, check=True)

    def seen(self, *command, known=True):
        with reads.Watch(self.top) as seen:
            subprocess.run(command, cwd=self.top, check=True, capture_output=True)
        self.assertEqual(seen.known, known, seen.why)
        return seen

    def test_nothing_opened(self):
        self.assertEqual((self.seen("true").files, self.seen("true").folders), (set(), set()))

    def test_files_read_and_programs_started(self):
        self.assertEqual(self.seen("sh", "-c", "cat a.txt; ./tool; (setsid cat deep/er/c.txt)").files, {"a.txt", "tool", "deep/er/c.txt"})
        self.assertEqual(self.seen("cat", "sp ace/ü.txt", ".claude/agents/x.md").files, {"sp ace/ü.txt", ".claude/agents/x.md"})

    def test_opened_and_not_read_or_written_counts_too(self):
        self.assertEqual(self.seen(sys.executable, "-c", "import os; os.open('b.txt', os.O_RDONLY); open('a.txt', 'a')").files,
                         {"a.txt", "b.txt"})

    def test_a_compiled_module_stands_for_its_source(self):
        for _ in range(2):   # the second run opens the .pyc alone or both
            self.assertEqual(self.seen("env", "-u", "PYTHONDONTWRITEBYTECODE", "-u", "PYTHONPYCACHEPREFIX", sys.executable, "lib/user.py").files,
                             {"lib/user.py", "lib/module.py"})
        self.assertTrue(list(pathlib.Path(self.top, "lib/__pycache__").glob("module.*.pyc")))

    def test_a_listed_folder(self):
        self.assertEqual(self.seen("ls", "deep/er").folders, {"deep/er"})
        self.assertEqual(self.seen("ls", ".").folders, {""})

    def test_through_a_bind_mount(self):
        bwrap = ["bwrap", "--ro-bind", "/", "/", "--bind", self.top, "/mnt"]
        if not shutil.which("bwrap") or subprocess.run([*bwrap, "true"], capture_output=True).returncode:
            self.skipTest("no bwrap here")
        self.assertEqual(self.seen(*bwrap, "cat", "/mnt/deep/er/c.txt").files, {"deep/er/c.txt"})

    def test_a_file_there_before_that_git_does_not_track(self):
        pathlib.Path(self.top, "made.o").write_text("old")
        self.assertIn("made.o", " ".join(self.seen("cat", "made.o", known=False).why))
        self.seen("sh", "-c", "echo new > fresh.o; cat fresh.o")   # its own product says nothing new

    def test_a_folder_taken_away(self):
        self.assertIn("deep/er", " ".join(self.seen("mv", "deep/er", "deep/other", known=False).why))

    def test_a_queue_that_ran_over(self):
        watch = reads.Watch(self.top)
        read, write = os.pipe()
        os.write(write, reads.EVENT.pack(-1, reads.IN_Q_OVERFLOW, 0, 0))
        watch.fd = read
        self.assertTrue(watch.take() and not watch.known)
        for fd in (read, write, *watch.over):
            os.close(fd)

    def test_a_watch_that_tells_nothing(self):
        with reads.Watch(self.top) as seen:
            seen.take = lambda: False
        self.assertFalse(seen.known)

    def test_no_repository(self):
        with tempfile.TemporaryDirectory(prefix="lf-reads-test-") as empty, reads.Watch(empty) as seen:
            pass
        self.assertFalse(seen.known)


if __name__ == "__main__":
    unittest.main()
