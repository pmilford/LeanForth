"""Which Gforth of a folder of tools runs when none is named: 1.0.2's, else that of the folder
gforth, which a checkout from before 2026-12-29 has (1.0.0), else the PATH's. The shell word
(scripts/start-limit.sh), the Python word (scripts/gforth_pin.py) and the Makefile say the
same, and bin/leanforth starts it. Stand-ins for Gforth only.

Run from the repository root: python3 tests/scripts/test_gforth_pin.py
"""
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
import gforth_pin  # noqa: E402

NEW, OLD = "gforth-1.0.2", "gforth"


class Pinned(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.tree = Path(folder.name)
        self.tools = self.tree / ".tools"

    def installed(self, *folders):
        for folder in folders:
            for engine in ("gforth", "gforth-fast"):
                program = self.tools / folder / "bin" / engine
                program.parent.mkdir(parents=True, exist_ok=True)
                program.write_text(f'#!/bin/sh\necho "{folder} {engine}"\nexit 100\n')
                program.chmod(0o755)

    def by_shell(self, engine):
        run = subprocess.run(["sh", "-uc", '. "$1"; lf_local_gforth "$2" "$3" && echo "$lf_gforth"', "sh",
                              str(ROOT / "scripts/start-limit.sh"), str(self.tools), engine],
                             capture_output=True, text=True, timeout=60)
        self.assertEqual(run.stderr, "")
        return run.stdout.strip() or None

    def by_make(self):
        env = {key: value for key, value in os.environ.items()
               if key not in ("GFORTH", "LEANFORTH_GFORTH", "GFORTH_FAST", "MAKEFLAGS", "MAKELEVEL", "MFLAGS")}
        text = "include Makefile\nshown:\n\t@echo '$(LOCAL_GFORTH) $(GFORTH_FAST)'\n"
        run = subprocess.run(["make", "-s", "-f", "-", "shown", f"TOOLS_DIRS={self.tools}"], cwd=ROOT, input=text,
                             env=env, capture_output=True, text=True, timeout=60)
        self.assertEqual(run.returncode, 0, run.stderr)
        return run.stdout.split()

    def asked(self, folder):
        want = [str(self.tools / folder / "bin" / engine) for engine in ("gforth", "gforth-fast")]
        self.assertEqual([self.by_shell("gforth"), self.by_shell("gforth-fast")], want)
        self.assertEqual([str(gforth_pin.local(self.tools)), str(gforth_pin.local(self.tools, "gforth-fast"))], want)
        self.assertEqual(self.by_make(), want)

    def test_both_folders(self):
        self.installed(OLD, NEW)
        self.asked(NEW)

    def test_only_the_new(self):
        self.installed(NEW)
        self.asked(NEW)

    def test_only_the_old(self):
        self.installed(OLD)
        self.asked(OLD)

    def test_neither(self):
        self.assertEqual((self.by_shell("gforth"), gforth_pin.local(self.tools)), (None, None))

    def test_leanforth_starts_it(self):
        for name in ("bin", "scripts"):
            shutil.copytree(ROOT / name, self.tree / name, ignore=shutil.ignore_patterns("__pycache__"))
        env = {key: value for key, value in os.environ.items() if key != "GFORTH"}
        for folder in (OLD, NEW):
            self.installed(folder)
            run = subprocess.run([str(self.tree / "bin/leanforth"), "help"], env=env, stdin=subprocess.DEVNULL,
                                 capture_output=True, text=True, timeout=60)
            self.assertEqual((run.returncode, run.stdout, run.stderr), (0, f"{folder} gforth-fast\n", ""))


if __name__ == "__main__":
    unittest.main()
