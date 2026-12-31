"""Which Gforth runs when none is named: 1.0.2 of a folder of tools, else the PATH's. The shell
word (scripts/start-limit.sh), the Python word (scripts/gforth_pin.py) and the Makefile say the
same, and bin/leanforth starts it. Gforth 1.0.0, which a checkout from before 2026-12-29 has in
the folder gforth, is no longer supported: nobody takes it, and bin/leanforth says how to
install 1.0.2. Stand-ins for Gforth only.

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


class MadeUp(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.tree = Path(folder.name)
        self.tools = self.tree / ".tools"

    def stand_ins(self, folder, version):
        """gforth and gforth-fast in that folder: they say this version, and that they were started."""
        folder.mkdir(parents=True, exist_ok=True)
        for engine in ("gforth", "gforth-fast"):
            program = folder / engine
            program.write_text(f'#!/bin/sh\nif [ "$1" = --version ]; then echo "gforth {version} amd64" >&2; exit 0; fi\n'
                               f'echo "started {version} {engine}"\nexit 100\n')
            program.chmod(0o755)

    def installed(self, *folders):
        for folder in folders:
            self.stand_ins(self.tools / folder / "bin", "1.0.2" if folder == NEW else "1.0.0")


class Pinned(MadeUp):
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

    def asked(self):
        want = [str(self.tools / NEW / "bin" / engine) for engine in ("gforth", "gforth-fast")]
        self.assertEqual([self.by_shell("gforth"), self.by_shell("gforth-fast")], want)
        self.assertEqual([str(gforth_pin.local(self.tools)), str(gforth_pin.local(self.tools, "gforth-fast"))], want)
        self.assertEqual(self.by_make(), want)

    def test_both_folders(self):
        self.installed(OLD, NEW)
        self.asked()

    def test_only_the_new(self):
        self.installed(NEW)
        self.asked()

    def test_only_the_old_or_none(self):
        for folders in ((), (OLD,)):
            self.installed(*folders)
            self.assertEqual((self.by_shell("gforth"), gforth_pin.local(self.tools)), (None, None))
            self.assertFalse(any(OLD + "/bin" in word for word in self.by_make()))


class Launcher(MadeUp):
    """bin/leanforth in a copy of the checkout with made-up tools, and a PATH without a Gforth but the test's own."""

    def setUp(self):
        super().setUp()
        for name in ("bin", "scripts"):
            shutil.copytree(ROOT / name, self.tree / name, ignore=shutil.ignore_patterns("__pycache__"))
        self.path = self.tree / "path"
        self.path.mkdir()
        for program in ("bash", "sh", "dirname", "readlink", "git", "stat"):
            (self.path / program).symlink_to(shutil.which(program))

    def test_too_old_for_elab(self):
        other = self.tree / "other"
        self.stand_ins(other, "0.7.3")
        for command in ("elab", "warm", "build", "convert"):
            self.refused(f"{other / 'gforth'} is gforth 0.7.3 amd64, which cannot run {command}", other / "gforth", command)
        self.stand_ins(other, "1.0.2")
        self.assertEqual(self.runs(other / "gforth", "elab"), (0, "started 1.0.2 gforth\n", ""))

    def runs(self, gforth=None, command="help"):
        env = {key: value for key, value in os.environ.items() if key != "GFORTH"} | {"PATH": str(self.path)}
        if gforth:
            env["GFORTH"] = str(gforth)
        run = subprocess.run([str(self.path / "bash"), str(self.tree / "bin/leanforth"), command], env=env,
                             stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=60)
        return run.returncode, run.stdout, run.stderr

    def refused(self, why, gforth=None, command="help"):
        code, out, err = self.runs(gforth, command)
        self.assertEqual((code, out), (5, ""))
        self.assertEqual(err, f"leanforth: {why}; LeanForth needs Gforth 1.0.2. To install it beside any other:\n"
                              f"  cd {self.tree.resolve()} && scripts/install-gforth.sh .tools/gforth-1.0.2\n")

    def test_the_pinned_one_starts(self):
        self.stand_ins(self.path, "1.0.0")   # the PATH's is not asked
        self.installed(OLD, NEW)
        self.assertEqual(self.runs(), (0, "started 1.0.2 gforth-fast\n", ""))

    def test_none(self):
        self.refused("no Gforth found")

    def test_only_the_old(self):
        self.installed(OLD)
        self.refused("the Gforth in .tools/gforth is 1.0.0, which is no longer supported")
        self.stand_ins(self.tools / OLD / "bin", "1.0.3")   # (that folder's is asked, not guessed)
        self.refused("no Gforth found")

    def test_the_path(self):
        self.stand_ins(self.path, "1.0.0")
        self.refused("gforth-fast is Gforth 1.0.0, which is no longer supported")
        for version in ("0.7.3", "1.0.2"):
            self.stand_ins(self.path, version)
            self.assertEqual(self.runs(), (0, f"started {version} gforth-fast\n", ""))

    def test_the_path_beside_the_old(self):
        self.installed(OLD)
        self.stand_ins(self.path, "0.7.3")
        self.refused("the Gforth in .tools/gforth is 1.0.0, which is no longer supported")
        self.stand_ins(self.path, "1.0.2")
        self.assertEqual(self.runs(), (0, "started 1.0.2 gforth-fast\n", ""))

    def test_the_one_named(self):
        self.installed(OLD, NEW)
        old = self.tools / OLD / "bin/gforth-fast"
        self.refused(f"{old} is Gforth 1.0.0, which is no longer supported", old)
        other = self.tree / "other"
        for version in ("0.7.3", "1.0.2"):
            self.stand_ins(other, version)
            self.assertEqual(self.runs(other / "gforth"), (0, f"started {version} gforth\n", ""))


if __name__ == "__main__":
    unittest.main()
