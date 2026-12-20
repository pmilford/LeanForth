#!/usr/bin/env python3
"""bin/leanforth check --olean on pinned Lean's module files (make test-olean; slice 6d).

check --olean MODULE --lean-path DIR reads MODULE's module files and their imports
(src/bridge/module-export.fs), writes their constants as lean4export's records and checks
them. Here, on Init.Prelude of pinned Lean's lib/lean (lean --print-prefix): every
declaration written accepted, the left-out count printed, the snapshot saved and read back
(with --any-lean-version: its records were written by LeanForth, githash "none") with the
module set as its store identity (each module's name, main part's size and SHA-256), the JSON
report's counts with the lines of its own on standard error; a missing module and an
ill-formed name refused (exit 4) with the reason; every misuse of --olean and --lean-path
refused before anything is read.

GFORTH and LEAN name the engine and pinned Lean, as the Makefile passes them. Exit 0 when
all pass."""
import hashlib
import json
import os
import pathlib
import subprocess
import sys
import tempfile
import unittest

ROOT = pathlib.Path(__file__).resolve().parent.parent.parent
sys.path.insert(0, str(ROOT / "tests" / "support"))
import toolchain  # noqa: E402

LEANFORTH = ROOT / "bin" / "leanforth"
TEST_LIMIT = int(os.environ.get("TEST_TIMEOUT", "1800"))
LIB = subprocess.run([toolchain.lean(), "--print-prefix"], capture_output=True, text=True,
                     check=True).stdout.strip() + "/lib/lean"


def check(*args):
    env = dict(os.environ, GFORTH=toolchain.gforth())
    return subprocess.run([str(LEANFORTH), "check", *args], capture_output=True, text=True,
                          cwd=ROOT, env=env, timeout=TEST_LIMIT)


class Olean(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.folder = tempfile.TemporaryDirectory()
        cls.snapshot = str(pathlib.Path(cls.folder.name) / "prelude.lfsn")
        cls.run_ = check("--olean", "Init.Prelude", "--lean-path", LIB,
                         "--save-snapshot", cls.snapshot)

    @classmethod
    def tearDownClass(cls):
        cls.folder.cleanup()

    def test_prelude_checked(self):
        r = self.run_
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        lines = r.stdout.splitlines()
        self.assertEqual(lines[0], f"module files: 1 modules from {LIB}: 2340 constants, 2287 "
                         "written for the kernel, 0 theorems in two modules (the later kept, "
                         "as Lean's import)")
        self.assertIn("2287 declarations: 2287 accepted", r.stdout)
        self.assertEqual(lines[-1], "left out: 53 unsafe or partial constants, not checked: 32 "
                         "partial definitions, 11 unsafe definitions, 2 unsafe opaque "
                         "constants, 8 unsafe axioms, 0 unsafe of the other kinds")
        self.assertIn("snapshot: written to", r.stdout)

    def test_snapshot_read_back(self):
        r = check("--snapshot", self.snapshot, "--any-lean-version")
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        self.assertIn("2287 results taken from it", r.stdout)
        refused = check("--snapshot", self.snapshot)
        self.assertNotEqual(refused.returncode, 0)

    def test_identity(self):
        """The snapshot's store identity is the module set: its text's SHA-256 and size."""
        main = (pathlib.Path(LIB) / "Init" / "Prelude.olean").read_bytes()
        githash = subprocess.run([toolchain.lean(), "--githash"], capture_output=True,
                                 text=True, check=True).stdout.strip()
        text = (f"leanforth module files 1\ngithash {githash}\nmodule Init.Prelude "
                f"{len(main)} {hashlib.sha256(main).hexdigest()}\n").encode()
        r = check("--snapshot", self.snapshot, "--any-lean-version", "--json")
        export = json.loads(r.stdout)["snapshot"]["export"]
        self.assertEqual((export["sha256"], export["bytes"]),
                         (hashlib.sha256(text).hexdigest(), len(text)))

    def test_json(self):
        r = check("--olean", "Init.Prelude", "--lean-path", LIB, "--json")
        self.assertEqual(r.returncode, 0, r.stderr)
        report = json.loads(r.stdout)
        self.assertEqual(report["counts"]["accepted"], 2287)
        self.assertEqual(report["counts"]["declarations"], 2287)
        self.assertIn("module files: 1 modules", r.stderr)
        self.assertIn("left out: 53 unsafe or partial constants", r.stderr)

    def test_refused(self):
        r = check("--olean", "No.Such", "--lean-path", LIB)
        self.assertEqual(r.returncode, 4)
        self.assertEqual(r.stderr + r.stdout, f"error: module files: object file '{LIB}/No/"
                         "Such.olean' of module No.Such does not exist\n")
        r = check("--olean", "A..B", "--lean-path", LIB)
        self.assertEqual((r.returncode, r.stdout), (4, "error: module files: ill-formed import\n"))

    def test_misuse(self):
        for args, said in ((["--lean-path", LIB], "--lean-path goes with --olean"),
                           (["--olean", "Init.Prelude"], "--olean needs --lean-path DIR"),
                           (["--olean", "Init.Prelude", "--lean-path", LIB,
                             "tests/cli/chain.ndjson"],
                            "--olean reads module files: no EXPORT, --snapshot or --record")):
            r = check(*args)
            self.assertEqual(r.returncode, 4, args)
            self.assertIn("error: " + said, r.stdout + r.stderr, args)


if __name__ == "__main__":
    unittest.main()
