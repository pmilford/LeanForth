#!/usr/bin/env python3
"""Tests of tests/core/check_log_isolation.py's lookup rule (make test-log), on a small tree of
their own beside the real log module: the layers that run text by design (RUNS_TEXT) may name
EVALUATE, src/il/ may name SEARCH-WORDLIST alone (LAYER_LOOKUPS), and src/bridge/ and every
other layer may name no lookup (the S1 fix-round review, L1). Run from the repository root:
  python3 tests/core/test_check_log_isolation.py"""
import pathlib
import shutil
import subprocess
import sys
import tempfile
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[2]
CHECK = ROOT / "tests/core/check_log_isolation.py"
LOG = "src/core/derivation-log.fs"
FILES = {
    "src/rt/r.fs": ": r ( c-addr u -- ) evaluate ;\n",
    "src/author/a.fs": ": a ( c-addr u -- ) evaluate ;\n",
    "src/il/i.fs": ": i ( c-addr u wid -- 0 | xt n ) search-wordlist ;\n",
}


class LookupRule(unittest.TestCase):
    def setUp(self):
        self.top = pathlib.Path(tempfile.mkdtemp(prefix="lf-log-isolation-test-"))
        (self.top / LOG).parent.mkdir(parents=True)
        shutil.copy(ROOT / LOG, self.top / LOG)
        for name, text in FILES.items():
            self.write(name, text)

    def tearDown(self):
        shutil.rmtree(self.top, ignore_errors=True)

    def write(self, name, text):
        path = self.top / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8")

    def run_check(self):
        return subprocess.run([sys.executable, str(CHECK)], cwd=self.top, stdin=subprocess.DEVNULL,
                              capture_output=True, text=True)

    def test_the_layers_allowed_pass(self):
        run = self.run_check()
        self.assertEqual(run.returncode, 0, run.stdout)

    def test_il_may_not_run_text(self):
        self.write("src/il/e.fs", ": e ( c-addr u -- ) evaluate ;\n")
        run = self.run_check()
        self.assertEqual(run.returncode, 1, run.stdout)
        self.assertIn("src/il/e.fs: looks names up or runs text: ['evaluate']", run.stdout)
        self.assertNotIn("src/il/i.fs", run.stdout)

    def test_the_bridge_may_not_look_names_up(self):
        self.write("src/bridge/b.fs", ": b ( c-addr u wid -- 0 | xt n ) search-wordlist ;\n")
        run = self.run_check()
        self.assertEqual(run.returncode, 1, run.stdout)
        self.assertIn("src/bridge/b.fs: looks names up or runs text: ['search-wordlist']", run.stdout)

    def test_the_kernel_may_not_name_evaluate_in(self):
        self.write("src/kernel/k.fs", ": k ( c-addr u wid -- ) evaluate-in ;\n")
        run = self.run_check()
        self.assertEqual(run.returncode, 1, run.stdout)
        self.assertIn("src/kernel/k.fs: looks names up or runs text: ['evaluate-in']", run.stdout)

    def test_a_macro_is_defined_at_top_level_only(self):
        self.write("src/kernel/k.fs", "macro: k ( n -- m ) 1+ ;macro\n: u ( n -- m ) k ;\n")
        run = self.run_check()
        self.assertEqual(run.returncode, 0, run.stdout)
        self.write("src/kernel/k.fs", ": k ( -- ) macro: ;\n: d ( entry -- ) macro-define ;\n")
        run = self.run_check()
        self.assertEqual(run.returncode, 1, run.stdout)
        self.assertIn("src/kernel/k.fs: names ['macro:'] inside a definition", run.stdout)
        self.assertIn("src/kernel/k.fs: looks names up or runs text: ['macro-define']", run.stdout)

    def test_the_kernel_may_not_look_up_inside_a_macro(self):
        self.write("src/kernel/k.fs", "macro: k ( c-addr u wid -- x ) search-wordlist ;macro\n")
        run = self.run_check()
        self.assertEqual(run.returncode, 1, run.stdout)

    def portability(self, text):
        self.write("src/lib/portability.fs", text)
        run = self.run_check()
        return run.returncode, "portability.fs: looks names up or runs text: ['evaluate']" in run.stdout

    def test_only_the_locals_fallback_may_run_text(self):
        block = "[undefined] {: [if]\n: | [ 1 ] [if] 1 [then] evaluate ;\n[then]\n"
        self.assertEqual(self.portability(block + ": max-n 1 ;\n"), (0, False))
        self.assertEqual(self.portability(block + ": x evaluate ;\n"), (1, True))
        self.assertEqual(self.portability("[undefined] y [if]\n: y evaluate ;\n[then]\n"), (1, True))
        self.assertEqual(self.portability(block + block), (1, True))
        self.assertEqual(self.portability(block.replace("\n[then]\n", "\n")), (1, True))


if __name__ == "__main__":
    unittest.main()
