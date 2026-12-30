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
        self.assertIn("src/kernel/k.fs: names macro: inside a definition", run.stdout)
        self.assertIn("src/kernel/k.fs: looks names up or runs text: ['macro-define']", run.stdout)

    def test_no_layer_gives_a_word_an_optimizer(self):
        self.refused(": k ( xt -- ) in-place ;\n", "looks names up or runs text: ['in-place']")

    def test_one_file_of_the_machine_code_gives_an_entry_an_optimizer(self):
        text = "noname create ' e set-optimizer 0 ,\n"
        self.write("src/il/native/routines.fs", text)
        self.assertEqual(self.run_check().returncode, 0)
        self.write("src/il/native/routines.fs", text + ": k ( xt -- ) in-place ;\n")
        self.assertIn("runs text: ['in-place']", self.run_check().stdout)
        self.write("src/il/native/routines.fs", "")
        self.write("src/il/native/words.fs", text)
        run = self.run_check()
        self.assertEqual(run.returncode, 1, run.stdout)
        self.assertIn("src/il/native/words.fs: looks names up or runs text: ['set-optimizer']", run.stdout)

    def test_the_region_of_the_machine_code_is_named_by_one_file(self):
        text = """: region-of ( u -- ) s" in-region" ['] extra-section execute-parsing ;\n"""
        self.write("src/lib/native/asm.fs", text)
        self.assertEqual(self.run_check().returncode, 0)
        self.write("src/lib/native/asm.fs", "")
        self.refused(text, "looks names up or runs text: ['execute-parsing']")

    def refused(self, text, why):
        self.write("src/kernel/k.fs", text)
        run = self.run_check()
        self.assertEqual(run.returncode, 1, text)
        self.assertIn(f"src/kernel/k.fs: {why}", run.stdout, text)

    def test_an_ender_closes_its_own_opener(self):
        self.refused(":noname drop postpone true ; : z ( -- f ) false ;macro : u z ;\n",
                     ";macro closes a definition that : opens")
        self.refused(":noname 1 ;macro\n", ";macro closes a definition that :noname opens")
        self.refused("macro: k ( n -- m ) 1+ ; : u k ;\n", "; closes a definition that macro: opens")
        self.refused("macro: k ( n -- m ) 1+\n", "no ;macro closes a macro:")
        self.refused(": k ( n -- m ) 1+ ; ;macro\n", "a ;macro closes no definition")

    def test_macro_gets_no_other_name(self):
        for text, before in (("' macro: alias m", "'"), ("' macro: constant m", "'"),
                             ("defer m ' macro: is m", "m '"), ("synonym m macro:", "synonym m"),
                             ("SYNONYM m MACRO:", "synonym m"), (": e 1 ; ' ;macro alias e", "; '"),
                             ("synonym e ;macro", "synonym e")):
            word = ";macro" if ";macro" in text else "macro:"
            self.refused(text + "\n: d ( -- ) m ;\n", f"names {word} after {before}")
        for text in ("`macro: alias m", "``macro: constant m", "Forth:macro: k ( -- ) ;"):
            self.refused(text + "\n", f"names {text.split()[0].lower()}")
        self.refused(": d ( -- ) ['] macro: execute ;\n", "names macro: inside a definition")

    def test_the_parts_of_macro_are_the_text_layers_own(self):
        for word in ("macro-read", "macro-words", "macro-define", "macro-optimizer", "set-optimizer",
                     "opt:"):
            why = f"looks names up or runs text: ['{word}']"
            self.refused(f": d ( -- ) {word} ;\n", why)
            self.refused(f"get-current {word} set-current\n", why)
        self.write("src/kernel/k.fs", "")
        self.write("src/rt/m.fs", ": m ( -- entry ) macro-read ;\nrt-macro: w ( n -- m ) 1+ ;macro\n")
        self.assertEqual(self.run_check().returncode, 0)

    def test_a_lookup_in_another_spelling(self):
        for text in ("`evaluate", "``evaluate", "Forth:evaluate"):
            self.refused(f": d ( -- ) {text} ;\n", "looks names up or runs text: ['evaluate']")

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
