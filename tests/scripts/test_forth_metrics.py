#!/usr/bin/env python3
"""Tests of scripts/forth-metrics.py's tokenizer (make check-forth-quality;
review statement-cd 8): the word after [char] or CHAR, and the reservations
of lfa-natural! and lfa-naturals and a converter row's texts (form:), are text, never a comment, a string or a
definition start; comments and strings are still removed; and a definition's
counts see the words after [char] \\ on its line."""
import importlib.util
import pathlib
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[2]
spec = importlib.util.spec_from_file_location("fm", ROOT / "scripts/forth-metrics.py")
fm = importlib.util.module_from_spec(spec)
spec.loader.exec_module(fm)


def words(text):
    return [t for _, t in fm.tokens(text)]


def plain(word):
    return fm.PLAIN + word


class Locals(unittest.TestCase):
    def of(self, text):
        return fm.analyse_text(text)[0][0]

    def forms(self, body):
        return self.of(f": w {body} ;\n")["ruled out"]

    def test_which_words_have_locals(self):
        for body, has in (("{: a :}  1 a +", True), ("{ a }  1 a +", True), ("locals| a |  1 a +", True), ("dup +", False),
                          ("( {: a :} ) dup", False), ("postpone {: postpone :}", False), ("[char] { emit", False)):
            with self.subTest(body=body):
                self.assertEqual(self.of(f": w {body} ;\n")["locals"], has)

    def test_forms_ruled_out(self):
        for body, forms in (
                ("{: a b :}  b a", []),
                ("{: a b :}  a b", [fm.AT_ONCE]),
                ("{: a b -- c :}  a b", [fm.AT_ONCE]),
                ("{: a | b :}  a to b b", [fm.AT_ONCE]),                     # only a comes from the stack
                ("{: | b :}  b", []),
                ("{: a b :}  a 1 b", []),
                ("{: a :}  1 a + {: b :}  2 b +", [fm.SECOND]),
                ("[: {: a :}  1 a + ;] [: {: b :}  2 b + ;]", []),           # two quotations are two words
                ("if {: a :}  1 a + then", [fm.INSIDE]),
                ("if 1 else 2 then {: a :}  1 a +", []),
                ("begin dup while {: a :}  1 a + repeat", [fm.INSIDE]),
                ("0 ?do {: a :}  1 a + loop", [fm.INSIDE]),
                (">r {: a :}  1 a + r>", [fm.AFTER_R]),
                (">r r> {: a :}  1 a +", [])):
            with self.subTest(body=body):
                self.assertEqual(self.forms(body), forms)

    def test_the_reason(self):
        for text, has in (("\\ locals: yes\n: w {: a :}  1 a + ;", False), ("\\ The locals: a b c\n: w {: a :}  1 a + ;", False),
                          (": w ( locals: a call to C ) {: a :}  1 a + ;", True), (": w ( locals: C ) {: a :}  1 a + ;", False),
                          ("\\ locals: the\n\\ formula uses both\n: w {: a :}  1 a + ;", True),
                          (": w \\ locals: a call to C\n  {: a :}  1 a + ;", True), ("\\ locals: a call to C\n\\ more\n: w {: a :}  1 a + ;", True),
                          ("\\ locals: another word's\n: v ;\n: w {: a :}  1 a + ;", False), ("\\ locals:\n: w {: a :}  1 a + ;", False),
                          ("\\ locals: too far\n\n: w {: a :}  1 a + ;", False), (": w {: a :}  1 a + ;", False)):
            with self.subTest(text=text):
                self.assertEqual(bool(fm.analyse_text(text + "\n")[0][-1]["reason"]), has)


class Tokens(unittest.TestCase):
    def test_comments_and_strings_removed(self):
        self.assertEqual(words('a ( x -- y ) b s" c d" e \\ f g'), ["a", "(comment)", "b", 's"', "e"])
        self.assertEqual(words('.( a b) c'), [".(", "c"])

    def test_char_backslash_is_no_comment(self):
        self.assertEqual(words(": w [char] \\ = r> ;"), [":", "w", "[char]", plain("\\"), "=", "r>", ";"])
        self.assertEqual(words("char ( emit"), ["char", plain("("), "emit"])

    def test_char_in_definition_compiled(self):
        # CHAR in a colon definition is compiled: it reads at run time.
        self.assertEqual(words(": w char ; x"), [":", "w", "char", ";", "x"])

    def test_reservations(self):
        self.assertEqual(words("' w lfa-natural! : x"), ["'", "w", "lfa-natural!", plain(":"), "x"])
        self.assertEqual(words('lfa-naturals + \\ ( : s"\nx'),
                         ["lfa-naturals", plain("+"), plain("\\"), plain("("), plain(":"), plain('s"'), "x"])

    def test_converter_row(self):
        self.assertEqual(words("form: K 1 3/0 :\nx"), ["form:", plain("k"), plain("1"), plain("3/0"), plain(":"), "x"])

    def test_parsing_word_compiled(self):
        self.assertEqual(words(": r lfa-naturals ; : s ;"), [":", "r", "lfa-naturals", ";", ":", "s", ";"])


class Analyse(unittest.TestCase):
    def run_on(self, text, tmp="metrics-probe.fs"):
        path = pathlib.Path(self.tmp) / tmp
        path.write_text(text, encoding="utf-8")
        return fm.analyse(path)

    def setUp(self):
        import tempfile
        self.dir = tempfile.TemporaryDirectory()
        self.tmp = self.dir.name

    def tearDown(self):
        self.dir.cleanup()

    def test_rstack_after_char_backslash_counted(self):
        defs, stats = self.run_on(": w ( c -- ) >r [char] \\ = r@ r> 2drop ;\n")
        self.assertEqual([d["name"] for d in defs], ["w"])
        self.assertEqual(defs[0]["rstack"], 3)

    def test_a_macro_is_a_definition(self):
        defs, _ = self.run_on("macro: w ( x -- y ) \\ ; no end\n  rot rot ;macro\n: real ( -- ) ;\n")
        self.assertEqual([(d["name"], d["lines"], d["words"], d["shuffles"], d["comment"]) for d in defs],
                         [("w", 2, 2, 2, True), ("real", 1, 0, 0, True)])

    def test_the_definition_after_a_macro_is_seen(self):
        path = pathlib.Path(self.tmp) / "after.fs"
        path.write_text("macro: w ( -- ) ;macro\n: next ( -- ) ;\nmacro: v ( -- ) ;macro\nvariable cell-of\n")
        defs, stats = fm.analyse(path, frozenset(), frozenset({"macro:", "variable"}))
        self.assertEqual([d["name"] for d in defs], ["w", "next", "v"])
        self.assertEqual(stats["globals"], 1)

    def test_the_definition_of_macro_names_no_word(self):
        path = pathlib.Path(self.tmp) / "macro.fs"
        path.write_text(": macro: ( -- ) read ;\n: table ( -- ) create ;\nmacro: w ( -- ) table ;macro\n")
        self.assertEqual(fm.definers([path]), {"table", "w"})

    def test_reserved_colon_starts_no_definition(self):
        defs, _ = self.run_on("' x lfa-natural! :\nlfa-naturals + :\n: real ( -- ) ;\n")
        self.assertEqual([d["name"] for d in defs], ["real"])

    def test_row_colon_starts_no_definition(self):
        defs, _ = self.run_on("form: K 0- 1 3/0 :\n: real ( -- ) ;\n")
        self.assertEqual([d["name"] for d in defs], ["real"])


if __name__ == "__main__":
    unittest.main()
