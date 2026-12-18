#!/usr/bin/env python3
"""Unit tests of tests/convert/check_convert_init.py's classifier and readers (no Lean, no Gforth):
the converted file's units, convert's messages and stops, the class of each outcome, the ranking."""
import pathlib
import sys
import unittest

ROOT = pathlib.Path(__file__).resolve().parent.parent.parent
sys.path.insert(0, str(ROOT / "tests/convert"))
import check_convert_init as c  # noqa: E402

LF = """\\ not converted: Nat.bad: an option (Lean.Parser.Command.protected) at 5:0
namespace Nat
theorem foo
  Nat explicit: n
:= by
  by-simp
end foo
end Nat
namespace A
namespace B
theorem bar.baz
:= by
  by-rfl
end bar.baz
end B
end A
theorem top
:= by
  by-rfl
end top
\\ Lean's attributes, not written: simp
protected theorem Nat.prot
:= by
  by-rfl
end Nat.prot
"""
ERR = ("not converted: Nat.bad: an option (Lean.Parser.Command.protected) at 5:0\n"
       "not converted: Lean.f: a name that is no local and no constant (identifier xs) at 9:3\n"
       "not converted: Ordering.«forall»: a name in guillemets (identifier «forall») at 12:20\n"
       "not converted: instance: an instance declaration (Lean.Parser.Command.declaration) at 30:0\n")


class Units(unittest.TestCase):
    def test_full_names(self):
        self.assertEqual(sorted(c.converted_units(LF)), ["A.B.bar.baz", "Nat.foo", "Nat.prot", "top"])

    def test_rename_keeps_body_changes_ends(self):
        text = c.converted_units(LF)["Nat.foo"]
        self.assertEqual(c.renamed(text, "hand_c7").splitlines(),
                         ["theorem hand_c7", "  Nat explicit: n", ":= by", "  by-simp", "end hand_c7"])

    def test_rename_drops_protected(self):
        text = c.converted_units(LF)["Nat.prot"]
        self.assertEqual(c.renamed(text, "hand_c8").splitlines(),
                         ["theorem hand_c8", ":= by", "  by-rfl", "end hand_c8"])

    def test_unit_unclosed_is_not_a_unit(self):
        self.assertEqual(c.converted_units("theorem t\n:= by\n  by-rfl\n"), {})

    def test_not_converted_lines(self):
        self.assertEqual(c.not_converted(ERR), {
            "Nat.bad": "an option (Lean.Parser.Command.protected)",
            "Lean.f": "a name that is no local and no constant (identifier xs)",
            "Ordering.forall": "a name in guillemets (identifier «forall»)",
            "instance@30": "an instance declaration (Lean.Parser.Command.declaration)"})


class ConvertSide(unittest.TestCase):
    def result(self, name, line=1, code=2, err=ERR, units=None, text=""):
        return c.convert_result(name, line, code, err, units or {}, text)

    def test_unnamed_instance_by_its_line(self):
        self.assertEqual(self.result("Int8.instFoo", line=30),
                         ("X", "an instance declaration (Lean.Parser.Command.declaration)"))
        self.assertEqual(self.result("Int8.instFoo", line=31)[0], "X")
        self.assertIn("no result", self.result("Int8.instFoo", line=31)[1])

    def test_converted(self):
        self.assertEqual(self.result("a", units={"a": "T"}), ("ok", "T"))

    def test_message_names_the_form(self):
        self.assertEqual(self.result("Nat.bad"), ("X", "an option (Lean.Parser.Command.protected)"))

    def test_identifier_left_out_of_the_cause(self):
        self.assertEqual(self.result("Lean.f"), ("X", c.NO_NAME))

    def test_stop_covers_later_theorems_only(self):
        text = "error 30:0 stopped: unsupported: the file declares syntax\n"
        self.assertEqual(self.result("later", line=40, text=text),
                         ("X", "file stopped: unsupported: the file declares syntax"))
        self.assertEqual(self.result("earlier", line=10, text=text),
                         ("X", "no result: neither text nor message"))

    def test_exit_4_keeps_the_per_theorem_results(self):
        self.assertEqual(self.result("Nat.bad", code=4), ("X", "an option (Lean.Parser.Command.protected)"))
        self.assertEqual(self.result("a", code=4, units={"a": "T"}), ("ok", "T"))

    def test_parse_error_near_the_theorem_is_its_cause(self):
        text = "error 12:5 unexpected token\nerror 400:1 expected term\n"
        self.assertEqual(self.result("a", line=10, code=4, text=text), ("X", "parse error: unexpected token"))
        self.assertEqual(self.result("a", line=200, code=4, text=text),
                         ("X", "no result: neither text nor message"))

    def test_no_result_names_the_command_kind(self):
        self.assertEqual(self.result("a", line=3, err="", text="")[1], "no result: neither text nor message")
        self.assertEqual(c.convert_result("a", 3, 2, "", {}, "", "instance")[1],
                         "no result: neither text nor message (instance)")

    def test_declaration_kind(self):
        src = ["", "@[simp] instance foo : Bar := by", "  skip", "theorem t : True := trivial"]
        self.assertEqual(c.declaration_kind(src, 2), "instance")
        self.assertEqual(c.declaration_kind(["x y z"], 1), "?")

    def test_crash_and_timeout_are_E(self):
        for code in (3, 5, -9, 1):
            self.assertEqual(self.result("a", code=code)[0], "E")


class CheckSide(unittest.TestCase):
    def test_stopped_unsupported_is_U(self):
        self.assertEqual(c.classify((99, 3, True), "not supported yet: simp", None, None),
                         ("U", "error 99: not supported yet: simp"))

    def test_position_left_out_of_the_cause(self):
        self.assertEqual(c.classify((99, 3, True), "not supported yet; see line:col 20:12", None, None)[1],
                         "error 99: not supported yet")

    def test_stopped_definite_is_R(self):
        self.assertEqual(c.classify((89, 3, False), "unsolved goals", None, None),
                         ("R", "error 89: unsolved goals"))

    def test_accepted_equal_is_K(self):
        self.assertEqual(c.classify(None, "", "hand_c1: accepted; axioms: none", "k"), ("K", ""))

    def test_accepted_different_is_D(self):
        self.assertEqual(c.classify(None, "", "hand_c1: accepted; axioms: none", "other term"),
                         ("D", "other term"))

    def test_unsupported_and_unknown_verdicts_are_U(self):
        for word in ("unsupported", "unknown"):
            self.assertEqual(c.classify(None, "", f"hand_c1: {word} (why)", None)[0], "U")

    def test_rejected_verdict_is_R(self):
        self.assertEqual(c.classify(None, "", "hand_c1: rejected at 3", None)[0], "R")

    def test_no_verdict_is_E(self):
        self.assertEqual(c.classify(None, "", None, None), ("E", "no verdict from check"))

    def test_judge_without_lean_row_is_E(self):
        self.assertEqual(c.judge("hand_c1", ("ran", "hand_c1: accepted", ("accepted", "t", "v", {})), {})[0], "E")

    def test_judge_failed_batch_is_E(self):
        self.assertEqual(c.judge("hand_c1", ("failed", "boom", None), {}), ("E", "boom"))


class LeanRuns(unittest.TestCase):
    """The readers of pinned Lean's terms, its re-runs and its declaration places, and the
    second look at a D or R (class S)."""
    DUMP = ("== Nat.foo Init.Data.Nat.Basic Nat.foo\n"
            "Nat.foo type T\nNat.foo value V Nat.foo._simp_1\n"
            "Nat.foo._simp_1 type HT\nNat.foo._simp_1 value HV\n"
            "== Nat.gone Init.Data.Nat.Basic Nat.gone\nNat.gone type X\n")

    def test_init_rows_by_name_and_module(self):
        rows = c.init_rows(self.DUMP, {("Nat.foo", "Init.Data.Nat.Basic"): "hand_c1"})
        self.assertEqual(rows["hand_c1"]["type"], "T")
        self.assertEqual(rows["hand_c1"]["term"], "V THEOREM._simp_1")
        self.assertEqual(rows["hand_c1"]["helper_decls"], [{"type": "HT", "value": "HV",
                                                            "name": "THEOREM._simp_1"}])
        self.assertNotIn("hand_c2", rows)

    def test_proof_helpers_renamed(self):
        """omega's helper (THM._proof_1_1) is named after the alias, as simp's are."""
        dump = ("== Nat.foo Init.Data.Nat.Basic Nat.foo\nNat.foo type T\n"
                "Nat.foo value Nat.foo._proof_1_1 Nat.foo2._x\n"
                "Nat.foo._proof_1_1 type HT\nNat.foo._proof_1_1 value HV\n")
        rows = c.init_rows(dump, {("Nat.foo", "Init.Data.Nat.Basic"): "hand_c1"})
        self.assertEqual(rows["hand_c1"]["term"], "THEOREM._proof_1_1 Nat.foo2._x")
        self.assertEqual(rows["hand_c1"]["helper_decls"][0]["name"], "THEOREM._proof_1_1")

    def test_rerun_rows_terms_and_errors(self):
        out = ("== hand_c1 Nat.foo\nNat.foo type T\nNat.foo value V\n"
               "== hand_c2 error unsolved goals\n== hand_c3 missing\n")
        rows, errors = c.rerun_rows(out)
        self.assertEqual(rows["hand_c1"]["term"], "V")
        self.assertEqual(errors, {"hand_c2": "error unsolved goals", "hand_c3": "missing"})

    ENTRY = ("accepted", "T", "V", {})

    def test_as_lean_on_init(self):
        row = {"closed": True, "type": "T", "term": "V"}
        ran = ("ran", "hand_c1: accepted", self.ENTRY)
        self.assertEqual(c.as_lean_on_init("hand_c1", ("D", "other term"), ran, row, None)[0], "S")
        other = dict(row, term="W")
        self.assertEqual(c.as_lean_on_init("hand_c1", ("D", "other term"), ran, other, None),
                         ("D", "other term"))
        self.assertEqual(c.as_lean_on_init("hand_c1", ("R", "error 89: No goals to be solved"), ran,
                                           None, "error No goals to be solved")[0], "S")
        self.assertEqual(c.as_lean_on_init("hand_c1", ("R", "error 89: unsolved goals"), ran, None,
                                           "error type mismatch")[0], "R")
        self.assertEqual(c.as_lean_on_init("hand_c1", ("R", "x"), ran, None, "missing")[0], "R")

    def test_as_before(self):
        rows = {"hand_c1": {"closed": True, "type": "T", "term": "V"}}
        ran = ("ran", "hand_c1: accepted; axioms: none", self.ENTRY)
        self.assertEqual(c.as_before("hand_c1", ("D", "other term"), ran, rows)[0], "S")
        self.assertEqual(c.as_before("hand_c1", ("D", "other term"), None, rows), ("D", "other term"))
        wrong = ("ran", "hand_c1: accepted; axioms: none", ("accepted", "T", "W", {}))
        self.assertEqual(c.as_before("hand_c1", ("D", "other term"), wrong, rows), ("D", "other term"))
        self.assertEqual(c.as_before("hand_c1", ("R", "e"), ("failed", "boom", None), rows), ("R", "e"))

    PLACES = ("M 0 Init.Prelude\nM 1 Init.Core\nM 2 Init.Data\nM 3 Init.Other\n"
              "I 1 0\nI 2 1\n"
              "T Nat.t Init.Data 2 50 Nat.t\n"
              'N ["Nat","t"] 2 50\nN ["Nat","above"] 2 10\nN ["Nat","below"] 2 60\n'
              'N ["Nat","core"] 1 900\nN ["Nat","prelude"] 0 5\nN ["Nat","other"] 3 1\n'
              'N ["Nat","eq_1"] 2 -1\nN ["Nat","gone"] -1 -1\nT broken\n')

    def test_before_rows_and_imports(self):
        imports, theorems, places = c.before_rows(self.PLACES)
        self.assertEqual(theorems[("Nat.t", "Init.Data")], (2, 50, "Nat.t"))
        self.assertEqual(places['["Nat","core"]'], (1, 900))
        self.assertEqual(c.imported(imports, 2), {0, 1})
        self.assertEqual(c.imported(imports, 0), set())

    def test_hidden_keeps_only_what_came_before(self):
        imports, theorems, places = c.before_rows(self.PLACES)
        origins = {n: f'["Nat","{n[4:]}"]' for n in ("Nat.t", "Nat.above", "Nat.below", "Nat.core",
                                                      "Nat.prelude", "Nat.other", "Nat.eq_1",
                                                      "Nat.gone", "Nat.unasked")}
        self.assertEqual(c.hidden(theorems[("Nat.t", "Init.Data")], imports, places, origins),
                         ["Nat.below", "Nat.eq_1", "Nat.gone", "Nat.other", "Nat.t", "Nat.unasked"])

    def test_simp_origins(self):
        import tempfile
        with tempfile.TemporaryDirectory() as d:
            data = pathlib.Path(d) / "data.ndjson"
            data.write_text('{"elab_data":{}}\n{"simp_lemma":{"origin":["_private","A",0,"f"]}}\n'
                            '{"tag":{"name":["g"]}}\n')
            self.assertEqual(c.simp_origins(data), {"_private.A.0.f": '["_private","A",0,"f"]'})


class Ranking(unittest.TestCase):
    def test_ranked_by_count_then_cause_with_three_examples(self):
        pairs = [("b", "n1"), ("a", "n2"), ("b", "n3"), ("b", "n4"), ("b", "n5"), ("a", "n6")]
        self.assertEqual(c.ranked(pairs), [("b", 4, ["n1", "n3", "n4"]), ("a", 2, ["n2", "n6"])])

    def test_table_top(self):
        rows = [("x", 2, ["a"]), ("y", 1, ["b"])]
        self.assertEqual(len(c.table("T", rows, 1)), 2)
        self.assertEqual(len(c.table("T", rows)), 3)


if __name__ == "__main__":
    unittest.main()
