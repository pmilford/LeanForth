#!/usr/bin/env python3
"""Tests of scripts/check-forth-quality.py (make check-forth-quality): the ratchet flags growth in any counted
signal, a new file gets the strict allowance, the forms of locals that the style guide rules out fail unless recorded, the
message names the words, the review log's ranges are parsed, and a check of today's tree holds."""
import contextlib
import copy
import importlib.util
import io
import json
import pathlib
import subprocess
import tempfile
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[2]
spec = importlib.util.spec_from_file_location("cfq", ROOT / "scripts/check-forth-quality.py")
cfq = importlib.util.module_from_spec(spec)
spec.loader.exec_module(cfq)

FILE = {"words": 100, "long words": 2, "shuffles": 10, "rstack": 40, "globals": 1, "long lines": 0,
        "over 25 tokens": 3, "tokens beyond 25": 20, "locals": 4, "locals without a reason": 2}


class Ratchet(unittest.TestCase):
    def run_with(self, now, base):
        saved = cfq.counts, cfq.BASELINE.read_text
        cfq.counts = lambda: now
        try:
            import json
            original = cfq.json.loads
            cfq.json.loads = lambda _text: base
            try:
                return cfq.ratchet()
            finally:
                cfq.json.loads = original
        finally:
            cfq.counts = saved[0]

    def test_equal_counts_pass(self):
        self.assertEqual(self.run_with({"src/a.fs": dict(FILE)}, {"src/a.fs": dict(FILE)}), [])

    def test_each_signal_growing_fails(self):
        for key in ("long words", "shuffles", "rstack", "globals", "long lines", "over 25 tokens", "tokens beyond 25", "locals",
                    "locals without a reason"):
            grown = dict(FILE, **{key: FILE[key] + 1})
            problems = self.run_with({"src/a.fs": grown}, {"src/a.fs": dict(FILE)})
            self.assertEqual(len(problems), 1, key)
            self.assertIn(key, problems[0])

    def test_shrinking_passes(self):
        smaller = dict(FILE, shuffles=3, rstack=10)
        self.assertEqual(self.run_with({"src/a.fs": smaller}, {"src/a.fs": dict(FILE)}), [])

    def test_new_file_strict_allowance(self):
        clean = {"words": 20, "long words": 0, "shuffles": 3, "rstack": 10, "globals": 0, "long lines": 0,
                 "over 25 tokens": 0, "tokens beyond 25": 0, "locals": 2, "locals without a reason": 0}
        self.assertEqual(self.run_with({"src/new.fs": clean}, {}), [])
        for key, value in (("long words", 1), ("shuffles", 4), ("rstack", 11), ("globals", 1), ("long lines", 1),
                           ("over 25 tokens", 1), ("tokens beyond 25", 1), ("locals without a reason", 1)):
            problems = self.run_with({"src/new.fs": dict(clean, **{key: value})}, {})
            self.assertEqual(len(problems), 1, key)


    def test_a_count_that_no_record_names_is_a_new_files(self):
        recorded = {"over 25 tokens": 3, "tokens beyond 25": 20, "locals": 4, "locals without a reason": 2}
        self.assertEqual(self.run_with({"src/a.fs": dict(FILE, **{"long words": 0, "globals": 0})}, {"src/a.fs": recorded}), [])
        self.assertEqual(self.run_with({"src/a.fs": dict(FILE, globals=0)}, {"src/a.fs": recorded}), ["src/a.fs: long words 2 > 0"])


class Source(unittest.TestCase):
    """The whole check on a tree of its own, with git: what it finds in Forth text and what it says."""
    OLD = ": old-one {: a b -- :}  a b ;\n"                                 # recorded: pushed back at once, no reason

    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.root = pathlib.Path(folder.name)
        self.saved = cfq.ROOT, cfq.BASELINE
        self.addCleanup(self.restore)
        cfq.ROOT = self.root
        cfq.BASELINE = self.root / "baseline"
        self.write("src/a.fs", self.OLD)
        cfq.BASELINE.write_text(json.dumps(cfq.counts()))
        for args in (["init", "-q", "-b", "main"], ["add", "."], ["-c", "user.name=t", "-c", "user.email=t@t", "commit", "-qm", "start"]):
            subprocess.run(["git", *args], cwd=self.root, check=True, capture_output=True)

    def restore(self):
        cfq.ROOT, cfq.BASELINE = self.saved

    def write(self, name, text):
        (self.root / name).parent.mkdir(parents=True, exist_ok=True)
        (self.root / name).write_text(text)

    def found(self, name, text):
        self.write(name, text)
        return [problem[1:3] for problem in cfq.grown()]

    def test_the_recorded_word_passes_and_the_same_form_in_another_fails(self):
        self.assertEqual(cfq.grown(), [])
        # Two more counts grow with it: words with locals, and words without a reason.
        new = ": new-one {: c d -- :}  c d ;\n"
        self.assertIn(("locals pushed back in the same order at once", "new-one"), self.found("src/a.fs", self.OLD + new))
        self.assertEqual(self.found("src/a.fs", new.replace("new-one", "old-one")), [], "the record names words, not texts")

    def test_the_same_word_twice(self):
        self.assertIn(("locals pushed back in the same order at once", "old-one"), self.found("src/a.fs", self.OLD * 2))

    def test_each_form_ruled_out(self):
        reason = "\\ locals: three inputs, each used twice\n"
        for body, kind in (("{: a :}  1 a + a * {: b :}  2 b * b +", "a second list of locals"), ("if {: a :}  1 a + a * then", "a list inside IF or a loop"),
                           ("1 2 + 3 + >r {: a :}  1 a + a * r> +", "a list after >R"), ("{: a b -- :}  a b +", "locals pushed back in the same order at once")):
            with self.subTest(kind=kind):
                # Seven plain words beside it: a new file may have half a return-stack operation a word.
                self.assertEqual(self.found("src/b.fs", f"{reason}: w {body} ;\n" + ": v 1 ;\n" * 7), [(kind, "w")])
        self.assertEqual(self.found("src/b.fs", f"{reason}: w {{: a b c :}}  b a * c b * + a c * + ;\n"), [])

    def test_kernel_and_core_have_no_locals(self):
        text = "\\ locals: both inputs, twice each\n: w {: a b :}  b a * b + ;\n"
        for name in ("src/kernel/k.fs", "src/core/c.fs"):
            with self.subTest(name=name):
                self.assertEqual(self.found(name, text), [("locals in src/kernel or src/core", "w")])
                self.write(name, "")

    def test_a_word_of_26_tokens_and_one_without_a_reason(self):
        self.assertEqual(self.found("src/b.fs", ": w " + "1 + " * 12 + "1 ;\n"), [])
        self.assertEqual(self.found("src/b.fs", ": w " + "1 + " * 13 + ";\n"), [("over 25 tokens", None), ("tokens beyond 25", None)])
        self.assertEqual(self.found("src/b.fs", ": w {: a b :}  b a * b + ;\n"), [("locals without a reason", None)])

    def test_the_message_names_the_new_words_and_the_advice(self):
        self.write("src/a.fs", self.OLD + ": new-one {: c d -- :}  d c * d + ;\n")
        text = "\n".join(cfq.explained(cfq.grown(), "main"))
        self.assertIn("src/a.fs:2 new-one: locals, 10 tokens, no `\\ locals: REASON`", text)
        self.assertIn("section 4: first try without locals", text)
        self.assertNotIn("old-one", text)

    def test_an_update_drops_the_words_ruled_out_and_adds_none(self):
        base = json.loads(cfq.BASELINE.read_text())
        self.write("src/a.fs", ": new-one {: c d -- :}  c d ;\n")
        table, left = cfq.updated(cfq.counts(), base)
        self.assertEqual(left, ["src/a.fs: new-one: locals pushed back in the same order at once"])
        self.assertNotIn("ruled out", table["src/a.fs"])
        self.write("src/a.fs", self.OLD)
        table, left = cfq.updated(cfq.counts(), copy.deepcopy(base))
        self.assertEqual((table, left), (base, []))

    def test_the_command_fails_and_says_why(self):
        self.write("src/a.fs", self.OLD + ": new-one {: c d -- :}  c d ;\n")
        self.assertEqual(self.check(), 1, self.said)
        self.assertIn("new-one: locals pushed back in the same order at once", self.said)


    def check(self, base="main"):
        """main's status, and in self.said what it says; the rows of LOG.md are no part of it here."""
        saved, cfq.unreviewed, cfq.LOG = (cfq.unreviewed, cfq.LOG), lambda: [], self.root / "LOG.md"
        cfq.LOG.write_text("")
        out = io.StringIO()
        try:
            with contextlib.redirect_stdout(out):
                code = cfq.main(["--warn", "--base", base])
        finally:
            cfq.unreviewed, cfq.LOG = saved
        self.said = out.getvalue()
        return code

    def git(self, *args):
        subprocess.run(["git", "-c", "user.name=t", "-c", "user.email=t@t", *args], cwd=self.root, check=True, capture_output=True)

    def raised(self, text):
        """The status of the check on a branch whose src/a.fs is TEXT and whose baseline was brought up to it."""
        self.git("checkout", "-qb", "work")
        self.write("src/a.fs", text)
        cfq.BASELINE.write_text(json.dumps(cfq.updated(cfq.counts(), json.loads(cfq.BASELINE.read_text()))[0]))
        return self.check()

    LONG = ": long-one " + "1 + " * 15 + ";\n"

    def test_a_raised_number_needs_a_new_review_line_with_the_file_and_the_word(self):
        old, new = (f"{cfq.REVIEWS}/2026-01-0{k}.md" for k in (1, 2))
        self.write(old, "Ratchet, accepted: `src/a.fs`: `long-one`: of then\n")
        self.git("add", ".")
        self.git("commit", "-qm", "a review of then")
        self.assertEqual(self.raised(self.OLD + self.LONG), 1, "the line of a page that main has is no yes to this branch")
        self.assertIn("no new review page accepts `src/a.fs`, `long-one`", self.said)
        for line, code in (("The word `long-one` in `src/a.fs` is too long.", 1), ("Ratchet, accepted: `src/a.fs`: why", 1),
                           ("Ratchet, accepted: `src/b.fs`: `long-one`: why", 1), ("Ratchet, accepted: `src/a.fs`: `long-one`: why", 0),
                           ("- Ratchet, accepted: `src/a.fs`: `w`, `long-one`: why", 0)):
            with self.subTest(line=line):
                self.write(new, f"# A review\n{line}\n")
                self.assertEqual(self.check(), code, self.said)
        self.git("add", ".")
        self.git("commit", "-qm", "work")
        self.assertEqual(self.check(), 0, self.said)
        self.assertNotIn("NOT COMPARED", self.said)
        self.git("reset", "-q", "--soft", "main")
        self.git("reset", "-q")
        (self.root / new).unlink()
        self.write(old, "Ratchet, accepted: `src/a.fs`: `long-one`: of then\nAnother line.\n")
        self.assertEqual(self.check(), 1, "the page is extended, its accepting line is an old one")
        self.write(old, "Ratchet, accepted: `src/a.fs`: `long-one`: of then\nRatchet, accepted: `src/a.fs`: `long-one`: why\n")
        self.assertEqual(self.check(), 0, self.said)
        self.git("add", ".")
        self.git("commit", "-qm", "all of it")
        self.assertEqual(self.check(), 0, self.said)

    def test_a_merge_base_older_than_the_rule_is_not_compared_and_that_is_said(self):
        base = json.loads(cfq.BASELINE.read_text())
        cfq.BASELINE.write_text(json.dumps({"src/a.fs": {k: v for k, v in base["src/a.fs"].items() if "tokens" not in k}}))
        self.git("commit", "-qam", "an older check")
        self.assertEqual(self.raised(self.OLD + self.LONG), 0)
        self.assertRegex(self.said, r"(?m)^NOT COMPARED, because the merge base with main \([0-9a-f]{9}\) is older than the rule")

    def test_no_merge_base_is_an_error(self):
        for base in ("mian", ""):
            with self.subTest(base=base):
                self.assertEqual(self.check(base), 1)
                self.assertIn(f"there is no merge base of `{base}` and HEAD", self.said)

    def test_a_merge_base_that_is_head_is_said(self):
        self.assertEqual(self.check(), 0)
        self.assertIn("NOT COMPARED, because the merge base with main is HEAD itself", self.said)

    def test_a_form_ruled_out_written_in_by_hand_is_refused(self):
        self.write(f"{cfq.REVIEWS}/2026-01-02.md", "Ratchet, accepted: `src/a.fs`: `new-one`: why\n")
        self.raised(self.OLD + ": new-one {: c d -- :}  c d ;\n")
        table = cfq.counts()
        self.assertEqual(table["src/a.fs"]["ruled out"]["locals pushed back in the same order at once"], ["new-one", "old-one"])
        cfq.BASELINE.write_text(json.dumps(table))
        self.assertEqual(self.check(), 1)
        self.assertIn("new-one: locals pushed back in the same order at once (in the baseline, but not in the merge base's", self.said)

    def test_a_long_word_may_not_grow(self):
        self.write("src/a.fs", self.OLD + self.LONG)
        cfq.BASELINE.write_text(json.dumps(cfq.counts()))
        self.assertEqual(self.found("src/a.fs", self.OLD + self.LONG.replace(" ;", " 1 + ;")), [("tokens beyond 25", None)])
        self.assertIn("long-one: 32 tokens", "\n".join(cfq.explained(cfq.grown(), "main")))
        self.assertEqual(self.found("src/a.fs", self.OLD + self.LONG.replace("1 + 1 + ;", "1 + ;")), [])


class LogRanges(unittest.TestCase):
    def test_range_pattern(self):
        row = "| 2026-11-12 | `390197d..af64e27` | scope | reviewer | report | 0 | 0 |"
        self.assertEqual(cfq.RANGE.findall(row), [("390197d", "af64e27")])
        self.assertEqual(cfq.RANGE.findall("no range `abc..def` here"), [])


class LibraryProposals(unittest.TestCase):
    def row(self, date, findings, open_="0"):
        return f"| {date} | `aaaaaaa..bbbbbbb` | scope | reviewer | report | {findings} | {open_} |"

    def test_uncited_proposal_fails(self):
        row = self.row("2026-11-13", "0 blocking; propose a new lib/ file for sorting")
        self.assertEqual(len(cfq.uncited_proposals(row)), 1)

    def test_cited_proposal_passes(self):
        for cite in ("plan 9.4.8a", "FE1i-4", "slice S2", "row 9.4.8"):
            row = self.row("2026-11-13", f"a new library word, {cite}")
            self.assertEqual(cfq.uncited_proposals(row), [], cite)

    def test_open_column_counts(self):
        row = self.row("2026-11-14", "0 blocking", "extract the library from x.fs")
        self.assertEqual(len(cfq.uncited_proposals(row)), 1)

    def test_older_rows_and_other_text_are_ignored(self):
        old = self.row("2026-11-12", "new lib/ file proposed")
        plain = self.row("2026-11-13", "0 blocking; 2 low", "0")
        self.assertEqual(cfq.uncited_proposals(old + "\n" + plain + "\nnot a row"), [])

    def test_todays_log_holds(self):
        self.assertEqual(cfq.uncited_proposals(cfq.LOG.read_text(encoding="utf-8")), [])


class Tree(unittest.TestCase):
    def test_todays_tree_holds_its_baseline(self):
        self.assertEqual(cfq.ratchet(), [])


if __name__ == "__main__":
    unittest.main()
