#!/usr/bin/env python3
"""Unit tests of scripts/kernel_calls.py's comparison (no Lean, no Gforth): equal lines, a listed
difference, an unlisted one, a listed one LeanForth no longer gives or that is no difference any
more (stale), and the case lines of a run's output."""
import importlib.util
import pathlib
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[2]
SPEC = importlib.util.spec_from_file_location("kernel_calls", ROOT / "scripts/kernel_calls.py")
kernel_calls = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(kernel_calls)
WANT = ["a: accepted", "b: refused declTypeMismatch", "c: accepted"]


class Judge(unittest.TestCase):
    def test_equal_lines_pass(self):
        self.assertEqual(kernel_calls.judge(WANT, WANT, {}), (3, 0, []))

    def test_a_listed_difference_passes(self):
        ours = ["a: accepted", "b: refused other: x", "c: accepted"]
        self.assertEqual(kernel_calls.judge(WANT, ours, {"b": "refused other: x"}), (2, 1, []))

    def test_an_unlisted_difference_fails(self):
        ours = ["a: accepted", "b: accepted", "c: accepted"]
        same, known, problems = kernel_calls.judge(WANT, ours, {})
        self.assertEqual((same, known, len(problems)), (2, 0, 1))
        self.assertIn("b: Lean", problems[0])

    def test_a_listed_line_not_given_fails(self):
        ours = ["a: accepted", "b: refused other: y", "c: accepted"]
        self.assertEqual(len(kernel_calls.judge(WANT, ours, {"b": "refused other: x"})[2]), 1)

    def test_a_stale_entry_fails(self):
        self.assertEqual(len(kernel_calls.judge(WANT, WANT, {"b": "refused declTypeMismatch"})[2]), 1)

    def test_case_lines_skip_the_result_and_run_messages(self):
        text = 'a: accepted\nb: refused other: m: n\n"done"\nleanforth run: note: x\n'
        self.assertEqual(kernel_calls.case_lines(text), ["a: accepted", "b: refused other: m: n"])


if __name__ == "__main__":
    unittest.main()
