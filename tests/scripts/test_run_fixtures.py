#!/usr/bin/env python3
"""Unit tests of tests/il/run-fixtures.py's listed differences (no Lean, no Gforth): a case file
without a differences file, the entries of one (comments and blank lines skipped, a malformed line
refused), a run giving the listed output, one agreeing with Lean (a stale entry), one giving another
output or exit status, and run_case's dispatch to a listed case."""
import importlib.util
import pathlib
import subprocess
import tempfile
import unittest
from unittest import mock

ROOT = pathlib.Path(__file__).resolve().parents[2]
SPEC = importlib.util.spec_from_file_location("run_fixtures", ROOT / "tests/il/run-fixtures.py")
run_fixtures = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(run_fixtures)
CASE = (["frontendImports", "35"], ["init"], 'ok\n"ok"', None, None)
LISTED = {"frontendImports 35": 'refused\n"failed"'}


def ran(stdout, code=0):
    return subprocess.CompletedProcess([], code, stdout=stdout, stderr="")


class Differences(unittest.TestCase):
    def test_no_file_lists_nothing(self):
        with tempfile.TemporaryDirectory() as d:
            self.assertEqual(run_fixtures.differences(pathlib.Path(d) / "x.expected"), {})

    def test_entries_are_read(self):
        with tempfile.TemporaryDirectory() as d:
            (pathlib.Path(d) / "x.differences").write_text(
                '# a comment\n\nfrontendImports 35\t"refused\\n\\"failed\\""\twhy\n', encoding="utf-8")
            self.assertEqual(run_fixtures.differences(pathlib.Path(d) / "x.expected"), LISTED)

    def test_a_line_without_its_reason_is_refused(self):
        with tempfile.TemporaryDirectory() as d:
            (pathlib.Path(d) / "x.differences").write_text('frontend 1\t"x"\n', encoding="utf-8")
            with self.assertRaises(ValueError):
                run_fixtures.differences(pathlib.Path(d) / "x.expected")


class ListedKind(unittest.TestCase):
    def test_the_listed_output_is_a_listed_difference(self):
        self.assertEqual(run_fixtures.listed_kind(CASE, ran('refused\n"failed"\n'), LISTED), ("listed", None))

    def test_an_output_equal_to_leans_is_a_stale_entry(self):
        kind, text = run_fixtures.listed_kind(CASE, ran('ok\n"ok"'), LISTED)
        self.assertEqual(kind, "agrees, but listed as a difference")
        self.assertIn("remove its differences entry", text)

    def test_another_output_fails(self):
        kind, text = run_fixtures.listed_kind(CASE, ran("other"), LISTED)
        self.assertEqual(kind, "not the listed difference")
        self.assertIn("got 'other'", text)

    def test_the_listed_output_with_another_status_fails(self):
        kind, _ = run_fixtures.listed_kind(CASE, ran('refused\n"failed"', 5), LISTED)
        self.assertEqual(kind, "not the listed difference")

    def test_leans_output_with_another_status_fails(self):
        kind, _ = run_fixtures.listed_kind(CASE, ran('ok\n"ok"', 5), LISTED)
        self.assertEqual(kind, "not the listed difference")


class RunCase(unittest.TestCase):
    def test_a_listed_case_is_judged_by_its_entry(self):
        with mock.patch.object(run_fixtures.subprocess, "run", return_value=ran('refused\n"failed"')):
            self.assertEqual(run_fixtures.run_case(CASE, pathlib.Path("/s"), None, LISTED), ("listed", None))

    def test_an_unlisted_case_still_compares_with_lean(self):
        with mock.patch.object(run_fixtures.subprocess, "run", return_value=ran('refused\n"failed"')):
            kind, _ = run_fixtures.run_case(CASE, pathlib.Path("/s"), None, {})
        self.assertEqual(kind, "a different value")


if __name__ == "__main__":
    unittest.main()
