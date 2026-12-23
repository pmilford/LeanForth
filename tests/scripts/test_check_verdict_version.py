#!/usr/bin/env python3
"""Tests of scripts/check-verdict-version.py on small temporary repositories: a commit of a branch that changes code
the checker loads needs the verdict version raised or a line that says why not, in its own message or a later one's;
comments, other files and the base's own commits do not."""
import os
import pathlib
import subprocess
import sys
import tempfile
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[2]
CHECK = ROOT / "scripts/check-verdict-version.py"
NUMBER = "src/kernel/verdict-version.fs"
KEPT = "Verdict version kept"
WHY = "cannot change a verdict, only the text of a diagnostic"
FILES = {"src/load/checker.fs": "require ../kernel/rule.fs\nrequire ../kernel/verdict-version.fs\n",
         "src/kernel/rule.fs": "[undefined] helper [if] require ../lib/helper.fs [then]\n: rule ( -- n ) 1 ;\n",
         "src/lib/helper.fs": ": helper ( -- ) ;\n", "src/cli/report.fs": ": report ( -- ) ;\n",
         NUMBER: "9 constant lf-verdict-version\n"}


class Check(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = pathlib.Path(self.tmp.name)
        self.git("init", "-q", "-b", "main")
        for name, text in FILES.items():
            self.write(name, text)
        self.commit("start")
        self.git("checkout", "-q", "-b", "work")

    def git(self, *args):
        env = dict({k: v for k, v in os.environ.items() if not k.startswith("GIT_")}, GIT_CONFIG_GLOBAL=os.devnull,
                   GIT_CONFIG_SYSTEM=os.devnull, GIT_AUTHOR_NAME="t", GIT_AUTHOR_EMAIL="t@t", GIT_COMMITTER_NAME="t",
                   GIT_COMMITTER_EMAIL="t@t")
        return subprocess.run(["git", *args], cwd=self.root, env=env, check=True, capture_output=True,
                              text=True).stdout.strip()

    def write(self, name, text):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)

    def commit(self, message):
        self.git("add", "-A")
        self.git("commit", "-q", "--allow-empty", "-m", message)
        return self.git("rev-parse", "--short", "HEAD")

    def change(self, message="a change", name="src/kernel/rule.fs", text=": rule ( -- n ) 2 ;\n"):
        self.write(name, text)
        return self.commit(message)

    def check(self, base="main"):
        done = subprocess.run([sys.executable, str(CHECK), "--base", base], cwd=self.root, capture_output=True, text=True)
        self.assertNotIn("Traceback", done.stderr)
        return done.returncode, done.stdout + done.stderr

    def test_a_change_without_a_word_is_refused(self):
        commit = self.change()
        status, out = self.check()
        self.assertEqual(status, 1)
        self.assertIn(f"{commit} a change: src/kernel/rule.fs\n", out)
        self.assertIn("1 commit(s) change the checker's code", out)

    def test_a_library_file_below_the_checker_counts(self):
        self.change(name="src/lib/helper.fs", text=": helper ( -- ) 1 drop ;\n")
        self.assertEqual(self.check()[0], 1)

    def test_a_file_taken_from_the_checker_counts(self):
        self.write("src/load/checker.fs", "require ../kernel/verdict-version.fs\n")
        self.change(f"unload\n\n{KEPT}: {WHY}", text="")
        self.change(text=": rule ( -- n ) 3 ;\n")
        self.assertEqual(self.check()[0], 1)

    def test_what_does_not_count(self):
        self.assertEqual(self.check(), (0, ""))
        self.change(name="src/cli/report.fs", text=": report ( -- ) 1 drop ;\n")
        self.change(text="\\ A comment.\n" + FILES["src/kernel/rule.fs"].replace("-- n", "-- one"))
        self.assertEqual(self.check(), (0, ""))

    def test_code_behind_a_comment_mark_in_a_literal_counts(self):
        for before, after in (("[char] \\ 1 ;", "[char] \\ 2 ;"), ('s" ( a)" ;', 's" ( b)" ;'), ('s" \\ " 1 ;', 's" \\ " 2 ;')):
            with self.subTest(before=before):
                self.change(f"before\n\n{KEPT}: {WHY}", text=f": rule ( -- n ) {before}\n")
                commit = self.change(text=f": rule ( -- n ) {after}\n")
                self.assertIn(commit, self.check()[1])

    def test_the_number_raised(self):
        self.change()
        self.change("raise", NUMBER, "10 constant lf-verdict-version\n")
        self.assertEqual(self.check(), (0, "verdict version: raised, 9 to 10\n"))
        # Main went to 10 as well, for another change: the branch must go to 11.
        self.git("checkout", "-q", "main")
        self.change("raise", NUMBER, "10 constant lf-verdict-version\n")
        self.git("checkout", "-q", "work")
        self.assertEqual(self.check()[0], 1)

    def test_a_number_below_the_base_or_none(self):
        self.change("lower", NUMBER, "8 constant lf-verdict-version\n")
        self.assertEqual(self.check(), (1, "verdict version: 8 is below main's 9\n"))
        self.change("none", NUMBER, "")
        self.assertEqual(self.check(), (1, f"verdict version: no number in HEAD:{NUMBER}\n"))

    def test_an_unknown_base_is_refused(self):
        self.assertEqual(self.check("no-such-branch")[0], 1)

    def test_a_reason_in_the_commit_itself(self):
        for reason in (WHY, "compared, Init and the arena, every stored field the same", "older files refused, the "
                       "tier format went to 2"):
            with self.subTest(reason=reason):
                self.change(f"a change\n\nText.\n{KEPT}: {reason}\n\nSigned-off-by: t", text=f": rule {len(reason)} ;\n")
                self.assertEqual(self.check(), (0, ""))

    def test_a_bare_or_wrong_reason_is_refused(self):
        for reason in ("fine", "cannot change a verdict", "cannot change a verdict, no", "a verdict stays as it was"):
            with self.subTest(reason=reason):
                commit = self.change(f"a change\n\n{KEPT}: {reason}", text=f": rule {len(reason)} ;\n")
                self.assertIn(commit, self.check()[1])

    def test_reasons_in_a_later_commit(self):
        """One line for each commit, with no empty line between them and a reason over two lines."""
        first, second = self.change(text=": rule 1 ;\n"), self.change(text=": rule 2 ;\n")
        third = self.change(text=": rule 3 ;\n")
        self.commit(f"reasons\n\n{KEPT} for {first}: cannot change a verdict,\nonly the text of a diagnostic\n"
                    f"{KEPT} for {second}: {WHY}\nCo-Authored-By: t <t@t>")
        status, out = self.check()
        self.assertEqual((status, first in out, second in out, third in out), (1, False, False, True), out)
        self.commit(f"the last\n\n{KEPT} for {third}: {WHY}")
        self.assertEqual(self.check(), (0, ""))

    def test_a_reason_for_no_commit_covers_none(self):
        commit = self.change()
        self.commit(f"reasons\n\n{KEPT} for 0123456789: {WHY}\n\n{KEPT}: {WHY}")
        self.assertIn(commit, self.check()[1])


if __name__ == "__main__":
    unittest.main()
