#!/usr/bin/env python3
"""Tests of scripts/test-classes.py (owner, 2026-11-14: unit tests on both engines, end-to-end
tests once): the table's rows and their problems; on a throw-away repository
(tests/scripts/tier_fixture.py) a classified tree passes, and a target or test file in neither
class, a stale row and a malformed table fail; the Makefile's make test-unit and make test-e2e
are the table's classes; a Forth test file run directly must end with bye."""
import importlib.util
import os
import pathlib
import sys
import tempfile
import unittest

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import tier_fixture  # noqa: E402

ROOT = tier_fixture.ROOT
spec = importlib.util.spec_from_file_location("test_classes", ROOT / "scripts/test-classes.py")
tc = importlib.util.module_from_spec(spec)
spec.loader.exec_module(tc)


class Rows(unittest.TestCase):
    def test_parse(self):
        rows, problems = tc.parse("# a comment\n\ntest-lib unit\nreference e2e   a note\n"
                                  "tests/lib/bench.fs manual by hand\n")
        self.assertEqual(problems, [])
        self.assertEqual(rows, {"test-lib": "unit", "reference": "e2e", "tests/lib/bench.fs": "manual"})
        self.assertEqual(tc.of_class(rows, "unit"), ["test-lib"])
        self.assertEqual(tc.of_class(rows, "manual"), [], "a path is no target")

    def test_malformed_rows(self):
        rows, problems = tc.parse("test-lib\ntest-core fast\ntest-cli e2e\ntest-cli unit\n")
        self.assertEqual(rows, {"test-cli": "e2e"})
        self.assertEqual(len(problems), 3)
        self.assertIn(":1: not 'NAME CLASS", problems[0])
        self.assertIn(":2: not 'NAME CLASS", problems[1])
        self.assertIn(":4: test-cli is given twice", problems[2])

    def test_rows_that_run_one_way(self):
        """Owner, 2026-12-29: every other target runs as Forth and as machine code."""
        rows, problems = tc.once_of("# x unit once: a comment\ntest-lib unit\ncheck-docs unit once: no Forth\n"
                                    "test-cli e2e it runs once: says the note\n")
        self.assertEqual((rows, problems), ({"check-docs": "once"}, []))
        for row in ("test-lib unit once:\n", "tests/lib/bench.fs manual once: by hand\n"):
            self.assertEqual(len(tc.once_of(row)[1]), 1, row)

    def test_problems(self):
        rows = {"test-lib": "unit", "reference": "e2e", "gone": "unit", "smoke": "manual",
                "tests/lib/bench.fs": "manual", "tests/lib/run.fs": "unit", "tests/lib/missing.fs": "manual"}
        leaves = ["test-lib", "reference", "test-new", "smoke"]
        reached = {"tests/lib/a.fs", "tests/lib/run.fs"}
        programs = ["tests/lib/a.fs", "tests/lib/bench.fs", "tests/lib/run.fs", "tests/lib/orphan.py"]
        found = tc.problems_of(rows, leaves, reached, programs)
        self.assertEqual(sorted(found), sorted([
            "target test-new: in no class (add a row to tests/ratchets/test-classes.ratchet)",
            "row gone: no leaf target of make check has that name",
            "row smoke: a target is unit or e2e, never manual",
            "test file tests/lib/orphan.py: in neither class: no target of make check runs it and no row "
            "of tests/ratchets/test-classes.ratchet names it",
            "row tests/lib/missing.fs: no such tracked test program",
            "row tests/lib/run.fs: a target already runs it; its class is that target's (stale row)",
        ]))

    def test_daily_rows(self):
        """A daily row names a target make daily runs and make check does not (review of
        ops-symbols B3 (c): make reference-decide-init)."""
        rows = {"reference-decide-init": "daily", "gone-nightly": "daily", "test-lib": "daily",
                "tests/lib/x.fs": "daily", "reference": "e2e"}
        daily = {"coverage-check", "parallel-init", "reference-decide-init"}
        found = tc.problems_of(rows, ["test-lib", "reference"], set(), ["tests/lib/x.fs"], daily)
        self.assertEqual(sorted(found), sorted([
            "row gone-nightly: class daily, but make daily runs no target of that name",
            "row test-lib: a target of make check is unit or e2e, never daily",
            "row tests/lib/x.fs: class daily names a target of make daily, never a test program",
            "test file tests/lib/x.fs: in neither class: no target of make check runs it and no row "
            "of tests/ratchets/test-classes.ratchet names it",
        ]))
        self.assertEqual(tc.problems_of({"reference-decide-init": "daily"}, [], set(), [], daily), [])
        self.assertEqual(tc.problems_of({"reference-decide-init": "daily"}, [], set(), []),
                         ["row reference-decide-init: class daily, but make daily runs no target of "
                          "that name"])
        self.assertEqual(tc.of_class(rows, "daily"), ["reference-decide-init", "gone-nightly", "test-lib"])

    def test_no_problems(self):
        self.assertEqual(tc.problems_of({"a": "unit", "tests/x.fs": "manual"}, ["a"], {"tests/y.fs"},
                                        ["tests/x.fs", "tests/y.fs"]), [])


class Tree(unittest.TestCase):
    """scripts/test-classes.py on a throw-away repository shaped like LeanForth's, whose Forth
    tests that a recipe runs directly end with bye."""

    RUN_DIRECTLY = ("tests/lib/a.fs", "tests/front/f.fs", "tests/core/c.fs", "tests/cli/cli.fs")

    def setUp(self):
        self.repo = tier_fixture.Repo()
        for path in self.RUN_DIRECTLY:
            self.repo.write(path, tier_fixture.FILES[path] + "bye\n")
        self.repo.commit("bye")

    def test_directly_run_test_without_bye_fails(self):
        self.repo.write("tests/core/c.fs", tier_fixture.FILES["tests/core/c.fs"])
        run = self.check()
        self.assertEqual(run.returncode, 1)
        self.assertIn("test file tests/core/c.fs: run directly by test-core but does not end with bye",
                      run.stderr)

    def tearDown(self):
        self.repo.close()

    def check(self):
        return self.repo.script("test-classes.py")

    def test_classified_tree_passes(self):
        run = self.check()
        self.assertEqual(run.returncode, 0, run.stderr)
        self.assertIn("8 unit and 3 end-to-end targets", run.stdout)

    def test_unclassified_test_file_fails(self):
        self.repo.write("tests/lib/orphan.fs", "\\ no target runs me\n")
        self.repo.commit("orphan")
        run = self.check()
        self.assertEqual(run.returncode, 1)
        self.assertIn("test file tests/lib/orphan.fs: in neither class", run.stderr)
        self.repo.write("tests/ratchets/test-classes.ratchet", tier_fixture.CLASSES + "tests/lib/orphan.fs manual by hand\n")
        self.assertEqual(self.check().returncode, 0)

    def test_unclassified_target_fails(self):
        makefile = (self.repo.path / "Makefile").read_text()
        self.repo.write("Makefile", makefile.replace("test: check-docs", "test: test-new check-docs")
                        + "test-new:\n\t$(GFORTH) tests/lib/a.fs\n")
        run = self.check()
        self.assertEqual(run.returncode, 1)
        self.assertIn("target test-new: in no class", run.stderr)

    def test_stale_and_malformed_rows_fail(self):
        self.repo.write("tests/ratchets/test-classes.ratchet", tier_fixture.CLASSES + "test-gone unit\ntest-lib\n")
        run = self.check()
        self.assertEqual(run.returncode, 1)
        self.assertIn("row test-gone: no leaf target", run.stderr)
        self.assertIn("not 'NAME CLASS", run.stderr)

    def test_missing_table_fails(self):
        self.repo.remove("tests/ratchets/test-classes.ratchet")
        run = self.check()
        self.assertEqual(run.returncode, 1)
        self.assertIn("missing", run.stderr)
        self.assertIn("target test-lib: in no class", run.stderr)

    def test_list(self):
        run = self.repo.script("test-classes.py", "--list", "e2e")
        self.assertEqual(run.stdout.split(), ["test-cli", "reference-front", "reference-core"])

    def test_makefile_reads_the_classes(self):
        run = self.repo.run("make", "-n", "--no-print-directory", "test-unit", "STUB_LOG=")
        self.assertEqual(run.returncode, 0, run.stderr)
        for name in ("tests/lib/a.fs", "tests/core/c.fs", "tests/front/f.fs"):
            self.assertIn(name, run.stdout)
        self.assertNotIn("tests/cli/cli.fs", run.stdout, "test-cli is end to end")
        run = self.repo.run("make", "-n", "--no-print-directory", "test-e2e")
        self.assertIn("tests/cli/cli.fs", run.stdout)
        self.assertNotIn("tests/lib/a.fs", run.stdout)


class Patterns(unittest.TestCase):
    """Tactic plug-in design, slice (a1): pattern rows class the targets the Makefile finds."""

    ROWS = {"test-tactic-*": "unit", "test-tactic-*-e2e": "e2e", "test-lib": "unit"}

    def test_longest_pattern_wins(self):
        self.assertEqual(tc.class_of(self.ROWS, "test-tactic-decide"), "unit")
        self.assertEqual(tc.class_of(self.ROWS, "test-tactic-decide-e2e"), "e2e")
        self.assertEqual(tc.class_of(self.ROWS, "test-lib"), "unit")
        self.assertIsNone(tc.class_of(self.ROWS, "test-other"))
        self.assertIn("test-tactic-x-e2e", tc.OfClass(self.ROWS, "e2e"))
        self.assertNotIn("test-tactic-x", tc.OfClass(self.ROWS, "e2e"))
        self.assertEqual(tc.of_class(self.ROWS, "unit"), ["test-lib"], "a pattern names no target itself")

    def test_a_pattern_may_match_nothing_and_classes_what_it_matches(self):
        self.assertEqual(tc.problems_of(self.ROWS, ["test-lib"], set(), []), [])
        self.assertEqual(tc.problems_of(self.ROWS, ["test-lib", "test-tactic-rfl", "test-tactic-rfl-e2e"], set(), []),
                         [])
        self.assertEqual(tc.problems_of({"test-tactic-*": "manual"}, ["test-tactic-rfl"], set(), []),
                         ["row test-tactic-*: a target is unit or e2e, never manual"])


class Discovery(unittest.TestCase):
    """The real Makefile finds a tactic's targets from tests/front/tactics/NAME/ (slice (a1)): in a
    copy holding the Makefile, the table and one tactic's test files, make test, test-unit and
    test-e2e name them; in the project's own tree there are none yet."""

    def test_tactic_targets_found_from_files(self):
        import shutil
        import tempfile
        top = pathlib.Path(tempfile.mkdtemp(prefix="lf-discovery-"))
        try:
            shutil.copy(ROOT / "Makefile", top / "Makefile")
            (top / "tests/front/tactics/decide").mkdir(parents=True)
            (top / tc.TABLE).parent.mkdir()
            shutil.copy(ROOT / tc.TABLE, top / tc.TABLE)
            (top / "tests/front/tactics/decide/test.fs").write_text("\\ unit\n")
            (top / "tests/front/tactics/decide/check.py").write_text("# e2e\n")
            env = tier_fixture.make_env()
            run = lambda *goals: tier_fixture.subprocess.run(  # noqa: E731
                ["make", "-n", "--no-print-directory", "-j1", *goals], cwd=top, env=env,
                capture_output=True, text=True).stdout
            self.assertIn("tests/front/tactics/decide/test.fs", run("test-tactic-decide"))
            self.assertIn("python3 tests/front/tactics/decide/check.py", run("test-tactic-decide-e2e"))
            self.assertIn("tests/front/tactics/decide/test.fs", run("test-unit"))
            self.assertNotIn("tests/front/tactics/decide/check.py", run("test-unit"))
            self.assertIn("tests/front/tactics/decide/check.py", run("test-e2e"))
            ways = run("test-both-ways")
            self.assertIn("tests/front/tactics/decide/test.fs", ways)
            self.assertIn("tests/front/tactics/decide/check.py", ways)
            self.assertNotIn("scripts/check-doc-links.py", ways, "it runs no Forth")
            both = run("test")
            self.assertIn("tests/front/tactics/decide/test.fs", both)
            self.assertIn("tests/front/tactics/decide/check.py", both)
        finally:
            shutil.rmtree(top, ignore_errors=True)

    def test_the_project_s_tactics(self):
        # Every folder of tests/front/tactics/ with a test.fs is a unit target and with a
        # check.py an end-to-end one, sorted: the list is read from the folders, so a new
        # tactic or batch folder needs no edit here (review of 2026-11-21); the tactics of
        # slice a2-iii, plan rows TB1 and S3 and TB2's first batch are among them.
        run = tier_fixture.subprocess.run(["make", "-s", "--no-print-directory", "--eval",
                                           "p: ; @echo [$(TACTIC_UNIT_TARGETS)][$(TACTIC_E2E_TARGETS)]", "p"],
                                          cwd=ROOT, env=tier_fixture.make_env(), capture_output=True, text=True)
        folders = ROOT / "tests/front/tactics"
        unit = sorted(p.parent.name for p in folders.glob("*/test.fs"))
        e2e = sorted(p.parent.name for p in folders.glob("*/check.py"))
        self.assertTrue({"apply", "assumption", "batch-a", "decide", "exfalso", "intros"} <= set(unit) & set(e2e))
        self.assertEqual(run.stdout.strip(),
                         "[" + " ".join(f"test-tactic-{n}" for n in unit) + "]["
                         + " ".join(f"test-tactic-{n}-e2e" for n in e2e) + "]")


class Bye(unittest.TestCase):
    """Re-check N8 of simp family slice 3: every Forth test file a recipe runs directly ends with
    bye, itself or through the file its last line includes."""

    def test_forth_runs(self):
        texts = {"t1": "timeout 600 /x/gforth tests/a.fs\n",
                 "t2": "/x/gforth-fast tests/b.fs -e bye\n",
                 "t3": "echo go; gforth tests/c.fs < /dev/null 2>&1 | tee log\n",
                 "t4": "python3 tests/d.py && gforth ./tests/../tests/a.fs\n",
                 "t5": "gforth src/e.fs\ngforth\n"}
        self.assertEqual(tc.forth_runs(texts), {"tests/a.fs": ["t1", "t4"], "tests/c.fs": ["t3"]})

    def test_ends_with_bye(self):
        files = {"a.fs": "1 .\nbye\n\\ a comment after it\n\n", "b.fs": ".( done) cr BYE\n",
                 "c.fs": "bye\n.( done) cr\n", "d.fs": "include ./a.fs\n", "e.fs": "require ./c.fs\n",
                 "f.fs": "require ./f.fs\n", "g.fs": "include ./missing.fs\n", "h.fs": "\\ only\n\n"}
        with tempfile.TemporaryDirectory() as folder:
            for name, text in files.items():
                pathlib.Path(folder, name).write_text(text)
            ends = {name: tc.ends_with_bye(os.path.join(folder, name)) for name in files}
        self.assertEqual(ends, {"a.fs": True, "b.fs": True, "c.fs": False, "d.fs": True, "e.fs": False,
                                "f.fs": False, "g.fs": False, "h.fs": False})

    def test_bye_problems(self):
        runs = {"tests/x.fs": ["t2", "t1"], "tests/y.fs": ["t3"]}
        found = tc.bye_problems(runs, ends=lambda path: path == "tests/y.fs")
        self.assertEqual(len(found), 1)
        self.assertIn("test file tests/x.fs: run directly by t1, t2 but does not end with bye", found[0])
        self.assertEqual(tc.bye_problems(runs, ends=lambda path: True), [])

    def test_the_project_s_tactic_tests(self):
        tests = sorted((ROOT / "tests/front/tactics").glob("*/test.fs"))
        self.assertTrue(tests)
        self.assertEqual([str(p) for p in tests if not tc.ends_with_bye(str(p))], [])


class RealTree(unittest.TestCase):
    """The project's own table (read only): the e2e targets of make test are those the
    owner's decision names, and every unit target of make test runs on Gforth."""

    def test_real_table(self):
        rows, problems = tc.read(str(ROOT / tc.TABLE))
        self.assertEqual(problems, [])
        e2e = tc.of_class(rows, "e2e")
        for name in ("test-cli-1", "test-cli-4", "test-cli-engines", "test-front-e2e", "reference",
                     "reference-compact-init", "test-program-verify-command"):
            self.assertIn(name, e2e)
        for name in ("test-cli-forth", "test-front", "test-core", "test-lib", "smoke", "test-tiers"):
            self.assertEqual(rows[name], "unit", name)

    def test_the_tests_of_proofs_run_both_ways(self):
        once = tc.once(str(ROOT / tc.TABLE))
        for name in ("test-core", "test-lib", "test-cli-1", "test-olean", "test-elab-final-verdicts", "reference-compact-init",
                     "test-tactic-omega-e2e"):
            self.assertIsNone(tc.class_of(once, name), name)
        self.assertEqual(tc.class_of(once, "test-elab-1"), "once", "it runs each file both ways itself")


if __name__ == "__main__":
    unittest.main()
