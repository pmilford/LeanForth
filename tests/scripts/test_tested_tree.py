#!/usr/bin/env python3
"""Tests of scripts/tested-tree.py and scripts/push.sh's choices (plan 9.4.6), on throw-away
repositories with stub toolchains (tests/scripts/tier_fixture.py) and a temporary records
folder (LF_TESTED_DIR): a pass recorded and reused; a failed run, a dirty worktree and a
tree changed during the run record nothing; another Gforth, Lean or weaker cache mode
misses; what make check and make coverage-check stand for; the tier runner reusing,
reducing and running; the daily full run; push.sh's dry run, its refusals, a push to a
fake remote and its record of what ran and what was reused, its choice of JOBS. PerTarget:
a target's pass reused while the files it reads are unchanged (owner, 2026-11-17), and never
when a file it loads through two requires, a data or golden file it reads, its Makefile rule,
an exported variable or the engine changed, or when what it reads cannot be known.
DataOutsideGit: a recorded run without the seeds or Mathlib fails."""
import argparse
import json
import os
import pathlib
import re
import resource
import shutil
import subprocess
import sys
import unittest

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import tier_fixture  # noqa: E402

ROOT = tier_fixture.ROOT
TODAY = tier_fixture.TODAY


class Base(unittest.TestCase):
    def setUp(self):
        self.repo = tier_fixture.Repo()

    def tearDown(self):
        self.repo.close()

    def records_tool(self, *args, **extra):
        return self.repo.script("tested-tree.py", *args, **extra)

    def records(self):
        folder = self.repo.records
        return [json.loads(p.read_text()) for p in sorted(folder.glob("*.json"))] if folder.exists() else []

    def assertRan(self, run, code=0):
        self.assertEqual(run.returncode, code, run.stdout + run.stderr)
        return run.stdout


class NoCrashDumps(Base):
    """What a run starts has a core limit of 1 byte (scripts/core_limit.py), whatever this test's own is."""
    SHOW = "grep 'Max core file size' /proc/self/limits"
    ONE = r"Max core file size +1 +1 "

    def setUp(self):
        super().setUp()
        resource.setrlimit(resource.RLIMIT_CORE, (0, resource.getrlimit(resource.RLIMIT_CORE)[1]))

    def test_a_recorded_run(self):
        makefile = self.repo.path / "Makefile"
        makefile.write_text(makefile.read_text() + f"limits:\n\t@{self.SHOW}\n.PHONY: limits\n")
        self.repo.commit("limits")
        self.assertRegex(self.assertRan(self.records_tool("record", "--", "make", "limits")), self.ONE)

    def test_make_alone(self):
        run = subprocess.run(["make", "-s", f"--eval=core-limit: ; @{self.SHOW}", "core-limit"], cwd=tier_fixture.ROOT,
                             capture_output=True, text=True, timeout=60)
        self.assertRegex(self.assertRan(run), self.ONE)

    def test_pre_tier(self):
        """Every check it starts, python3 and make being stubs that note their limit."""
        stubs = self.repo.path / "stubs"
        stubs.mkdir()
        for name in ("python3", "make"):
            (stubs / name).write_text(f"#!/bin/sh\n{self.SHOW} >> {stubs}/seen\necho other words\n"
                                      "case $* in *forth-quality*) echo 'NOT COMPARED, because of a stub';; esac\n")
            (stubs / name).chmod(0o755)
        run = subprocess.run(["bash", str(tier_fixture.ROOT / "scripts/pre-tier.sh")], cwd=self.repo.path, timeout=60,
                             capture_output=True, text=True, env={**os.environ, "PATH": f"{stubs}:{os.environ['PATH']}"})
        self.assertRegex(run.stdout, r"(?m)^ok    forth quality.*\n +NOT COMPARED, because of a stub$", "a check that compared nothing says so")
        self.assertNotIn("        other words", run.stdout)
        seen = (stubs / "seen").read_text().splitlines()
        self.assertGreater(len(seen), 20)
        for line in seen:
            self.assertRegex(line, self.ONE)


class Records(Base):
    def test_record_then_lookup_and_once_reuse(self):
        self.assertRan(self.records_tool("record", "--", "make", "test-lib", "JOBS=2"))
        [record] = self.records()
        self.assertEqual(record["tree"], self.repo.git("rev-parse", "HEAD^{tree}"))
        self.assertEqual(record["commit"], self.repo.git("rev-parse", "HEAD"))
        self.assertEqual((record["suite"], record["exit"], record["gforth"], record["lean_cache"]),
                         ("test-lib", 0, "gforth 1.0.2 stub", "1"))
        self.assertEqual(record["lean"], "Lean (version 4.35.0, stub)")
        self.assertEqual(record["date"], f"{TODAY} 12:00:00")
        self.assertEqual(record["command"], "make test-lib JOBS=2")
        self.assertEqual(record["covers"], ["test-lib"])
        self.assertEqual(self.repo.logged(), ["gforth10 tests/lib/a.fs"])
        self.assertIn("covered by", self.assertRan(self.records_tool("lookup", "--", "make", "test-lib")))
        out = self.assertRan(self.records_tool("once", "--", "make", "test-lib", "JOBS=8"))
        self.assertIn("already passed: ", out)
        self.assertNotIn("changes since", out)
        self.assertEqual(len(self.repo.logged()), 1, "once ran the suite again")
        self.assertIn("test-lib", self.assertRan(self.records_tool("list")))

    def test_once_runs_when_missing(self):
        self.assertRan(self.records_tool("once", "--", "make", "test-lib"))
        self.assertEqual(len(self.records()), 1)
        self.assertEqual(len(self.repo.logged()), 1)

    def test_failed_run_writes_nothing(self):
        run = self.records_tool("record", "--", "make", "test-lib", STUB_FAIL_ON="tests/lib")
        self.assertNotEqual(run.returncode, 0)
        self.assertIn("nothing recorded", run.stdout)
        self.assertEqual(self.records(), [])
        self.assertEqual(self.assertRan(self.records_tool("lookup", "--", "make", "test-lib"), 1).count("not covered"), 1)

    def test_dirty_worktree_refused_before_running(self):
        self.repo.write("./docs/A.md", "# dirty\n")
        run = self.records_tool("record", "--", "make", "test-lib")
        self.assertEqual(run.returncode, 3, run.stderr)
        self.assertIn("differs from HEAD's tree", run.stderr)
        self.assertEqual((self.records(), self.repo.logged()), ([], []))

    def test_new_file_where_the_suites_look_refused(self):
        self.repo.write("tests/lib/new.fs", "\\ new\n")
        self.assertEqual(self.records_tool("once", "--", "make", "test-lib").returncode, 3)
        self.repo.remove("tests/lib/new.fs")
        self.repo.write("scratch/notes.txt", "elsewhere\n")
        self.assertRan(self.records_tool("once", "--", "make", "test-lib"))

    def test_tree_changed_during_the_run(self):
        run = self.records_tool("record", "--", "make", "sneaky")
        self.assertEqual(run.returncode, 3, run.stdout + run.stderr)
        self.assertIn("the tree changed during the run", run.stderr)
        self.assertEqual(self.records(), [])

    def test_same_tree_hits_full_change_misses_what_it_reaches(self):
        self.assertRan(self.records_tool("record", "--", "make", "test-lib", "test-core"))
        self.repo.commit("an empty commit keeps the tree")
        self.assertIn("(make test-lib test-core)", self.assertRan(self.records_tool("lookup", "--", "make", "test-lib")))
        self.repo.write("src/lib/used.fs", ": used 2 ;\n")
        self.repo.commit("a change src/main.fs loads: the full tier")
        self.assertRan(self.records_tool("lookup", "--", "make", "test-core"), 1)
        self.assertIn("inputs unchanged", self.assertRan(self.records_tool("lookup", "--", "make", "test-lib")),
                      "test-lib reads nothing of src/main.fs's")

    def test_earlier_commit_stands_for_what_the_change_cannot_reach(self):
        self.assertRan(self.records_tool("record", "--", "make", "check"))
        self.repo.write("./docs/A.md", "# a documentation commit\n")
        self.repo.commit("docs")
        out = self.assertRan(self.records_tool("lookup", "--", "make", "test-lib", "reference-core"))
        self.assertIn("changes since are tier docs", out)
        self.assertIn("not covered on this tree: check-docs",
                      self.assertRan(self.records_tool("lookup", "--", "make", "check"), 1))
        # once runs only what the change reaches, then the whole of make check is covered.
        out = self.assertRan(self.records_tool("once", "--", "make", "check"))
        self.assertIn("running make check-docs", out)
        self.assertEqual(self.repo.logged()[-1], "check-docs")
        self.assertRan(self.records_tool("lookup", "--", "make", "check"))

    def test_earlier_commit_and_a_library_change(self):
        self.assertRan(self.records_tool("record", "--", "make", "coverage-check"))
        self.assertRan(self.records_tool("record", "--", "make", "mutants"))
        self.repo.write("src/lib/free.fs", ": free-word 9 ;\n")
        self.repo.commit("library")
        missing = self.assertRan(self.records_tool("lookup", "--", "make", "coverage-check"), 1)
        self.assertIn("coverage", missing, "a library change reaches the coverage ratchet")
        self.assertRan(self.records_tool("lookup", "--", "make", "test-core"))
        self.assertRan(self.records_tool("lookup", "--", "make", "test-lib"), 1)
        self.assertRan(self.records_tool("lookup", "--", "make", "mutants", "FAULTS=core-one"))
        self.assertRan(self.records_tool("lookup", "--", "make", "mutants", "FAULTS=free-one"), 1)

    def test_record_of_another_branch_is_not_used(self):
        self.repo.git("checkout", "-q", "-b", "other")
        self.repo.write("./docs/A.md", "# other branch\n")
        self.repo.commit("other")
        self.assertRan(self.records_tool("record", "--", "make", "test-lib"))
        self.repo.git("checkout", "-q", "main")
        self.repo.write("README.md", "# main moves on\n")
        self.repo.commit("main")
        self.assertRan(self.records_tool("lookup", "--", "make", "test-lib"), 1)

    def test_toolchain_change_misses(self):
        self.assertRan(self.records_tool("record", "--", "make", "reference-core"))
        self.assertRan(self.records_tool("lookup", "--", "make", "reference-core"))
        self.assertRan(self.records_tool("lookup", "--", "make", "reference-core", STUB_GFORTH_VERSION="gforth 1.0.1"), 1)
        self.assertRan(self.records_tool("lookup", "--", "make", "reference-core",
                                   STUB_LEAN_VERSION="Lean (version 4.36.0)"), 1)
        gforth073 = str(self.repo.path / ".tools/gforth073")
        self.assertRan(self.records_tool("lookup", "--", "make", "reference-core", f"GFORTH={gforth073}"), 1)

    def test_cache_modes(self):
        self.assertRan(self.records_tool("record", "--", "make", "reference-core", "LEAN_CACHE=1"))
        self.assertRan(self.records_tool("lookup", "--", "make", "reference-core", "LEAN_CACHE=0"), 1)
        self.assertRan(self.records_tool("record", "--", "make", "reference-core", "LEAN_CACHE=0"))
        self.assertRan(self.records_tool("lookup", "--", "make", "reference-core", "LEAN_CACHE=0"))
        self.assertRan(self.records_tool("lookup", "--", "make", "reference-core", "LEAN_CACHE=1"))
        self.assertRan(self.records_tool("lookup", "--", "make", "reference-core", "LEAN_CACHE=verify"), 1)

    def test_make_test_targets_run_no_lean(self):
        self.assertRan(self.records_tool("record", "--", "make", "test-lib", "LEAN_CACHE=1"))
        self.assertRan(self.records_tool("lookup", "--", "make", "test-lib", "LEAN_CACHE=0"))

    def test_check_stands_for_its_parts(self):
        self.assertRan(self.records_tool("record", "--", "make", "check"))
        for goals in (["test-lib"], ["check-rest"], ["test"], ["test-front", "reference-front"]):
            self.assertRan(self.records_tool("lookup", "--", "make", *goals))
        self.assertRan(self.records_tool("lookup", "--", "make", "coverage-check"), 1)

    def test_coverage_check_stands_for_make_test_but_the_engine_targets(self):
        self.assertRan(self.records_tool("record", "--", "make", "coverage-check"))
        self.assertRan(self.records_tool("lookup", "--", "make", "test-lib", "test-core"))
        self.assertRan(self.records_tool("lookup", "--", "make", "test-cli"), 1)
        self.assertRan(self.records_tool("lookup", "--", "make", "test"), 1)
        self.assertRan(self.records_tool("lookup", "--", "make", "coverage-focus", "COVERAGE_FILES=src/lib/free.fs",
                                   "COVERAGE_TARGETS=test-lib"))
        self.assertRan(self.records_tool("lookup", "--", "make", "check-rest"), 1)

    def test_faults(self):
        self.assertRan(self.records_tool("record", "--", "make", "mutants", "FAULTS=free-one,core-one"))
        self.assertRan(self.records_tool("lookup", "--", "make", "mutants", "FAULTS=core-one"))
        self.assertRan(self.records_tool("lookup", "--", "make", "mutants", "FAULTS=alone-one"), 1)
        self.assertRan(self.records_tool("lookup", "--", "make", "mutants"), 1)

    def test_other_variables_stand_only_for_themselves(self):
        self.assertRan(self.records_tool("record", "--", "make", "test-lib", "EXPORT=x.ndjson"))
        self.assertRan(self.records_tool("lookup", "--", "make", "test-lib"), 1)
        self.assertRan(self.records_tool("lookup", "--", "make", "test-lib", "EXPORT=x.ndjson"))

    def test_usage_errors(self):
        for argv in (["make", "-k", "test-lib"], ["make", "-n", "test-lib"], ["make", "-i", "check"],
                     ["bash", "-c", "true"], ["make", "JOBS=2"], []):
            with self.subTest(argv=argv):
                self.assertEqual(self.records_tool("record", "--", *argv).returncode, 2)
        self.assertEqual(self.records(), [])

    def test_missing_gforth_refused(self):
        run = self.records_tool("record", "--", "make", "test-lib", "GFORTH=/no/such/gforth")
        self.assertEqual(run.returncode, 3)
        self.assertIn("cannot read the version", run.stderr)


class Tier(Base):
    def tier(self, *extra, **env):
        return self.records_tool("tier", "--base", "base", "--no-progress", "--jobs", "2", *extra, **env)

    def test_runs_then_reuses(self):
        self.repo.write("./docs/A.md", "# docs\n")
        self.repo.commit("docs")
        out = self.assertRan(self.tier("--dry-run"))
        self.assertIn("targets would run: make check-docs JOBS=2 LEAN_CACHE=1", out)
        self.assertEqual((self.records(), self.repo.logged()), ([], []))
        out = self.assertRan(self.tier())
        self.assertIn("targets ran: exit 0", out)
        self.assertIn("not run (tier docs does not reach them): test, testfast, check-rest", out)
        self.assertIn("not run in a tier (make daily runs them): make coverage-check of every file, "
                      "make test-unit on Gforth 0.7.3, make parallel-init, make reference-decide-init, "
                      "make reference-simp-init, make reference-eqn-moves, make reference-hand-init, "
                      "make reference-parse-init, make reference-convert-init, make reference-omega-init, "
                      "make reference-mathlib-imports", out)
        self.assertEqual(self.repo.logged(), ["check-docs"])
        out = self.assertRan(self.tier())
        self.assertIn("targets reused: ", out)
        self.assertEqual(self.repo.logged(), ["check-docs"])

    def test_toolchain_without_tools_folder(self):
        """A worktree has no .tools (2026-11-18): every suite names the toolchain as absolute
        paths, from --gforth/--lean, else LEANFORTH_TOOLS; gforth-fast is the one beside."""
        elsewhere = self.repo.path.parent / "tools-elsewhere"
        os.rename(self.repo.path / ".tools", elsewhere)
        self.repo.write("Makefile", self.repo.path.joinpath("Makefile").read_text() + "\n")
        self.repo.commit("Makefile")
        out = self.assertRan(self.tier("--dry-run", LEANFORTH_TOOLS=str(elsewhere), LF_GFORTH_FAST=""))
        lean = f"LEAN={elsewhere}/elan/toolchains/leanprover--lean4---v4.35.0/bin/lean"
        self.assertIn(f"test would run: make test JOBS=2 LEAN_CACHE=1 GFORTH={elsewhere}/gforth-1.0.2/bin/gforth {lean}",
                      out)
        self.assertIn(f"testfast would run: make test-unit JOBS=2 LEAN_CACHE=1 "
                      f"GFORTH={elsewhere}/gforth-1.0.2/bin/gforth-fast {lean}", out)
        given = elsewhere / "gforth-1.0.2/bin/gforth"
        out = self.assertRan(self.tier("--dry-run", "--gforth", str(given), "--lean", "lean-stub-on-path",
                                       LF_GFORTH_FAST=""))
        self.assertIn(f"make test JOBS=2 LEAN_CACHE=1 GFORTH={given} LEAN=lean-stub-on-path", out)
        self.assertIn(f"GFORTH={elsewhere}/gforth-1.0.2/bin/gforth-fast", out)

    def test_library_tier_runs_each_suite(self):
        self.repo.write("src/lib/free.fs", ": free-word 1 ;\n")
        self.repo.commit("library")
        summary = self.repo.path.parent / "summary.txt"
        self.assertRan(self.tier("--summary", str(summary)))
        log = self.repo.logged()
        base = self.repo.git("rev-parse", "base")
        self.assertEqual(log[0], f"gforth10 cover-changed {base}", "the branch coverage check runs first")
        self.assertFalse([e for e in log if "coverage-focus" in e or "coverage-check" in e],
                         "no tier runs the whole-suite ratchet (owner, 2026-11-19)")
        self.assertNotIn("gforth073 tests/lib/a.fs", log)
        self.assertIn("gforthfast tests/lib/a.fs", log)
        self.assertIn("gforth10 mutants free-one,alone-one", log)
        self.assertIn("gforth10 tests/lib/a.fs", log, "the unit tests run plain on Gforth 1.0")
        self.assertIn("check-portable-forth", log)
        line = summary.read_text()
        self.assertIn("tier library of base...HEAD", line)
        self.assertIn("cover-changed ran: exit 0", line)
        self.assertEqual(len(line.splitlines()), 1)

    def test_branch_coverage_check_is_recorded_and_reused(self):
        """make cover-changed's record stands for its merge base: on the same tree, and across a
        documentation commit; never across a source or test change, or another merge base."""
        self.repo.write("src/lib/free.fs", ": free-word 1 ;\n")
        self.repo.commit("library")
        base = self.repo.git("rev-parse", "base")
        out = self.assertRan(self.tier("--dry-run"))
        self.assertIn(f"suite cover-changed: make cover-changed BASE='{base}'", out)
        self.assertIn(f"cover-changed would run: make cover-changed BASE={base} JOBS=2 LEAN_CACHE=1", out)
        self.assertNotIn("coverage-focus", out)
        self.assertRan(self.tier())
        self.assertEqual(self.ran_checks(), 1)
        [record] = [r for r in self.records() if r["suite"] == "cover-changed"]
        self.assertEqual(record["covers"], [f"coverage-changed:{base}"])
        self.assertEqual(record["inputs"], {}, "no digest stands for it: only a tree or a docs change")
        self.assertIn("cover-changed reused", self.assertRan(self.tier()))
        # A symbolic BASE stands for its merge base with HEAD: the tag's is the record's, HEAD's not.
        self.assertRan(self.records_tool("lookup", "--", "make", "cover-changed", "BASE=base"))
        self.assertRan(self.records_tool("lookup", "--", "make", "cover-changed", "BASE=HEAD"), 1)
        self.assertRan(self.records_tool("lookup", "--", "make", "cover-changed", "BASE=base", "EXTRA=1"), 1)
        self.repo.write("./docs/A.md", "# the review log\n")
        self.repo.commit("docs")
        out = self.assertRan(self.tier())
        self.assertIn("cover-changed reused", out)
        self.assertIn("changes since are tier docs", out)
        self.assertEqual(self.ran_checks(), 1)
        self.repo.write("tests/lib/a.fs", "require ../../src/lib/free.fs\n\\ a test changed\n")
        self.repo.commit("a test")
        self.assertIn("cover-changed ran: exit 0", self.assertRan(self.tier()))
        self.assertEqual(self.ran_checks(), 2, "a test change can change what the check finds")
        self.repo.write("src/lib/free.fs", ": free-word 2 ;\n")
        self.repo.commit("library again")
        self.assertIn("cover-changed ran: exit 0", self.assertRan(self.tier()))
        self.assertEqual(self.ran_checks(), 3)

    def test_branch_coverage_failure_fails_the_tier(self):
        self.repo.write("src/lib/free.fs", ": free-word 1 ;\n")
        self.repo.commit("library")
        out = self.assertRan(self.tier(STUB_FAIL_ON="cover-changed"), 1)
        self.assertIn("cover-changed ran: exit 2", out)
        self.assertFalse([r for r in self.records() if r["suite"] == "cover-changed"])

    def test_no_branch_coverage_check_without_a_source_change(self):
        self.repo.write("tests/lib/a.fs", "require ../../src/lib/free.fs\n\\ more\n")
        self.repo.commit("a test")
        out = self.assertRan(self.tier("--dry-run"))
        self.assertNotIn("cover-changed would run", out)
        self.assertIn("branch coverage check (make cover-changed): not needed, no Forth file of src/ added or "
                      "modified", out)

    def ran_checks(self):
        return len([e for e in self.repo.logged() if e.startswith("gforth10 cover-changed")])

    def test_no_tier_runs_073(self):
        # Owner, 2026-11-17: Gforth 0.7.3 runs only in make daily and make tag-check; --with-073
        # is accepted and ignored.
        self.repo.write("src/lib/free.fs", ": free-word 1 ;\n")
        self.repo.commit("library")
        out = self.assertRan(self.tier())
        self.assertIn("gforthfast tests/lib/a.fs", self.repo.logged(), "gforth-fast runs on a branch")
        out += self.assertRan(self.tier("--with-073", "--dry-run"))
        self.assertIn("--with-073 is ignored", out)
        self.assertNotIn("073 ran", out)
        self.assertNotIn("073 would run", out)
        self.assertNotIn("gforth073", " ".join(self.repo.logged()))

    def test_partly_covered_suite_runs_the_rest(self):
        self.repo.write("tests/lib/a.fs", "require ../../src/lib/free.fs\n\\ more\n")
        self.repo.commit("a test")
        self.assertRan(self.records_tool("record", "--", "make", "mutants", "FAULTS=free-one"))
        out = self.assertRan(self.tier())
        self.assertIn("faults reused", out)

    def test_failure_fails_the_tier_and_records_nothing_for_it(self):
        self.repo.write("tests/lib/a.fs", "require ../../src/lib/free.fs\n\\ more\n")
        self.repo.commit("a test")
        out = self.assertRan(self.tier(STUB_FAIL_ON="mutants"), 1)
        self.assertIn("faults ran: exit 2", out)
        self.assertFalse(any(r["suite"] == "mutants" for r in self.records()))

    def test_dirty_tree_refused(self):
        self.repo.write("./docs/A.md", "# dirty\n")
        self.assertEqual(self.tier().returncode, 3)

    def daily(self, *suites):
        for argv in suites:
            self.assertRan(self.records_tool("record", "--", "make", *argv))

    def code(self):
        return str(self.repo.path / "tests/support/gforth-native.sh")

    def test_machine_code_has_records_of_its_own(self):
        """A pass as Forth on gforth-fast is none on machine code, and a change of what makes the machine code voids
        those on machine code alone."""
        lib = ("make", "test-lib", f"GFORTH={self.code()}")
        self.assertRan(self.records_tool("record", "--", "make", "test-lib", f"GFORTH={self.fast()}"))
        self.assertRan(self.records_tool("lookup", "--", *lib), 1)
        self.assertRan(self.records_tool("record", "--", *lib))
        self.assertIn("(machine code)", self.records()[-1]["gforth"] + self.records()[0]["gforth"])
        self.assertRan(self.records_tool("lookup", "--", *lib))
        self.repo.write("./docs/A.md", "# docs\n")
        self.repo.commit("docs")
        self.assertRan(self.records_tool("lookup", "--", *lib))
        for name in ("src/lib/native/asm.fs", "src/load/elab-native.fs", "tests/support/all-native.fs"):
            self.repo.write(name, "\\ changed\n")
            self.repo.commit(name)
            self.assertRan(self.records_tool("lookup", "--", *lib), 1)
            self.assertRan(self.records_tool("lookup", "--", "make", "test-lib", f"GFORTH={self.fast()}"))
            self.assertRan(self.records_tool("record", "--", *lib))
            self.assertRan(self.records_tool("lookup", "--", *lib))

    def fast(self):
        return str(self.repo.path / ".tools/gforth-1.0.2/bin/gforth-fast")

    def test_daily_command_runs_the_full_tier_without_the_cache(self):
        """Owner, 2026-11-17: the daily full run is its own command, never forced by a tier."""
        self.repo.write("./docs/A.md", "# docs\n")
        self.repo.commit("docs")
        out = self.assertRan(self.tier("--with-073", "--dry-run"))
        self.assertIn("tier docs", out)
        self.assertNotIn("LEAN_CACHE=0", out)
        out = self.assertRan(self.records_tool("daily", "--jobs", "2", "--dry-run"))
        for text in ("coverage-check would run: make coverage-check JOBS=2 LEAN_CACHE=0",
                     "testfast would run: make test-unit JOBS=2 LEAN_CACHE=0 GFORTH=",
                     "check-rest would run: make check-rest JOBS=2 LEAN_CACHE=0",
                     "testcode would run: make test-both-ways JOBS=2 LEAN_CACHE=0 GFORTH=",
                     "test073 would run: make test-unit JOBS=2 LEAN_CACHE=0 GFORTH=",
                     "parallel-init would run: make parallel-init JOBS=2 LEAN_CACHE=0",
                     "reference-decide-init would run: make reference-decide-init JOBS=2 LEAN_CACHE=0",
                     "reference-simp-init would run: make reference-simp-init JOBS=2 LEAN_CACHE=0",
                     "reference-eqn-moves would run: make reference-eqn-moves JOBS=2 LEAN_CACHE=0",
                     "reference-hand-init would run: make reference-hand-init JOBS=2 LEAN_CACHE=0",
                     "reference-parse-init would run: make reference-parse-init JOBS=2 LEAN_CACHE=0",
                     "reference-convert-init would run: make reference-convert-init JOBS=2 LEAN_CACHE=0",
                     "reference-omega-init would run: make reference-omega-init JOBS=2 LEAN_CACHE=0",
                     "reference-mathlib-imports would run: make reference-mathlib-imports JOBS=2 LEAN_CACHE=0"):
            self.assertIn(text, out)
        self.assertEqual(self.records(), [])
        self.assertRan(self.records_tool("daily", "--jobs", "2"))
        self.assertEqual(sorted((r["suite"], r["lean_cache"]) for r in self.records()),
                         [("check-rest", "0"), ("coverage-check", "0"), ("parallel-init", "0"),
                          ("reference-convert-init", "0"), ("reference-decide-init", "0"), ("reference-eqn-moves", "0"),
                          ("reference-hand-init", "0"), ("reference-mathlib-imports", "0"), ("reference-omega-init", "0"),
                          ("reference-parse-init", "0"), ("reference-simp-init", "0"),
                          ("test-both-ways", "0"), ("test-unit", "0"),
                          ("test-unit", "0")])
        self.assertIn("already recorded", self.assertRan(self.records_tool("daily", "--jobs", "2")))

    def test_daily_run_needs_every_suite_without_narrowing(self):
        gforth073 = str(self.repo.path / ".tools/gforth073")
        self.daily(["coverage-check"], ["test-unit", f"GFORTH={gforth073}"], ["test-unit", f"GFORTH={self.fast()}"],
                   ["test-both-ways"], ["check-rest", "LEAN_CACHE=1"], ["check-rest", "LEAN_CACHE=0", "FAULTS=free-one"])
        out = self.assertRan(self.records_tool("tag-check"), 1)
        self.assertIn("missing make test-both-ways on machine code", out, "a run of the same tests as Forth is no such run")
        self.daily(["test-both-ways", f"GFORTH={self.code()}"])
        out = self.assertRan(self.records_tool("tag-check"), 1)
        self.assertIn("missing make check-rest with LEAN_CACHE=0, make parallel-init, "
                      "make reference-decide-init, make reference-simp-init, make reference-eqn-moves, "
                      "make reference-hand-init, make reference-parse-init, make reference-convert-init, "
                      "make reference-omega-init, make reference-mathlib-imports", out)
        self.daily(["parallel-init"])
        self.assertIn("missing make check-rest with LEAN_CACHE=0, make reference-decide-init, "
                      "make reference-simp-init, make reference-eqn-moves, make reference-hand-init, "
                      "make reference-parse-init, make reference-convert-init, make reference-omega-init, "
                      "make reference-mathlib-imports",
                      self.assertRan(self.records_tool("tag-check"), 1))
        self.daily(["reference-decide-init"], ["reference-simp-init"], ["reference-eqn-moves"],
                   ["reference-hand-init"], ["reference-parse-init"], ["reference-convert-init"],
                   ["reference-omega-init"], ["reference-mathlib-imports"])
        self.daily(["check", "LEAN_CACHE=0"])
        self.assertIn("may be tagged", self.assertRan(self.records_tool("tag-check")))

    def test_tag_needs_a_daily_run_of_its_exact_tree(self):
        self.assertIn("no complete daily run", self.assertRan(self.records_tool("tag-check"), 1))
        self.assertRan(self.records_tool("daily", "--jobs", "2"))
        self.assertRan(self.records_tool("tag-check"))
        self.repo.write("./docs/A.md", "# a documentation commit after the daily run\n")
        self.repo.commit("docs")
        self.assertIn("no complete daily run", self.assertRan(self.records_tool("tag-check"), 1),
                      "a daily run of an earlier tree does not let this one be tagged")

    def test_daily_status_and_its_warning(self):
        out = self.assertRan(self.records_tool("daily-status", "--warn-hours", "36"))
        self.assertIn("daily run: none recorded", out)
        self.assertIn("warning: no daily run recorded", out)
        self.assertRan(self.records_tool("daily", "--jobs", "2", LF_TESTED_NOW="2026-11-11 08:00:00"))
        out = self.assertRan(self.records_tool("daily-status", "--warn-hours", "36"))
        self.assertIn("daily run: last complete 2026-11-11 08:00:00", out)
        self.assertIn("52 hours ago", out)
        self.assertIn("warning: the last daily run is older than 36 hours", out)
        out = self.assertRan(self.records_tool("daily-status", "--warn-hours", "36",
                                               LF_TESTED_NOW="2026-11-12 08:00:00"))
        self.assertIn("24 hours ago", out)
        self.assertNotIn("warning", out)

    def test_untracked_root_file_makes_the_tree_dirty(self):
        self.repo.write("lean-toolchain", "leanprover/lean4:v4.35.0\n")
        self.assertEqual(self.tier().returncode, 3)

    def test_full_tier_after_a_documentation_commit(self):
        self.repo.write("Makefile", self.repo.path.joinpath("Makefile").read_text() + "\n")
        self.repo.commit("Makefile")
        for argv in (["test"], ["check-rest"], ["test-unit", f"GFORTH={self.fast()}"], ["test-both-ways", f"GFORTH={self.code()}"]):
            self.assertRan(self.records_tool("record", "--", "make", *argv))
        self.repo.write("./docs/A.md", "# the review log, after the merge\n")
        self.repo.commit("docs")
        before = len(self.repo.logged())
        out = self.assertRan(self.tier())
        self.assertIn("tier full", out)
        self.assertIn("test ran: exit 0", out)
        self.assertRegex(out, r"make check-docs JOBS=2 LEAN_CACHE=1 GFORTH=\S+ LEAN=\S+; the rest reused: ")
        self.assertIn("inputs unchanged", out)
        self.assertIn("check-rest reused", out)
        # check-docs (whose recipe names no file: never reused across commits) on Gforth 1.0 and
        # gforth-fast: a unit test on each engine of a tier.
        self.assertEqual(self.repo.logged()[before:], ["check-docs", "check-docs"])
        self.assertIn("reused", self.assertRan(self.tier()))

    def test_full_tier_reuses_a_make_check(self):
        self.repo.write("Makefile", self.repo.path.joinpath("Makefile").read_text() + "\n")
        self.repo.commit("Makefile")
        self.assertRan(self.records_tool("record", "--", "make", "check"))
        out = self.assertRan(self.tier("--dry-run"))
        self.assertIn("test reused", out)
        self.assertIn("check-rest reused", out)
        self.assertIn("testfast would run", out)
        self.assertNotIn("gforth073", out)   # no suite runs Gforth 0.7.3 (a hash may hold "073")

    def test_fast_engine_records_are_its_own(self):
        """gforth-fast prints Gforth 1.0's version; its records name the engine."""
        self.assertRan(self.records_tool("record", "--", "make", "test-lib", f"GFORTH={self.fast()}"))
        [record] = self.records()
        self.assertEqual(record["gforth"], "gforth 1.0.2 stub (gforth-fast)")
        self.assertEqual(self.repo.logged(), ["gforthfast tests/lib/a.fs"])
        self.assertRan(self.records_tool("lookup", "--", "make", "test-lib"), 1)
        self.assertRan(self.records_tool("lookup", "--", "make", "test-lib", f"GFORTH={self.fast()}"))


class PerTarget(Base):
    """Owner, 2026-11-17: a target's recorded pass stands while the files it reads are unchanged."""

    def record(self, *goals):
        self.assertRan(self.records_tool("record", "--", "make", *goals))

    def lookup(self, *goals, code=0, **env):
        return self.assertRan(self.records_tool("lookup", "--", "make", *goals, **env), code)

    def change(self, files):
        for name, text in files.items():
            self.repo.write(name, text)
        self.repo.commit("change")

    def makefile(self, old, new):
        text = self.repo.path.joinpath("Makefile").read_text()
        self.assertIn(old, text)
        self.change({"Makefile": text.replace(old, new, 1)})

    def test_reused_when_an_unrelated_file_changes(self):
        self.record("test-lib", "test-core", "reference-front")
        # A full-tier change (a script, a Forth file of src/ no test here loads): nothing is reached.
        self.change({"scripts/check.py": "print('changed')\n", "src/program/p.fs": ": p 2 ;\n"})
        out = self.lookup("test-lib", "test-core", "reference-front")
        self.assertIn("inputs unchanged", out)
        [record] = self.records()
        self.assertEqual(sorted(record["inputs"]), ["reference-front", "test-core", "test-lib"])

    def test_not_reused_through_two_levels_of_require(self):
        # tests/core/c.fs requires src/main.fs, which requires src/core/c.fs, which requires used.fs.
        self.record("test-lib", "test-core")
        self.change({"src/lib/used.fs": ": used 5 ;\n"})
        self.lookup("test-core", code=1)
        self.lookup("test-lib")

    def test_not_reused_when_data_or_golden_files_change(self):
        self.repo.write("tests/front/expected.golden", "golden\n")
        self.repo.write("tests/front/check_front.py", 'import glob\nDATA = "tests/front/data.txt"\n'
                        'for name in [DATA, *glob.glob("tests/front/*.golden")]:\n    open(name).read()\n')
        self.repo.commit("a golden file the test finds by its folder")
        self.record("reference-front", "test-lib")
        self.change({"tests/front/data.txt": "other data\n"})
        self.lookup("reference-front", code=1)
        self.lookup("test-lib")
        self.record("reference-front")
        self.change({"tests/front/expected.golden": "other golden\n"})
        self.lookup("reference-front", code=1)

    def test_not_reused_when_its_rule_changes(self):
        self.record("test-lib", "test-core")
        self.makefile("\t$(GFORTH) tests/lib/a.fs\n", "\t$(GFORTH) tests/lib/a.fs --twice\n")
        self.lookup("test-lib", code=1)
        self.lookup("test-core")
        self.makefile("COVERAGE_ENGINE_DIFFERS", "export SOMETHING := 1\nCOVERAGE_ENGINE_DIFFERS")
        self.lookup("test-core", code=1)

    def test_not_reused_on_another_engine_version(self):
        self.record("test-lib")
        self.change({"./docs/A.md": "# docs\n", "scripts/check.py": "print(2)\n"})
        self.lookup("test-lib")
        self.lookup("test-lib", code=1, STUB_GFORTH_VERSION="gforth 1.0.1")
        self.lookup("test-lib", code=1, STUB_LEAN_VERSION="Lean (version 4.36.0)")

    def test_unresolvable_inputs_force_a_run(self):
        self.change({"tests/front/check_front.py": 'import subprocess\nsubprocess.run(["git", "ls-files"])\n'})
        self.record("reference-front", "check-docs", "test-lib")
        [record] = self.records()
        self.assertEqual(sorted(record["inputs"]), ["test-lib"], "git's index and a recipe naming nothing")
        self.change({"scripts/check.py": "print(3)\n"})
        self.lookup("reference-front", code=1)
        self.lookup("check-docs", code=1)
        self.lookup("test-lib")

    def test_faults_reused_while_what_their_test_reads_is_unchanged(self):
        self.record("mutants", "FAULTS=free-one,core-one")
        self.change({"src/lib/used.fs": ": used 6 ;\n"})
        self.lookup("mutants", "FAULTS=free-one")
        self.lookup("mutants", "FAULTS=core-one", code=1)

    def test_digest_is_the_same_under_an_enclosing_make(self):
        """A pass recorded by make once or make tier (whose make exports TEST_TIMEOUT, MAKEFLAGS
        and the like) stands for the same target looked up from a plain shell."""
        self.makefile("COVERAGE_ENGINE_DIFFERS", "export TEST_TIMEOUT ?= 1800\nCOVERAGE_ENGINE_DIFFERS")
        self.assertRan(self.records_tool("record", "--", "make", "test-lib", TEST_TIMEOUT="1800", LF_TIMING_LOG="",
                                         LEANEXPORT="/elsewhere/leanexport"))
        self.change({"scripts/check.py": "print(6)\n"})
        self.lookup("test-lib")

    def test_records_of_another_branch_are_not_used(self):
        self.repo.git("checkout", "-q", "-b", "other")
        self.change({"scripts/check.py": "print(4)\n"})
        self.record("test-lib")
        self.repo.git("checkout", "-q", "main")
        self.change({"scripts/check.py": "print(5)\n"})
        self.lookup("test-lib", code=1)


class DataOutsideGit(unittest.TestCase):
    """The project's own Makefile: a target whose seeds or Mathlib are missing (SEED=, MATHLIB=)
    says that it did not run; a recorded run (REQUIRE_INIT_SNAPSHOT=1) fails, so that no pass is
    recorded for it."""
    NEED = {"test-il-init": "SEED", "test-il-lean": "SEED", "test-il-frontend": "SEED", "test-il-import": "SEED",
            "test-kernel-calls": "SEED", **{f"test-elab-{part}": "SEED" for part in range(1, 6)},
            **{f"test-elab-modules-{part}": "SEED" for part in range(1, 5)},
            **{f"test-elab-listed-{part}": "SEED" for part in range(1, 4)},
            "test-elab-compare": "SEED", "test-elab-assumed": "SEED", "test-elab-index": "SEED", "test-elab-seeds": "SEED",
            "test-elab-make-seeds": "SEED",
            "test-elab-build": "SEED", "test-elab-loaders": "SEED",
            "test-elab-ways": "SEED",
            "test-elab-all": "SEED",
            **{f"test-elab-text-{part}": "SEED" for part in range(1, 5)},
            "test-elab-final-verdicts": "SEED", "test-elab-final-number": "SEED",
            **{f"test-elab-parallel-{part}": "SEED" for part in ("right", "refused", "lost", "kept")},
            "test-elab-fast-words": "SEED", "test-elab-fast-command": "SEED", "test-elab-final-lists": "SEED", "test-two-ways": "SEED", "two-ways-mathlib": "SEED",
            "test-elab-output": "SEED", "test-elab-output-all": "SEED",
            **{f"test-elab-kept-{part}": "SEED" for part in ("same", "default", "modules", "store", "closed", "list", "twins", "output")},
            **{f"test-elab-warm-{part}": "SEED" for part in ("same", "stated", "ends", "asks", "after", "learned", "beside", "within", "closed",
                                                          "texts")},
            "test-il-mathlib": "MATHLIB",
            "reference-mathlib-imports": "MATHLIB"}

    def make(self, target, missing, required):
        env = {k: v for k, v in os.environ.items() if not k.startswith(("MAKE", "MFLAGS", "REQUIRE_"))}
        env.update({"REQUIRE_INIT_SNAPSHOT": "1"} if required else {})
        folders = {"SEED": "/nonexistent", "MATHLIB": "/nonexistent", missing: ""}
        return subprocess.run(["make", "-s", target, *(f"{k}={v}" for k, v in folders.items())],
                              cwd=ROOT, env=env, capture_output=True, text=True, timeout=60)

    def test_every_target_that_needs_data_is_listed(self):
        rules, targets, text = set(), [], (ROOT / "Makefile").read_text().replace("\\\n", " ")
        parts = {f"$({name})": made.split() for name, made in re.findall(r"^(\w+_PARTS) := (.*)$", text, re.M)}
        for line in text.splitlines():
            if not line.startswith("\t"):
                target = line.split(":")[0]
                targets = parts.get(target, [target])
            elif "$(needs-seed)" in line:
                rules.update(targets)
        self.assertEqual(rules, set(self.NEED))

    def test_missing_data_is_said_and_fails_a_recorded_run(self):
        for target, missing in self.NEED.items():
            with self.subTest(target=target):
                run = self.make(target, missing, False)
                self.assertEqual((run.returncode, run.stderr), (0, ""))
                self.assertTrue(run.stdout.startswith(f"{target}: SKIPPED, NOT RUN: no {missing}=DIR"), run.stdout)
                self.assertEqual(run.stdout.count("\n"), 1, run.stdout)
                run = self.make(target, missing, True)
                self.assertNotEqual(run.returncode, 0, run.stdout)
                self.assertIn(f"{target}: SKIPPED, NOT RUN", run.stdout)

    def test_the_parts_of_the_elab_corpus_are_all_of_it(self):
        sys.path.insert(0, str(ROOT / "tests/elab"))
        import elab_corpus, elab_modules, elab_text
        corpus = [case.name for case in elab_corpus.corpus(ROOT / "tests/elab/corpus.txt")]
        modules = [case[1] for case in elab_modules.sections(ROOT / "tests/elab/modules.txt") if case[0] == "case"]
        for name, stem, cases in (("ELAB_PARTS", "test-elab", corpus), ("MODULE_PARTS", "test-elab-modules", modules),
                                  ("LISTED_PARTS", "test-elab-listed", modules), ("TEXT_PARTS", "test-elab-text", elab_text.CONVERTED)):
            with self.subTest(name=name):
                made = re.search(rf"^{name} := (.*)$", (ROOT / "Makefile").read_text(), re.M)[1].split()
                self.assertEqual(made, [f"{stem}-{i + 1}" for i in range(len(made))])
                parts = [cases[elab_corpus.part(f"{i + 1}/{len(made)}")] for i in range(len(made))]
                self.assertEqual(sorted(sum(parts, [])), sorted(cases))
                self.assertTrue(all(parts))
        for text in ("0/3", "4/3", "3", "a/3", "1/"):
            with self.subTest(text=text), self.assertRaises(argparse.ArgumentTypeError):
                elab_corpus.part(text)
        self.assertEqual((elab_corpus.known(None, corpus), elab_corpus.known(["term"], corpus)), (None, ["term"]))
        with self.assertRaisesRegex(SystemExit, "there is no gone"):
            elab_corpus.known(["term", "gone"], corpus)
        for name, cases in (("ELAB_FAST_FILES", corpus), ("ELAB_FAST_MODULES", modules)):   # what runs on gforth-fast
            chosen = re.search(rf"^{name} := (.*)$", (ROOT / "Makefile").read_text(), re.M)[1].split()
            self.assertTrue(elab_corpus.known(chosen, cases))


class Push(Base):
    """scripts/push.sh in a copy of the fixture, with a bare repository as origin."""

    def setUp(self):
        super().setUp()
        self.remote = self.repo.path.parent / "remote.git"
        subprocess.run(["git", "init", "-q", "--bare", "-b", "main", str(self.remote)], check=True,
                       capture_output=True)
        for name in ("push.sh", "test-run.py", "mutants.py", "tested-tree.py", "test-tier.py", "changed-tests.py", "test-classes.py",
                     "check-tactic-plugins.py", "core_limit.py", "gforth_pin.py", "reads.py", "start-limit.sh"):
            shutil.copy(ROOT / "scripts" / name, self.repo.path / "scripts" / name)
        (self.repo.path / "tests/support").mkdir(exist_ok=True)
        for name in ("bounded_run.py", "parallel_runs.py"):
            shutil.copy(ROOT / "tests/support" / name, self.repo.path / "tests/support")
        self.repo.stub("scripts/check-progress.py", "import os, sys\nprint('progress stub')\n"
                       "sys.exit(int(os.environ.get('STUB_PROGRESS', '0')))\n")
        self.repo.stub("scripts/check-forth-quality.py", "import sys\nprint('quality stub', *sys.argv[1:])\n")
        self.repo.stub("scripts/check-verdict-version.py", "import os, sys\nprint(' '.join(sys.argv[1:]))\n"
                       "sys.exit(int(os.environ.get('STUB_VERDICT', '0')))\n")
        self.repo.write(".claude/work/CPU_MODE", "day\n")
        self.repo.commit("scripts")
        self.repo.git("remote", "add", "origin", str(self.remote))
        self.repo.git("push", "-q", "origin", "main")
        self.repo.git("fetch", "-q", "origin")

    def push(self, *args, **env):
        return self.repo.run("bash", "scripts/push.sh", *args, **env)

    def row(self):
        """The last line of the tracked log of what was run."""
        return (self.repo.path / "docs/development/ci-results.log").read_text().splitlines()[-1]

    def library_change(self, text=": free-word 7 ;\n"):
        self.repo.write("src/lib/free.fs", text)
        self.repo.commit("a library")

    def remote_head(self):
        return subprocess.run(["git", "--git-dir", str(self.remote), "rev-parse", "main"], capture_output=True,
                              text=True, check=True).stdout.strip()

    def test_refusals(self):
        self.assertIn("nothing to push", self.assertRan(self.push()))
        self.repo.git("checkout", "-q", "-b", "work")
        self.repo.write("./docs/A.md", "# on a branch\n")
        self.repo.commit("branch")
        self.assertIn("not on main", self.assertRan(self.push(), 1))
        self.assertIn("tier docs", self.assertRan(self.push("--dry-run")), "a dry run works on a branch")
        self.repo.git("checkout", "-q", "main")
        self.repo.write("./docs/A.md", "# dirty\n")
        self.assertIn("uncommitted changes", self.assertRan(self.push(), 1))
        self.assertEqual(self.push("--bogus").returncode, 2)

    def code_change(self):
        self.repo.write("Makefile", self.repo.path.joinpath("Makefile").read_text() + "\n")
        self.repo.commit("Makefile")

    def test_docs_push_plans_only_the_docs_tier(self):
        """Owner, 2026-11-17: the first push of a day runs its own tier, no daily full run."""
        before = self.remote_head()
        self.repo.write("./docs/A.md", "# docs\n")
        self.repo.commit("docs")
        out = self.assertRan(self.push("--dry-run"))
        self.assertIn("tier docs", out)
        self.assertRegex(out, r"(?m)^unit  check-docs@forth .*: make check-docs JOBS=1 LEAN_CACHE=1 ")
        self.assertRegex(out, r"1 jobs at .* h of work .* minutes, 2 at a time")
        for text in ("coverage-check", "check-rest", "gforth073", "LEAN_CACHE=0", "tier full"):
            self.assertNotIn(text, out)
        self.assertIn("warning: no daily run recorded", out)
        self.assertEqual((self.remote_head(), self.records(), self.repo.logged()), (before, [], []))

    def test_code_push_keeps_the_cache_and_never_runs_073(self):
        self.code_change()
        out = self.assertRan(self.push("--dry-run"))
        self.assertIn("tier full", out)
        for job in ("test-lib@forth", "test-lib@fast", "test-lib@code", "test-cli@forth", "reference-front@forth"):
            self.assertRegex(out, f"(?m)^(unit |long ) {job} .* LEAN_CACHE=1 ")
        for text in ("LEAN_CACHE=0", "test073", "gforth073", "coverage-check"):
            self.assertNotIn(text, out)
        self.library_change()
        out = self.assertRan(self.push("--dry-run"))
        self.assertNotIn("073", out)
        # Owner, 2026-11-19: the branch coverage check, never the whole-suite ratchet, at a push.
        self.assertRegex(out, r"(?m)^gate  cover-changed@gate .*: make cover-changed BASE=")
        self.assertNotIn("coverage-focus", out)

    def test_options_reach_the_tests(self):
        self.repo.write("./docs/A.md", "# docs\n")
        self.repo.commit("docs")
        out = self.assertRan(self.push("--dry-run", "--no-cache", "--full"))
        self.assertIn("tier full", out)
        self.assertRegex(out, r"(?m)^long  test-cli@forth .* LEAN_CACHE=0 ")
        self.assertNotIn("LEAN_CACHE=1", out)
        self.assertRan(self.push("--no-cache", "--full"))
        self.assertIn("tier full", self.row())
        self.assertEqual({r["lean_cache"] for r in self.records()}, {"0"})

    def test_jobs_follow_the_load(self):
        """Owner, 2026-11-17: 5 jobs when at most two heavy processes run, else 2; CPU mode day 2;
        JOBS from the environment wins."""
        self.code_change()
        self.repo.write(".claude/work/CPU_MODE", "full\n")
        for env, jobs in (({"LF_HEAVY_COUNT": "0"}, "5"), ({"LF_HEAVY_COUNT": "2"}, "5"),
                          ({"LF_HEAVY_COUNT": "3"}, "2"), ({"LF_HEAVY_COUNT": "0", "JOBS": "7"}, "7")):
            out = self.assertRan(self.push("--dry-run", **env))
            self.assertIn(f"push.sh: JOBS={jobs} ", out, env)
            self.assertIn(f", {jobs} at a time", out, env)
        self.repo.write(".claude/work/CPU_MODE", "day\n")
        self.assertIn("push.sh: JOBS=2 (CPU mode day)", self.assertRan(self.push("--dry-run", LF_HEAVY_COUNT="0")))

    def test_push_warns_of_a_stale_daily_run(self):
        self.assertRan(self.records_tool("daily", "--jobs", "2", LF_TESTED_NOW="2026-11-11 20:00:00"))
        self.repo.write("./docs/A.md", "# docs\n")
        self.repo.commit("docs")
        out = self.assertRan(self.push("--dry-run"))
        self.assertIn("daily run: last complete 2026-11-11 20:00:00", out)
        self.assertIn("warning: the last daily run is older than 36 hours", out)
        out = self.assertRan(self.push("--dry-run", LF_TESTED_NOW="2026-11-12 20:00:00"))
        self.assertIn("24 hours ago", out)
        self.assertNotIn("warning", out)

    def test_push_runs_records_and_reuses(self):
        self.repo.write("./docs/A.md", "# docs\n")
        self.repo.commit("docs")
        tested_head = self.repo.git("rev-parse", "HEAD")
        out = self.assertRan(self.push())
        self.assertEqual(self.remote_head(), self.repo.git("rev-parse", "HEAD"))
        self.assertEqual(self.repo.git("log", "-1", "--format=%s"), f"Record the local CI of {tested_head[:7]}")
        line = self.row()
        self.assertIn("--base origin/main\n", out)
        for text in ("progress 0; forth-quality 0; verdict-version 0; suites exit 0: ran here: check-docs@forth passed ", "tier docs", "targets reused: ",
                     "not run (tier docs does not reach them): test, testfast, check-rest",
                     "daily run: none recorded", "gforth 1.0.2 stub"):
            self.assertIn(text, line)
        self.assertEqual([r["suite"] for r in self.records()], ["check-docs"])
        # A code change: its full tier, once, with the cache; the daily run stays its own command.
        self.code_change()
        tested_head = self.repo.git("rev-parse", "HEAD")
        self.assertRan(self.push())
        line = self.row()
        for text in ("tier full", "test reused: ", "testfast reused: ", "check-rest reused: ", "testcode reused: ", "test-lib@forth passed ",
                     "test-lib@fast passed ", "test-lib@code passed ", "reference-front@forth passed "):
            self.assertIn(text, line)
        self.assertNotIn("LEAN_CACHE=0", line)
        self.assertNotIn("073", line.partition("not run in a tier")[0])
        self.assertTrue((self.repo.path / f".claude/work/ci/{tested_head[:7]}-run/logs/reference-front@forth.1.log").exists())

    def ran_on_a_branch(self):
        """A library changed on a branch, its full run in a worktree of its own, and the branch merged: the runs there."""
        self.repo.git("checkout", "-q", "-b", "work")
        self.library_change()
        self.repo.git("checkout", "-q", "main")
        tree = self.repo.path.parent / "worktree"
        self.repo.git("worktree", "add", "-q", str(tree), "work")
        run = subprocess.run([sys.executable, "scripts/test-run.py", "run", str(self.repo.path.parent / "out"), "--base", "main", "--spare", "1",
                              "--no-gates"], cwd=tree, env=self.repo.env, capture_output=True, text=True)
        self.assertRan(run)
        self.assertIn("gforth10 tests/lib/a.fs", self.repo.logged())
        self.repo.write("./docs/A.md", "# main has moved\n")
        self.repo.commit("a page")
        self.repo.git("merge", "-q", "--no-ff", "-m", "merge", "work")
        self.repo.log.unlink()

    def test_what_the_branch_passed_is_not_run_again(self):
        self.ran_on_a_branch()
        self.assertRan(self.push())
        # A page came to main between the two: the check of the pages runs, and two checks that say nowhere what they read.
        self.assertEqual(set(self.repo.logged()), {"check-docs", "check-portable-forth", "check-forth-quality"})
        self.assertNotIn("test-lib", self.row().partition("; tier library")[0])
        self.assertIn("cover-changed reused: ", self.row())

    def test_a_source_changed_after_the_full_run_is_tested_again(self):
        self.ran_on_a_branch()
        self.library_change(": free-word 8 ;\n")
        before = self.remote_head()
        self.assertIn("not pushed", self.assertRan(self.push(STUB_FAIL_ON="tests/lib/a.fs"), 1))
        self.assertEqual(self.remote_head(), before)
        self.repo.log.unlink()
        self.assertRan(self.push())
        logged = self.repo.logged()
        for text in ("gforth10 tests/lib/a.fs", "gforthfast tests/lib/a.fs", "gforth10 mutants "):
            self.assertTrue([e for e in logged if e.startswith(text)], f"{text}: {logged}")

    def test_passes_on_other_inputs_do_not_count(self):
        """The same commits with another Gforth, and with records that are none: all runs again."""
        self.ran_on_a_branch()
        other = {"STUB_GFORTH_VERSION": "gforth 1.0.3 stub"}
        out = self.assertRan(self.push("--dry-run", **other))
        self.assertRegex(out, r"(?m)^unit  test-lib@forth ")
        for path in self.repo.records.glob("*.json"):   # a run that failed, written by another program
            path.write_text(json.dumps({**json.loads(path.read_text()), "exit": 1}))
        self.assertRegex(self.assertRan(self.push("--dry-run")), r"(?m)^unit  test-lib@forth ")

    def test_failure_is_not_pushed(self):
        before = self.remote_head()
        self.code_change()
        out = self.assertRan(self.push(STUB_FAIL_ON="tests/lib/a.fs"), 1)
        self.assertRegex(out, r"failed: test-lib@forth: exit 2")
        self.assertIn("quality stub --strict --base origin/main", out, "main is compared with what was pushed, not with itself")
        self.assertIn("not pushed", out)
        self.assertEqual(self.remote_head(), before)
        for stub in ("STUB_PROGRESS", "STUB_VERDICT"):
            self.assertIn("not pushed", self.assertRan(self.push(**{stub: "1"}), 1))
            self.assertEqual(self.remote_head(), before)

    def test_a_failure_keeps_the_passes_of_the_others(self):
        before = self.remote_head()
        self.code_change()
        switch = pathlib.Path(f"{self.repo.log}.fail")
        switch.write_text("tests/cli/cli.fs")
        self.assertRan(self.push(), 1)
        self.assertEqual(self.remote_head(), before)
        passed = {c for r in self.records() for c in r["covers"]}
        self.assertTrue({"test-lib", "test-front", "reference-front"} <= passed, passed)
        self.repo.log.unlink()
        switch.unlink()
        self.assertRan(self.push())
        self.assertEqual({e.split()[-1] for e in self.repo.logged()}, {"tests/cli/cli.fs"}, "only what failed runs again")
        self.assertEqual(self.remote_head(), self.repo.git("rev-parse", "HEAD"))

    def test_a_run_that_was_stopped_is_not_pushed(self):
        before = self.remote_head()
        self.code_change()
        stop = self.repo.path / f".claude/work/ci/{self.repo.git('rev-parse', '--short', 'HEAD')}-run/STOP"
        out = self.assertRan(self.push(STUB_HOOK=f"touch '{stop}'"), 1)
        self.assertIn("stopped: OUT/STOP", out)
        self.assertNotIn(" failed", out)
        self.assertIn("suites exit 75: ", out)
        self.assertIn("not pushed", out)
        self.assertEqual(self.remote_head(), before)

    def test_what_comes_to_main_during_the_run_is_not_pushed(self):
        for hook in ("git -C '{0}' commit -q --allow-empty -m later", "echo more >> '{0}/README.md'"):
            with self.subTest(hook):
                before = self.remote_head()
                self.code_change()
                out = self.assertRan(self.push(STUB_HOOK=hook.format(self.repo.path)), 1)
                self.assertIn("suites exit 0", out)
                self.assertIn("HEAD or the files changed while the tests ran: not pushed", out)
                self.assertEqual(self.remote_head(), before)

    def test_what_comes_in_the_last_moment_is_not_pushed(self):
        """Between the script's last look and its commit: a file that another stages stays out, a commit stops the push."""
        script, place = self.repo.path / "scripts/push.sh", "# A tracked record of what was run"
        text = script.read_text()
        self.assertIn(place, text)
        for act, code in (("echo ': late ;' > src/lib/late.fs; git add src/lib/late.fs", 0), ("git commit -q --allow-empty -m late", 1)):
            with self.subTest(act):
                script.write_text(text.replace(place, f"{act}\n{place}"))
                self.repo.git("commit", "-q", "-m", "the script", "--", "scripts/push.sh")
                before = self.remote_head()
                out = self.assertRan(self.push(), code)
                self.repo.git("fetch", "-q", "origin")
                self.assertNotIn("src/lib/late.fs", self.repo.git("ls-tree", "-r", "--name-only", "origin/main").split())
                if code:
                    self.assertIn("a commit came to main at the last moment: not pushed", out)
                    self.assertEqual(self.remote_head(), before)
                else:
                    self.assertEqual(self.remote_head(), self.repo.git("rev-parse", "HEAD"))
                    self.repo.git("rm", "-q", "--cached", "src/lib/late.fs")
                    self.repo.remove("src/lib/late.fs")

    def test_the_log_tells_of_this_try_alone(self):
        """A push that is stopped after one that came to its end at the same HEAD does not show the other's suites."""
        self.code_change()
        head = self.repo.git("rev-parse", "--short", "HEAD")
        folder = self.repo.path / f".claude/work/ci/{head}-run"
        folder.mkdir(parents=True)
        (folder / "tier.txt").write_text("of an earlier try")
        out = self.assertRan(self.push(STUB_HOOK=f"touch '{folder}/STOP'"), 1)
        self.assertIn("suites exit 75: ", out)
        self.assertNotIn("of an earlier try", out)


if __name__ == "__main__":
    unittest.main()
