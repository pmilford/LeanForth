#!/usr/bin/env python3
"""Tests of make test-hosts, scripts/test-hosts.py (owner, 2026-12-21): the unit test files a
change reaches, on gforth, gforth-fast, there as machine code too, and Gforth 0.7.3, before the full tests.

End to end in tier_fixture's throw-away repository with a copy of scripts/ and a Makefile of its
own: the four hosts are stubs that log their arguments and fail or sleep on demand, so no Gforth
runs. In process: the waves of a wide change and the table of files a host cannot run."""
import importlib.util
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import tier_fixture  # noqa: E402

ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import gforth_pin  # noqa: E402
spec = importlib.util.spec_from_file_location("test_hosts_tool", ROOT / "scripts/test-hosts.py")
tool = importlib.util.module_from_spec(spec)
spec.loader.exec_module(tool)

MAKEFILE = """\
override GFORTH := $(CURDIR)/scripts/gforth-strict.sh
TEST_TIMEOUT ?= 1800
RUN = timeout $(TEST_TIMEOUT)
test: test-lib test-core
check: test
test-lib:
\t$(RUN) $(GFORTH) tests/lib/a.fs
\t$(RUN) $(GFORTH) -l 1M tests/lib/b.fs
\t$(RUN) $(GFORTH) tests/lib/other.fs
test-core:
\tTAG="kept" sh -c 'echo "TAG=$$TAG" >> "$$STUB_LOG"' && $(RUN) $(GFORTH) \\
\t  tests/core/c.fs
"""
FILES = {
    "Makefile": MAKEFILE,
    ".gitignore": ".tools/\n__pycache__/\n",
    "src/lib/used.fs": ": used ;\n",
    "src/lib/alone.fs": ": alone ;\n",
    "tests/lib/a.fs": "require ../../src/lib/used.fs\n",
    "tests/lib/b.fs": "require ../../src/lib/used.fs\n",
    "tests/lib/other.fs": "\\ loads nothing\n",
    "tests/core/c.fs": "require ../../src/lib/used.fs\n",
    "tests/ratchets/test-classes.ratchet": "test-lib unit\ntest-core unit\n",
}
NAMES = ("gforth10", "gforthfast", "machine", "gforth073")
STUB = """\
#!/bin/sh
if [ "$1" = --version ]; then echo "%(name)s stub"; exit 0; fi
echo "%(name)s $*" >> "$STUB_LOG"
case "%(name)s $*" in *"${STUB_SLEEP_ON:-never}"*) sleep 30 ;; esac
case "%(name)s $*" in *"${STUB_FAIL_ON:-$(cat .git/fail-on 2>/dev/null || echo never)}"*) echo "boom from %(name)s"; exit 1 ;; esac
exit 0
"""
PROGRAMS = {"gforth10": ".tools/gforth-1.0.2/bin/gforth", "gforthfast": ".tools/gforth-1.0.2/bin/gforth-fast",
            "machine": "tests/support/gforth-native.sh",
            "gforth073": ".tools/gforth073"}


class Hosts(unittest.TestCase):
    def setUp(self):
        self.repo = tier_fixture.Repo(FILES)
        # Not git's list: make mutants' copy of the tree is no repository.
        shutil.copytree(ROOT / "scripts", self.repo.path / "scripts", dirs_exist_ok=True,
                        ignore=shutil.ignore_patterns("__pycache__"))
        for name, path in PROGRAMS.items():
            self.repo.stub(path, STUB % {"name": name})
        (self.repo.path / "tests/support").mkdir(parents=True, exist_ok=True)
        shutil.copy2(ROOT / "tests/support/parallel_runs.py", self.repo.path / "tests/support")
        self.repo.commit("scripts")
        self.repo.git("checkout", "-q", "-b", "work")

    def tearDown(self):
        self.repo.close()

    def check(self, *args, **env):
        """(exit status, output) of the copied script, BASE main, the stubs as the hosts."""
        repo = self.repo.path
        run = self.repo.run(sys.executable, "scripts/test-hosts.py", "--base", "main",
                            "--gforth", str(repo / PROGRAMS["gforth10"]), "--lean", "/bin/true",
                            "--g073", str(repo / PROGRAMS["gforth073"]), *args, **env)
        return run.returncode, run.stdout + run.stderr

    def change(self, name="src/lib/used.fs"):
        self.repo.write(name, (self.repo.path / name).read_text(encoding="utf-8") + "\\ changed\n")

    def ran(self):
        """The (host, test file) pairs the stubs logged, in order."""
        return [(line.split()[0], line.split()[-1]) for line in self.repo.logged() if not line.startswith("TAG=")]

    def test_no_change_runs_nothing(self):
        status, out = self.check()
        self.assertEqual((status, self.ran()), (0, []), out)

    def test_every_loading_file_on_the_four_hosts_in_order_with_its_options(self):
        self.change()
        status, out = self.check()
        self.assertEqual(status, 0, out)
        hosts = [host for host, _ in self.ran()]
        self.assertEqual(hosts, sorted(hosts, key=NAMES.index))
        for name in NAMES:
            self.assertEqual({f for h, f in self.ran() if h == name},
                             {"tests/lib/a.fs", "tests/lib/b.fs", "tests/core/c.fs"}, out)
        for name in NAMES:
            # gforth-options' -r 1M and the recipe's own -l 1M
            self.assertIn(f"{name} -r 1M -l 1M tests/lib/b.fs", self.repo.logged())
        self.assertEqual(self.repo.logged().count("TAG=kept"), 4)
        self.assertIn("passed on gforth, gforth-fast, machine code, Gforth 0.7.3", out)

    def test_a_changed_test_file_runs_itself_alone(self):
        self.change("tests/lib/other.fs")
        status, out = self.check()
        self.assertEqual(status, 0, out)
        self.assertEqual({f for _, f in self.ran()}, {"tests/lib/other.fs"})

    def test_a_source_no_unit_test_loads_is_said(self):
        self.change("src/lib/alone.fs")
        status, out = self.check()
        self.assertEqual((status, self.ran()), (0, []), out)
        self.assertIn("no unit test file loads src/lib/alone.fs", out)

    def test_a_pass_is_kept_until_something_it_might_read_changes(self):
        self.change()
        self.repo.commit("a change")
        self.assertEqual(self.check()[0], 0)
        first = self.ran()
        status, out = self.check()
        self.assertEqual((status, self.ran()), (0, first), out)
        self.assertIn("3 of 3 lines passed before", out)
        for name, again in (("tests/core/c.fs", {"tests/core/c.fs"}), ("src/lib/used.fs", {"tests/lib/a.fs", "tests/lib/b.fs", "tests/core/c.fs"})):
            with self.subTest(name=name):
                before = len(self.ran())
                self.change(name)
                self.repo.commit("another change")
                self.assertEqual(self.check()[0], 0)
                self.assertEqual({f for _, f in self.ran()[before:]}, again)
                self.assertEqual({h for h, _ in self.ran()[before:]}, set(NAMES))
        before = len(self.ran())
        for kept in (self.repo.records.parent / "hosts").iterdir():
            kept.write_text('{"listed": {}}')
        self.assertEqual(self.check()[0], 0)
        self.assertEqual(len(self.ran()) - before, 12, "a record that says too little is none")
        before = len(self.ran())
        self.repo.write("src/lib/used.fs", ": used 3 ;\n")   # not committed: nothing is taken from before
        self.check()
        self.assertEqual(len(self.ran()) - before, 12)

    def test_what_was_opened_beside_and_what_was_listed(self):
        gforth = self.repo.path / PROGRAMS["gforth10"]
        gforth.write_text(gforth.read_text().replace(
            "case", "[ ! -f src/program/beside.txt ] || cat src/program/beside.txt\nls schemas >/dev/null 2>&1\ncase", 1))
        self.repo.write("src/program/beside.txt", "1")
        self.repo.write("schemas/one.json", "1")
        self.change()
        self.repo.commit("a change")
        self.assertEqual(self.check()[0], 0)
        for path in ("src/program/beside.txt", "schemas/two.json"):
            with self.subTest(path=path):
                before = len(self.ran())
                self.repo.write(path, "2")
                self.repo.commit("another")
                self.assertEqual(self.check()[0], 0)
                self.assertEqual([h for h, _ in self.ran()[before:]], ["gforth10"] * 3)
                self.check()
                self.assertEqual(len(self.ran()), before + 3)

    def test_a_failure_is_not_kept(self):
        self.change()
        self.repo.commit("a change")
        sign = self.repo.path / ".git" / "fail-on"   # (a variable that the stub reads would make every line run again)
        sign.write_text("gforth10 -r 1M tests/lib/a.fs", encoding="utf-8")
        self.assertEqual(self.check()[0], 1)
        sign.unlink()
        before = len(self.ran())
        self.assertEqual(self.check()[0], 0)
        self.assertEqual({f for h, f in self.ran()[before:] if h == "gforth10"}, {"tests/lib/a.fs"}, "the two others had passed")

    def test_a_failure_on_073_lists_every_failing_file_there(self):
        self.change()
        status, out = self.check("--jobs", "1", STUB_FAIL_ON="gforth073")
        self.assertEqual(status, 1, out)
        self.assertEqual(len(self.ran()), 12, out)
        self.assertIn("FAILED on Gforth 0.7.3", out)
        self.assertIn("boom from gforth073", out)
        last = out.strip().splitlines()[-1]
        for name in ("tests/lib/a.fs", "tests/lib/b.fs", "tests/core/c.fs"):
            self.assertIn(name, last)

    def test_the_first_failing_host_ends_the_run(self):
        self.change()
        status, out = self.check(STUB_FAIL_ON="gforth10 -r 1M tests/lib/a.fs")
        self.assertEqual(status, 1, out)
        self.assertEqual({h for h, _ in self.ran()}, {"gforth10"}, out)
        self.assertEqual(len(self.ran()), 3, "the other files of that host still run")
        self.assertIn("FAILED on gforth after", out)

    def test_a_file_past_its_time_limit_fails(self):
        self.change()
        status, out = self.check("--timeout", "1", STUB_SLEEP_ON="tests/lib/a.fs")
        self.assertEqual(status, 1, out)
        self.assertIn("FAIL tests/lib/a.fs (time limit)", out)

    def test_a_host_that_is_missing_is_said_and_left_out(self):
        self.change()
        (self.repo.path / PROGRAMS["gforth073"]).unlink()
        status, out = self.check()
        self.assertEqual(status, 0, out)
        self.assertIn("Gforth 0.7.3 left out: no program", out)
        self.assertEqual({h for h, _ in self.ran()}, {"gforth10", "gforthfast", "machine"})

    def test_a_listed_file_is_said_and_not_run_on_its_host_alone(self):
        self.repo.write("tests/ratchets/hosts-excluded.ratchet", "# table\ntests/lib/a.fs 073 it needs threads\n")
        self.change()
        status, out = self.check()
        self.assertEqual(status, 0, out)
        self.assertIn("not run on Gforth 0.7.3: tests/lib/a.fs: it needs threads", out)
        self.assertEqual({h for h, f in self.ran() if f == "tests/lib/a.fs"}, {"gforth10", "gforthfast", "machine"})

    def test_a_bad_row_of_the_table_is_refused_before_anything_runs(self):
        self.change()
        for row, why in (("tests/lib/a.fs 073", "a row is FILE HOST REASON"),
                         ("tests/lib/a.fs 0.6 old", "no host 0.6"),
                         ("tests/lib/gone.fs 073 old", "is no unit test file"),
                         ("tests/lib/gone.fs native old", "is no unit test file"),
                         ("tests/lib/helper-file.fs 073 old", "is no unit test file")):
            self.repo.write("tests/lib/helper-file.fs", "\\ run by a program\n")
            self.repo.write("tests/ratchets/hosts-excluded.ratchet", row + "\n")
            status, out = self.check()
            self.assertEqual((status, self.ran()), (2, []), out)
            self.assertIn(why, out)

    def test_a_file_that_a_program_runs_may_have_a_native_row(self):
        self.repo.write("tests/lib/helper-file.fs", "\\ run by a program\n")
        self.repo.write("tests/ratchets/hosts-excluded.ratchet", "tests/lib/helper-file.fs native it loads no word\n")
        self.change()
        status, out = self.check()
        self.assertEqual(status, 0, out)

    def test_an_unknown_base_is_no_pass(self):
        status, out = self.check("--base", "nowhere")
        self.assertEqual(status, 2, out)

    def test_list_runs_nothing(self):
        self.change()
        status, out = self.check("--list")
        self.assertEqual((status, self.ran()), (0, []), out)
        self.assertIn("wave 1: tests/core/c.fs tests/lib/a.fs tests/lib/b.fs", out)


class MachineCode(unittest.TestCase):
    """tests/support/gforth-native.sh, the host "machine code": the real one, on the real gforth-fast."""

    def setUp(self):
        # A worktree has no .tools: there the run's own variables name the engine.
        beside = [os.environ.get("LEANFORTH_GFORTH"), os.environ.get("GFORTH"), gforth_pin.local(ROOT / ".tools")]
        named = [os.environ.get("LF_NATIVE_GFORTH"), os.environ.get("LF_GFORTH_FAST"),
                 *(Path(gforth).with_name("gforth-fast") for gforth in beside if gforth)]
        self.fast = next((Path(fast) for fast in named if fast and Path(fast).is_file()), None)
        if not self.fast:
            self.skipTest("no gforth-fast")
        # In the tree, three folders deep, but where git does not look: in tests/ it would stop a recorded run beside this one.
        place = ROOT / "build/test-hosts"
        place.mkdir(parents=True, exist_ok=True)
        folder = tempfile.TemporaryDirectory(dir=place)
        self.addCleanup(folder.cleanup)
        self.folder = Path(folder.name)

    def run_test(self, text, before=()):
        test = self.folder / "t.fs"
        test.write_text(text)
        return subprocess.run([ROOT / "tests/support/gforth-native.sh", "-r", "1M", *before, str(test.relative_to(ROOT)), "x"],
                              cwd=ROOT, env=dict(os.environ, LF_NATIVE_GFORTH=str(self.fast)), stdin=subprocess.DEVNULL,
                              capture_output=True, text=True, timeout=60)

    def output(self, text):
        run = self.run_test(text)
        self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
        return run.stdout.strip()

    def test_the_words_of_src_are_machine_code_after_the_last_require(self):
        early = "' slab-push >body @ constant before\n"
        late = "' slab-push >body @ before <> . [defined] cell-with . next-arg type bye\n"
        text = "require ../../../src/lib/slab.fs\n" + early + "require ../../../src/lib/bounds.fs\n" + late
        self.assertEqual(self.output(text), "-1 -1 x")

    def test_forth_before_the_file_stays_before_it(self):
        """-e before the test, a test's own switch: Gforth takes its own options, as -m, only ahead of that."""
        run = self.run_test("require ../../../src/lib/slab.fs\nof-the-test . bye\n", ("-e", "7 constant of-the-test"))
        self.assertEqual((run.returncode, run.stdout.strip()), (0, "7"), run.stderr)

    LATE = "' slab-push >body @ constant before\n"
    CHANGED = "' slab-push >body @ before <> . bye\n"

    def test_a_load_after_hex_by_include_and_through_a_support_file_counts(self):
        (self.folder / "all.fs").write_text("require ./more.fs\n")
        (self.folder / "more.fs").write_text("include ../../../src/lib/bounds.fs\n")
        for load in ("hex require ../../../src/lib/bounds.fs decimal", "include ../../../src/lib/bounds.fs",
                     "include ./all.fs"):
            with self.subTest(load=load):
                text = f"require ../../../src/lib/slab.fs\n{self.LATE}{load}\n{self.CHANGED}"
                self.assertEqual(self.output(text), "-1")

    def test_a_test_that_includes_a_whole_test_gets_it_in_that_one(self):
        (self.folder / "whole.fs").write_text(f"require ../../../src/lib/slab.fs\n{self.LATE}"
                                              f"require ../../../src/lib/bounds.fs\n{self.CHANGED}")
        self.assertEqual(self.output("include ./whole.fs\n"), "-1")

    def test_none_is_made_after_a_context(self):
        text = ("\\ context-new in a comment is none\nrequire ../../../src/lib/context.fs\ncontext-new throw drop\n"
                "' context-new >body @ constant before\nrequire ../../../src/lib/slab.fs\n"
                "' context-new >body @ before = . next-arg type bye\n")
        self.assertEqual(self.output(text), "-1 x")

    def test_a_file_for_which_no_machine_code_is_made_fails(self):
        for text, why in (("1 . bye\n", "loads no file of src/ before a context-new"),
                          (": c context-new ;\nrequire ../../../src/lib/slab.fs\nbye\n", "loads no file of src/"),
                          ("bye\nrequire ../../../src/lib/slab.fs\n", "ended (exit 0) without it"),
                          ("require ../../../src/lib/slab.fs require ../../../src/lib/bounds.fs\nbye\n",
                           "two loads in a line")):
            with self.subTest(text=text):
                run = self.run_test(text)
                self.assertEqual(run.returncode, 3, run.stdout + run.stderr)
                self.assertIn(why, run.stderr)

    def way(self, *arguments):
        """(exit status, the lines of $LF_WAY_LOG, output) of a run of LeanForth with these arguments."""
        log = self.folder / "ways"
        log.write_text("")
        run = subprocess.run([ROOT / "tests/support/gforth-native.sh", *arguments], cwd=ROOT, stdin=subprocess.DEVNULL,
                             env=dict(os.environ, LF_NATIVE_GFORTH=str(self.fast), LF_WAY_LOG=str(log)),
                             capture_output=True, text=True, timeout=120)
        return run.returncode, log.read_text().splitlines(), run.stdout + run.stderr

    def test_an_entry_of_leanforth_runs_on_machine_code(self):
        good = "tests/author/monoid-slice.ndjson"
        for file in ("src/main.fs", str(ROOT / "src/main.fs")):
            status, ways, out = self.way(file, "-e", "cli-main", "check", "--no-manifest", good)
            self.assertEqual((status, ways), (100, [f"machine code: {file}"]), out)   # 100: the launcher's 0

    def test_what_runs_as_forth_says_so(self):
        plain = "src/main.fs"
        self.assertEqual(self.way(plain, "-e", "cli-main", "--no-machine-code", "--help")[1], [f"forth: asked, {plain}"])
        module = "src/lib/task.fs"
        self.assertEqual(self.way(module, "-e", "bye")[:2], (0, [f"forth: a module, loaded alone, {module}"]))
        self.assertEqual(self.way("-e", "bye")[1], ["forth: no file, none"])
        with tempfile.TemporaryDirectory() as folder:
            driver = Path(folder) / "driver.fs"
            driver.write_text("1 . bye\n")
            self.assertEqual(self.way(str(driver))[1], [f"forth: written by a test, loads src/ later or not at all, {driver}"])
            driver.write_text("require ~+/src/lib/slab.fs\nbye\n")
            self.assertEqual(self.way(str(driver))[1], [f"machine code: {driver}"])
        native = "src/load/check-native.fs"
        self.assertEqual(self.way(native, "--help")[1], [f"forth: its own way, {native}"])
        listed = next(row.split()[0] for row in (ROOT / "tests/ratchets/hosts-excluded.ratchet").read_text().splitlines()
                      if row.split()[1:2] == ["native"])
        self.assertEqual(self.way("-e", "bye", listed)[1], [f"forth: listed, {listed}"])

    def test_the_tests_own_failure_is_kept(self):
        self.assertEqual(self.run_test("require ../../../src/lib/slab.fs\n5 (bye)\n").returncode, 5)


class Waves(unittest.TestCase):
    def test_up_to_sixty_files_are_one_wave(self):
        files = [f"tests/lib/{n:02}.fs" for n in range(tool.WIDE)]
        self.assertEqual(tool.waves(set(files), [], lambda name: 0), [files])
        self.assertEqual(tool.waves(set(), [], lambda name: 0), [])

    def test_a_wide_change_runs_the_changed_files_and_one_of_each_folder_first(self):
        files = {f"tests/lib/{n:02}.fs" for n in range(tool.WIDE)} | {"tests/il/x.fs", "tests/il/sub/y.fs"}
        first, rest = tool.waves(files, ["tests/lib/07.fs", "src/lib/used.fs"],
                                 lambda name: name.endswith(("y.fs", "30.fs")))
        self.assertEqual(first, ["tests/il/sub/y.fs", "tests/lib/07.fs", "tests/lib/30.fs"])
        self.assertEqual(sorted(first + rest), sorted(files))


class Start(unittest.TestCase):
    def test_a_line_that_cannot_be_started_is_a_failure(self):
        with mock.patch.object(tool.subprocess, "run", side_effect=BlockingIOError(11, "try again")), \
                mock.patch.dict(tool.os.environ, LF_START_WAIT="0"):
            failed = tool.run_host(["tests/a.fs"], {"line": {"tests/a.fs"}}, {}, 1, 1)
        self.assertEqual([(name, status) for name, status, _ in failed], [("tests/a.fs", "not started")])


class RealTree(unittest.TestCase):
    def test_the_real_recipes_give_every_unit_file_a_line(self):
        tool.os.chdir(ROOT)
        tier = tool.coverage.load_script("test-tier.py")
        tests = tool.coverage.UnitTests(tier, ["TEST_TIMEOUT=77"])
        lines = tool.lines_of(tests.recipes, lambda line: tier.changed_tests.named_files(line) & set(tests.files))
        self.assertEqual(set().union(*lines.values()), set(tests.files))
        report = [line for line, names in lines.items() if names == {"tests/bridge/report.fs"}]
        self.assertTrue(report and all("-l 1M" in line and "timeout -k 20 77" in line for line in report), report)


if __name__ == "__main__":
    unittest.main()
