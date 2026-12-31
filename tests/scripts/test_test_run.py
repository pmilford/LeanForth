#!/usr/bin/env python3
"""Tests of scripts/test-run.py and of the passes it shares with scripts/tested-tree.py by what a run opened, on
throw-away repositories (tests/scripts/tier_fixture.py). Runner: a clean run and a second one that starts nothing; a
target over its memory limit, once and always; one ended from outside; memory that gets short; a gate that fails; a
stop and what a new start still runs; what a target leaves behind; the command `limit`. Opened: every change that has to make a target
run again (a false reuse is the worst fault of all this), and those that need not.

# inputs: fixtures only
"""
import json
import os
import pathlib
import re
import subprocess
import sys
import unittest

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import tier_fixture  # noqa: E402

ROOT = tier_fixture.ROOT
# The runner with small limits and quick looks, its machine's memory as the test says.
DRIVER = """\
import importlib.util, os, sys
sys.path.insert(0, {scripts!r})
spec = importlib.util.spec_from_file_location("test_run", {scripts!r} + "/test-run.py")
run = importlib.util.module_from_spec(spec)
sys.modules["test_run"] = run
spec.loader.exec_module(run)
run.LEAST_LIMIT, run.WATCH, run.UNKNOWN = 100, 0.1, {{"unit": 20, "e2e": 20}}
run.GRACE = 1
run.account_threads, run.os.getloadavg = (lambda: 1), (lambda: (0, 0, 0))
{patch}
sys.exit(run.main())
"""
# A test program: PROBE_DIR (outside the tree) says what it does; it logs each start.
PROBE = """\
import os, pathlib, signal, subprocess, sys, time
box = pathlib.Path(os.environ["PROBE_DIR"])
with open(box / "started", "a") as log:
    log.write("probe\\n")
def once(name):
    if (box / name).exists():
        (box / name).unlink()
        return True
if (box / "take").exists():
    held = bytearray(int((box / "take").read_text()) << 20)
    held[::4096] = b"x" * len(held[::4096])
    time.sleep(1.5)
if once("slow"):
    time.sleep(3)
if once("die"):
    os.kill(os.getpid(), signal.SIGKILL)
if (box / "fail").exists():
    sys.exit("FAILED: as the box says")
if (box / "stop").exists():
    pathlib.Path((box / "stop").read_text()).touch()
if (box / "deaf").exists():   # a program that ignores SIGTERM with children of its own, the last without the mark
    code = "import signal, sys, time; signal.signal(signal.SIGTERM, signal.SIG_IGN); {}time.sleep(80)"
    child = "import subprocess; [subprocess.Popen([sys.executable, '-c', {!r}, sys.argv[1]], {}) for _ in (1,)]; "
    inner = child.format(code.format(""), "start_new_session=True") + child.format(code.format(""), "env={}")
    subprocess.run([*(box / "deaf").read_text().split(), sys.executable, "-c", code.format(inner), str(box)], check=True)
if (box / "leave").exists():
    pathlib.Path("left.txt").write_text("left")
    pathlib.Path("README.md").write_text("changed")
"""


class Base(unittest.TestCase):
    files = {}

    def setUp(self):
        files = dict(tier_fixture.FILES)
        files[".gitignore"] += "/.claude/worktrees/\n"
        files["Makefile"] = files["Makefile"].replace("test-cli:\n\t$(GFORTH) tests/cli/cli.fs\n",
                                                      "test-cli:\n\tpython3 tests/cli/probe.py\n\t$(NOTE)\n")
        files["Makefile"] += "pre-tier-cheap:\n\t$(NOTE)\n\ttest ! -e $$PROBE_DIR/gate\n"
        files["tests/cli/probe.py"], files["scripts/check-progress.py"] = PROBE, "print('progress stub')\n"
        files.update(self.files)
        self.repo = tier_fixture.Repo(files)
        self.addCleanup(self.repo.close)
        self.box, self.out = pathlib.Path(self.repo.top, "box"), pathlib.Path(self.repo.top, "out")
        self.box.mkdir()
        self.repo.env["PROBE_DIR"] = str(self.box)

    def change(self, files):
        for name, text in files.items():
            self.repo.remove(name) if text is None else self.repo.write(name, text)
        self.repo.commit("change")

    def branch(self):
        self.repo.git("checkout", "-q", "-b", "work")
        self.change({"bin/tool": "#!/bin/sh\n# changed\n"})   # the full tier

    def say(self, name, text=""):
        (self.box / name).write_text(str(text))

    def starts(self):
        log = self.box / "started"
        return len(log.read_text().splitlines()) if log.exists() else 0

    def run_all(self, *more, patch="", code=0):
        driver = pathlib.Path(self.repo.top, "driver.py")
        driver.write_text(DRIVER.format(scripts=str(ROOT / "scripts"), patch=patch))
        run = self.repo.run(sys.executable, str(driver), "run", str(self.out), "--spare", "1", *more)
        self.assertEqual(run.returncode, code, run.stdout + run.stderr)
        return run.stdout

    def job(self, name):
        [job] = [j for j in json.loads((self.out / "status.json").read_text())["jobs"] if j["job"] == name]
        return job

    def recorded(self, target):
        found = [json.loads(p.read_text()) for p in self.repo.records.glob("*.json")]
        return [r for r in found if target in r["covers"]]


class Runner(Base):
    def setUp(self):
        super().setUp()
        self.branch()

    def test_all_pass_and_a_second_start_runs_nothing(self):
        out = self.run_all()
        self.assertRegex(out, r"END \w+: \d+ passed, ")
        self.assertIn("make tier on", out)
        starts, logged = self.starts(), len(self.repo.logged())
        self.assertGreater(starts, 0)
        self.assertRegex(self.run_all(), r" 0 jobs at")
        self.assertEqual((self.starts(), len(self.repo.logged())), (starts, logged))
        self.change({"tests/cli/probe.py": PROBE + "# changed\n"})
        self.run_all()
        self.assertGreater(self.starts(), starts, "a changed input runs again")

    def test_over_its_limit_once_then_with_twice_the_limit(self):
        self.say("take", 130)
        out = self.run_all()
        self.assertIn("over its limit of 100 MB; once more with 200 MB", out)
        self.assertEqual((self.job("test-cli@forth")["state"], self.job("test-cli@forth")["tries"]), ("passed", 2))
        usage = json.loads((self.repo.records.parent / "test-usage.json").read_text())
        self.assertGreater(usage["test-cli@forth"]["peaks"][-1], 120)

    def test_over_its_limit_always(self):
        self.say("take", 450)
        out = self.run_all(code=1)
        self.assertIn("failed: test-cli@forth: over its limit of 200 MB", out)
        self.assertEqual(self.job("test-cli@forth")["tries"], 2)
        self.assertEqual(self.recorded("test-cli"), [])
        self.assertEqual(self.job("reference-core@forth")["state"], "passed", "the others still run")

    def test_ended_from_outside_is_unsteady(self):
        self.say("die")
        out = self.run_all(code=1)
        self.assertRegex(out, r"unsteady: test-cli@\w+: failed before: exit 2")

    def test_a_failure_is_tried_twice_and_never_recorded(self):
        self.say("fail")
        out = self.run_all(code=1)
        self.assertIn("FAILED: as the box says", self.job("test-cli@forth")["why"])
        self.assertEqual((self.job("test-cli@forth")["tries"], self.recorded("test-cli")), (2, []))
        self.assertNotIn("make tier on", out)

    def test_linux_ended_a_process_and_the_test_passed_all_the_same(self):
        out = self.run_all(patch="count = iter([0, 1] + [1] * 9999); run.ended_by_linux = lambda: next(count)")
        self.assertIn("put back: Linux ended a process", out)
        self.assertNotIn("unsteady", out)

    def test_memory_gets_short(self):
        self.say("slow")
        patch = """
real = run.available
def short():
    if os.path.exists(os.environ["PROBE_DIR"] + "/started") and not os.path.exists(os.environ["PROBE_DIR"] + "/told"):
        if sys._getframe(1).f_code.co_name == "watch":
            open(os.environ["PROBE_DIR"] + "/told", "w").close()
            return -1
    return real()
run.available = short"""
        out = self.run_all("--slots", "1", patch=patch)
        self.assertRegex(out, r"waits +test-cli@\w+ .*put back: only \d+ MB were free")
        self.assertRegex(out, r"END \w+: \d+ passed, ")

    def test_a_job_waits_for_memory(self):
        patch = "looks = iter([5] * 3); run.available = lambda: next(looks, 30000)"
        self.assertIn("waits  memory: ", self.run_all(patch=patch))

    def test_a_failed_gate_keeps_the_long_ones_back(self):
        self.say("gate")
        self.run_all(code=1)
        self.assertEqual((self.job("pre-tier-cheap@gate")["state"], self.job("test-cli@forth")["state"]), ("failed", "waits"))
        self.assertEqual((self.starts(), self.job("test-lib@forth")["state"]), (0, "passed"))
        self.run_all("--go-on", code=1)
        self.assertGreater(self.starts(), 0)

    def test_stopped_and_begun_again(self):
        self.say("stop", self.out / "STOP")
        self.assertIn("stopped: OUT/STOP", self.run_all("--slots", "1", code=75))
        ran = self.repo.logged()
        (self.out / "STOP").unlink()
        (self.box / "stop").unlink()
        self.run_all("--slots", "1")
        self.assertTrue(ran and self.repo.logged()[len(ran):], "something ran before the stop, something after it")
        for line in ("check-docs", "mutants-check tests/mutants/faults.toml"):   # on Gforth and on gforth-fast
            self.assertEqual(self.repo.logged().count(line), 2, "nothing runs a second time")

    def test_what_a_target_leaves_is_set_aside(self):
        self.say("leave")
        out = self.run_all(code=1)
        self.assertIn("it left README.md, left.txt", out)
        self.assertEqual(self.recorded("test-cli"), [], "a run that changed the tree is no pass")
        self.assertEqual({p.name for p in (self.out / "left").rglob("*") if p.is_file()}, {"README.md", "left.txt"})
        for slot in (self.repo.path / ".claude/worktrees").glob("test-slot-*[!k]"):
            self.assertEqual((slot / "README.md").read_text(), "# stub\n")

    def test_uncommitted_changes_are_refused(self):
        self.repo.write("bin/tool", "other\n")
        self.run_all(code=3)

    def test_limit(self):
        def limited(megabytes, code):
            run = self.repo.script("test-run.py", "limit", str(megabytes), "--spare", "1", "--", sys.executable, "-c",
                                   "import time; b = bytearray(150 << 20); time.sleep(3)")
            self.assertEqual(run.returncode, code, run.stderr)
            return run.stderr
        self.assertIn("ENDED: over its limit of 80 MB", limited(80, 137))
        self.assertRegex(limited(1000, 0), r"peak 1[5-9]\d MB")


class Late(Base):
    """A job that hangs: ended with all its processes, told as late, never a pass."""

    def setUp(self):
        super().setUp()
        self.branch()

    def left(self):
        """The processes of the probe that still run: each has the box's name among its arguments."""
        found = []
        for command in pathlib.Path("/proc").glob("[0-9]*/cmdline"):
            try:
                if str(self.box).encode() in command.read_bytes().split(b"\0"):
                    found.append(command.parent.name)
            except OSError:
                pass   # it has ended
        return found

    def late(self, patch=""):
        out = self.run_all("--only", "test-cli@forth", patch=patch, code=1)
        self.assertEqual((self.job("test-cli@forth")["state"], self.job("test-cli@forth")["tries"]), ("late", 2), out)
        self.assertEqual((self.recorded("test-cli"), self.left(), self.starts()), ([], [], 2))
        return out

    def test_a_deaf_child_under_a_timeout_without_kill(self):
        self.say("deaf", "timeout 1")
        self.assertIn("late: its time limit was over and it did not end", self.late())

    def test_a_deaf_child_under_a_timeout_that_kills(self):
        self.change({"Makefile": self.repo.path.joinpath("Makefile").read_text().replace(
            "\tpython3 tests/cli/probe.py", "\ttimeout -k 1 2 python3 tests/cli/probe.py")})
        self.say("deaf", "env")
        self.assertIn("test-cli@forth: exit 2", self.late())

    def test_a_deaf_child_without_any_limit(self):
        self.say("deaf", "env")
        self.assertIn("late: still running after 2 s", self.late("run.LONGEST = 2; run.Job.patience = lambda job: 2"))

    def test_how_long_a_job_may_take(self):
        said = "import types; j = types.SimpleNamespace(way='forth', failures=0, seconds={}); print(run.Job.patience(j)); sys.exit(1)"
        for seconds, most in ((None, 18000), (10, 1800), (1000, 8000), (9000, 18000)):
            with self.subTest(seconds=seconds):
                self.assertIn(f"{most}\n", self.run_all(patch=said.format(seconds), code=1))

    def test_every_time_limit_of_the_makefile_ends_in_sigkill(self):
        text = (ROOT / "Makefile").read_text(encoding="utf-8")
        self.assertRegex(text, r"\btimeout -k 20 \$\(TEST_TIMEOUT\)")
        self.assertEqual([line for line in text.splitlines() if not line.startswith("#")
                          and re.search(r"(?<![-\w])timeout (?!-k \d)", line)], [])


class EveryStart(Base):
    """What every start of Gforth reads and no digest names (test-tier.py's EVERY_START)."""
    files = {"scripts/gforth-options": "-r 1M\n"}

    def test_other_options_void_every_pass(self):
        lookup = ("tested-tree.py", "lookup", "--", "make", "test-lib")
        self.assertEqual(self.repo.script("tested-tree.py", "record", "--", "make", "test-lib", "test-core").returncode, 0)
        self.change({"src/program/p.fs": ": p 2 ;\n"})
        self.assertEqual(self.repo.script(*lookup).returncode, 0)
        self.change({"scripts/gforth-options": "-r 2M\n"})
        self.assertEqual(self.repo.script(*lookup).returncode, 1)


class Opened(Base):
    """reference-front as a program that opens one file, lists one folder and leaves the rest of the tree alone."""
    files = {"tests/front/check_front.py": 'import os\nopen("tests/front/data.txt").read()\nos.listdir("tests/listed")\n'
                                           'top = "te" + "sts"\nos.listdir(top + os.sep + "un" + "named")\n'
                                           'open(os.sep.join([top, "lib", "un" + "named.txt"])).read()\n'
                                           'os.path.exists("tests/front/" + "la" + "te.txt")\n'
                                           'if os.path.exists("tests/front/switch.txt"):\n    print("switched")\n',
             "tests/listed/one.txt": "one\n", "tests/unnamed/one.txt": "one\n", "tests/lib/unnamed.txt": "one\n",
             "tests/front/unread.txt": "never opened\n"}

    def setUp(self):
        super().setUp()
        self.assertEqual(self.tool("record").returncode, 0)

    def tool(self, action, *more, **env):
        return self.repo.script("tested-tree.py", action, "--", "make", "reference-front", *more, **env)

    def assertCounts(self, counts, *more, **env):
        run = self.tool("lookup", *more, **env)
        self.assertEqual(run.returncode, 0 if counts else 1, run.stdout + run.stderr + self.tool("why", *more, **env).stdout)

    def test_what_it_never_opened(self):
        self.change({"tests/front/unread.txt": "changed\n", "src/main.fs": "\\ changed\n", "./docs/A.md": "# other\n"})
        self.assertCounts(True)
        self.assertIn("nothing it opened changed", self.tool("lookup").stdout)

    def test_a_file_it_opened(self):
        self.change({"tests/front/data.txt": "changed\n"})
        self.assertCounts(False)

    def test_a_file_and_a_folder_whose_names_no_text_shows(self):
        for path in ("tests/lib/unnamed.txt", "tests/unnamed/two.txt"):
            with self.subTest(path=path):
                self.change({path: "changed\n"})
                self.assertCounts(False)
                self.assertEqual(self.tool("record").returncode, 0)

    def test_its_program(self):
        self.change({"tests/front/check_front.py": "pass\n"})
        self.assertCounts(False)

    def test_a_new_file_that_it_asks_for(self):
        for path in ("tests/front/switch.txt", "tests/front/late.txt"):
            with self.subTest(path=path):
                self.change({path: "on\n"})
                self.assertCounts(False)
                self.assertEqual(self.tool("record").returncode, 0)

    def test_a_new_file_in_a_folder_it_lists(self):
        self.change({"tests/listed/two.txt": "two\n"})
        self.assertCounts(False)

    def test_a_new_folder_in_a_folder_it_lists(self):
        self.change({"tests/listed/new/three.txt": "three\n"})
        self.assertCounts(False)

    def test_a_deleted_file(self):
        self.change({"tests/front/unread.txt": None})
        self.assertCounts(False)

    def test_its_recipe(self):
        text = self.repo.path.joinpath("Makefile").read_text()
        self.change({"Makefile": text.replace("python3 tests/front/check_front.py", "python3 -B tests/front/check_front.py")})
        self.assertCounts(False)

    def test_a_limit_that_ends_in_sigkill(self):
        text = self.repo.path.joinpath("Makefile").read_text()
        run = "\t{}python3 tests/front/check_front.py"
        self.change({"Makefile": text.replace(run.format(""), run.format("timeout 60 "))})
        self.assertEqual(self.tool("record").returncode, 0)
        self.change({"Makefile": text.replace(run.format(""), run.format("timeout -k 20 60 "))})
        self.assertCounts(True)
        self.change({"Makefile": text.replace(run.format(""), run.format("timeout -k 20 61 "))})
        self.assertCounts(False)

    def test_another_recipe(self):
        text = self.repo.path.joinpath("Makefile").read_text()
        self.change({"Makefile": text.replace("tests/lib/a.fs", "tests/lib/a.fs --more")})
        self.assertCounts(True)

    def test_the_table_of_classes_which_make_reads(self):
        self.change({"tests/ratchets/test-classes.ratchet": tier_fixture.CLASSES + "test-more unit\n"})
        self.assertCounts(True)
        self.change({"tests/front/check_front.py": 'open("tests/ratchets/test-classes.ratchet").read()\n'})
        self.assertEqual(self.tool("record").returncode, 0)
        self.change({"tests/ratchets/test-classes.ratchet": tier_fixture.CLASSES})
        self.assertCounts(False)

    def test_a_variable_and_its_own_value(self):
        self.change({"src/main.fs": "\\ changed\n"})
        self.assertCounts(True, "BASE=main")
        self.assertCounts(False, "BASE=other")

    def test_the_environment(self):
        self.change({"tests/front/unread.txt": "changed\n"})   # else the digest of all it might read decides
        self.assertCounts(False, LF_SOMETHING="1")
        self.assertCounts(True, LF_TIMING_LOG="/elsewhere")

    def test_a_program_that_asks_git(self):
        self.change({"tests/front/check_front.py": 'import subprocess\nsubprocess.run(["git", "ls-files"])\n'})
        self.assertEqual(self.tool("record").returncode, 0)
        self.change({"src/main.fs": "\\ changed\n"})
        self.assertCounts(False)

    def test_a_file_that_git_does_not_track(self):
        self.change({"tests/front/check_front.py": 'open("scratch.pyc").read()\n', ".gitignore": tier_fixture.FILES[".gitignore"] + "*.pyc\n"})
        self.repo.write("scratch.pyc", "made elsewhere")
        self.assertEqual(self.tool("record").returncode, 0)
        self.assertIn("scratch.pyc", self.recorded("reference-front")[-1]["opened"].get("unknown", [""])[0]
                      or self.recorded("reference-front")[0]["opened"].get("unknown", [""])[0])


if __name__ == "__main__":
    unittest.main()
