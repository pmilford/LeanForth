#!/usr/bin/env python3
"""Tests of scripts/test-run.py and of the passes it shares with scripts/tested-tree.py by what a run opened, on
throw-away repositories (tests/scripts/tier_fixture.py). Runner: a clean run and a second one that starts nothing; a
target over its memory limit, once and always; one ended from outside; memory that gets short; a gate that fails; a
stop and what a new start still runs; what a target leaves behind; the command `limit`. Late, Signals: no process outlives
its job or the runner, however that ended; a slot in use. Rests: data and programs outside the tree, the environment. Opened: every change that has to make a target
run again (a false reuse is the worst fault of all this), and those that need not.

# inputs: fixtures only
"""
import json
import os
import pathlib
import re
import signal
import subprocess
import sys
import time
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

    def run_all(self, *more, patch="", code=0, **env):
        driver = pathlib.Path(self.repo.top, "driver.py")
        driver.write_text(DRIVER.format(scripts=str(ROOT / "scripts"), patch=patch))
        run = self.repo.run(sys.executable, str(driver), "run", str(self.out), "--spare", "1", *more, **env)
        self.assertEqual(run.returncode, code, run.stdout + run.stderr)
        return run.stdout

    def left(self):
        """The processes of the probe that still run: each has the box's name among its arguments."""
        found = []
        for command in pathlib.Path("/proc").glob("[0-9]*/cmdline"):
            try:
                if str(self.box).encode() in command.read_bytes().split(b"\0"):
                    found.append(int(command.parent.name))
            except OSError:
                pass   # it has ended
        return found

    def until(self, what, seconds=30):
        """Wait until WHAT() holds; whether it came to that."""
        end = time.monotonic() + seconds
        while not what() and time.monotonic() < end:
            time.sleep(0.05)
        return what()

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

    def test_the_times_of_another_runner_stay(self):
        usage = self.repo.records.parent / "test-usage.json"
        self.repo.env["USAGE"] = str(usage)
        patch = """
import json
real = run.Queue.keep_usage
def keep(self, job, passed):
    known = run.read_usage(os.environ["USAGE"])
    known.setdefault("other@forth", {"seconds": 7})
    with open(os.environ["USAGE"], "w") as stream:
        json.dump(known, stream)
    real(self, job, passed)
run.Queue.keep_usage = keep"""
        self.run_all("--only", "test-lib@forth", patch=patch)
        self.assertEqual(json.loads(usage.read_text())["other@forth"], {"seconds": 7})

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
real = run.bounded_run.available
def short():
    if os.path.exists(os.environ["PROBE_DIR"] + "/started") and not os.path.exists(os.environ["PROBE_DIR"] + "/told"):
        if sys._getframe(1).f_code.co_name == "watch":
            open(os.environ["PROBE_DIR"] + "/told", "w").close()
            return -1
    return real()
run.bounded_run.available = short"""
        out = self.run_all("--slots", "1", patch=patch)
        self.assertRegex(out, r"waits +test-cli@\w+ .*put back: only \d+ MB were free")
        self.assertRegex(out, r"END \w+: \d+ passed, ")

    def test_a_job_waits_for_memory(self):
        patch = "looks = iter([5] * 3); run.bounded_run.available = lambda: next(looks, 30000)"
        self.assertIn("waits  memory: ", self.run_all(patch=patch))

    def test_a_failed_gate_keeps_the_long_ones_back(self):
        self.say("gate")
        self.run_all(code=1)
        self.assertEqual((self.job("pre-tier-cheap@gate")["state"], self.job("test-cli@forth")["state"]), ("failed", "waits"))
        self.assertEqual((self.starts(), self.job("test-lib@forth")["state"]), (0, "passed"))
        self.run_all("--go-on", code=1)
        self.assertGreater(self.starts(), 0)

    def test_the_cheap_checks_left_out_are_told_and_asked_again(self):
        self.say("gate")
        self.assertIn("the cheap checks were NOT RUN", self.run_all("--no-gates"))
        self.assertIn("failed: pre-tier-cheap@gate", self.run_all(code=1), "nothing else is left to run")
        (self.box / "gate").unlink()
        self.assertNotIn("NOT RUN", self.run_all())

    def test_what_no_target_holds_stays_with_the_whole_command(self):
        out = self.run_all("--list", patch="real = run.tested.Make.built\n"
                           "run.tested.Make.built = lambda make, units: real(make, units) - ({'test-cli'} if units == ['test-cli'] else set())")
        self.assertRegex(out, r"test@forth .*: make test ")
        self.assertNotIn("test@forth", self.run_all("--list"))

    def test_make_tier_at_the_end_fails(self):
        self.assertIn(": exit 3", self.run_all(patch="run.tested.main = lambda argv: 3", code=1))

    def test_nothing_is_left_to_make_tier(self):
        patch = "real, calls = run.tested.lookup, []\ndef lookup(*a, **k):\n    calls.append(1)\n    return real(*a, **k)\n" \
                "def end(self):\n    loop(self)\n    run.tested.load_records = lambda: []\nloop, run.Queue.loop = run.Queue.loop, end"
        out = self.run_all(patch=patch, code=1)
        self.assertIn("NOT CLEAN: no pass counts for ", out)
        self.assertNotIn("make tier on", out)

    def test_short_of_threads_while_the_test_ran(self):
        self.change({"tests/cli/probe.py": PROBE + "print('fork: Resource temporarily unavailable, as expected')\n"})
        out = self.run_all("--only", "test-cli@forth")
        self.assertNotIn("put back", out, "some tests print these words on purpose")
        # Short at the end of every try, as the run asks then (a job can end before the queue's watch has looked).
        self.change({"src/main.fs": "\\ changed\n", "tests/cli/probe.py": PROBE + "print('Resource temporarily unavailable')\n"})
        before = self.recorded("test-cli")
        out = self.run_all("--only", "test-cli@forth", patch="""
run.account_threads = lambda: 9999 if sys._getframe(1).f_code.co_name == "start" else 1""", code=1)
        self.assertIn("put back: the limit of threads", out)
        self.assertEqual(self.recorded("test-cli"), before, "no pass")
        # Short once while it ran, seen by the watch, and no more at its end.
        self.say("slow")
        out = self.run_all("--only", "test-cli@forth", patch="""
seen = []
def threads():
    if seen or sys._getframe(1).f_code.co_name != "watch" or not os.path.exists(os.environ["PROBE_DIR"] + "/started"):
        return 1
    seen.append(True)
    return 9999
run.account_threads = threads""")
        self.assertEqual(out.count("put back: the limit of threads"), 1, out)

    def test_stopped_and_begun_again(self):
        self.say("stop", self.out / "STOP")
        self.assertIn("stopped: OUT/STOP", self.run_all("--slots", "1", code=75))
        ran = self.repo.logged()
        (self.box / "stop").unlink()
        self.run_all("--slots", "1")   # (it takes OUT/STOP away itself)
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
        def limited(megabytes, code, *before):
            run = self.repo.script("test-run.py", "limit", str(megabytes), "--spare", "1", "--", *before, sys.executable, "-c",
                                   "import time; b = bytearray(150 << 20); time.sleep(3)")
            self.assertEqual(run.returncode, code, run.stderr)
            return run.stderr
        self.assertIn("ENDED: over its limit of 80 MB", limited(80, 137))
        self.assertIn("ENDED: over its limit of 80 MB", limited(80, 137, "env", "-i"), "without the mark in its environment")
        self.assertRegex(limited(1000, 0), r"peak 1[5-9]\d MB")


class Late(Base):
    """A job that hangs: ended with all its processes, told as late, never a pass."""

    def setUp(self):
        super().setUp()
        self.branch()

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


class Signals(Base):
    """The runner and `limit` ended by a signal: nothing of theirs goes on, and no other run uses their worktree."""

    def setUp(self):
        super().setUp()
        self.branch()
        self.say("deaf", "env")

    def begin(self, *argv):
        """The command in the background, once the probe's three deaf processes run."""
        self.log = open(pathlib.Path(self.repo.top, "run.out"), "w+")
        self.addCleanup(self.log.close)
        process = subprocess.Popen([sys.executable, *argv], cwd=self.repo.path, env=self.repo.env, stdout=self.log, stderr=self.log)
        self.addCleanup(lambda: process.poll() is None and process.kill())
        self.assertTrue(self.until(lambda: len(self.left()) >= 3), pathlib.Path(self.log.name).read_text())
        return process

    def runner(self):
        driver = pathlib.Path(self.repo.top, "driver.py")
        driver.write_text(DRIVER.format(scripts=str(ROOT / "scripts"), patch=""))
        return self.begin(str(driver), "run", str(self.out), "--spare", "1", "--only", "test-cli@forth")

    def test_the_runner_is_killed(self):
        self.runner().kill()
        self.assertTrue(self.until(lambda: not self.left(), 10), self.left())
        (self.box / "deaf").unlink()
        self.run_all("--only", "test-cli@forth")

    def test_a_second_signal_ends_the_jobs(self):
        for first in (signal.SIGTERM, signal.SIGHUP):
            with self.subTest(first=first.name):
                process = self.runner()
                process.send_signal(first)
                time.sleep(1)
                self.assertGreaterEqual(len(self.left()), 3, "the first signal waits for what runs")
                process.send_signal(first)
                self.assertEqual(process.wait(15), 75)
                self.assertEqual((self.left(), self.recorded("test-cli")), ([], []))
                self.assertEqual(self.job("test-cli@forth")["state"], "waits")

    def test_the_terminal_is_gone(self):
        (self.box / "deaf").unlink()
        self.say("slow")
        reading, writing = os.pipe()
        driver = pathlib.Path(self.repo.top, "driver.py")
        driver.write_text(DRIVER.format(scripts=str(ROOT / "scripts"), patch=""))
        process = subprocess.Popen([sys.executable, str(driver), "run", str(self.out), "--spare", "1", "--only", "test-cli@forth"],
                                   cwd=self.repo.path, env=self.repo.env, stdout=writing, stderr=writing)
        os.close(writing)
        os.close(reading)
        self.assertEqual(process.wait(60), 0)
        self.assertIn("END ", (self.out / "run.log").read_text())

    def test_limit_takes_its_command_with_it(self):
        for number in (signal.SIGTERM, signal.SIGHUP, signal.SIGINT, signal.SIGKILL):
            with self.subTest(number=number.name):
                process = self.begin(str(ROOT / "scripts/test-run.py"), "limit", "500", "--spare", "1", "--",
                                     sys.executable, str(self.repo.path / "tests/cli/probe.py"))
                process.send_signal(number)
                self.assertEqual(process.wait(15), -9 if number == signal.SIGKILL else 137)
                self.assertTrue(self.until(lambda: not self.left(), 10), self.left())

    def test_a_run_beside_another_has_its_own_slots(self):
        self.repo.git("branch", "-q", "other")
        folder = self.repo.path / ".claude/worktrees"
        folder.mkdir(parents=True)
        code = "import fcntl, sys; f = open(sys.argv[1], 'a'); fcntl.flock(f, fcntl.LOCK_EX); print('held', flush=True); sys.stdin.read()"
        other = subprocess.Popen([sys.executable, "-c", code, str(folder / "test-slot-plan.lock")], stdout=subprocess.PIPE, stdin=subprocess.PIPE)
        try:
            self.assertEqual(other.stdout.readline(), b"held\n")
            self.run_all("--list", code=3)
            self.run_all("--only", "test-lib@forth", "--name", "push-slot")
            self.assertEqual(sorted(p.name for p in folder.iterdir() if p.is_dir()), ["push-slot-1", "push-slot-plan"])
        finally:
            other.communicate()

    def test_a_worktree_in_use(self):
        (self.box / "deaf").unlink()
        self.run_all("--only", "test-cli@forth")
        self.change({"tests/cli/probe.py": PROBE + "# changed\n"})
        folder = self.repo.path / ".claude/worktrees"
        other = subprocess.Popen(["sleep", "60"], cwd=folder / "test-slot-1/tests")   # a process that no mark shows
        try:
            self.assertIn(f"test-slot-1 is in use by the processes [{other.pid}]", self.run_all("--only", "test-cli@forth"))
        finally:
            other.kill()
            other.wait()
        self.assertTrue((folder / "test-slot-2").is_dir())
        self.change({"tests/cli/probe.py": PROBE + "# again\n"})
        code = "import fcntl, sys, time; f = open(sys.argv[1]); fcntl.flock(f, fcntl.LOCK_EX); print(1, flush=True); time.sleep(60)"
        other = subprocess.Popen([sys.executable, "-c", code, str(folder / "test-slot-1.lock")], stdout=subprocess.PIPE)
        try:
            other.stdout.readline()
            self.assertIn("test-slot-1 is in use by another run", self.run_all("--only", "test-cli@forth"))
        finally:
            other.kill()
            other.wait()
            other.stdout.close()

    def test_what_a_dead_runner_left_is_ended_first(self):
        """Its guard has died with it: the mark in the lock file tells the next runner."""
        (self.box / "deaf").unlink()
        self.run_all("--only", "test-cli@forth")
        self.change({"tests/cli/probe.py": PROBE + "# changed\n"})
        folder = self.repo.path / ".claude/worktrees"
        (folder / "test-slot-1.lock").write_text("lf-run-dead")
        other = subprocess.Popen(["sleep", "60"], cwd=folder / "test-slot-1", env={**self.repo.env, "LF_RUN_MARK": "lf-run-dead.1"})
        self.assertNotIn("in use", self.run_all("--only", "test-cli@forth"))
        self.assertEqual(other.wait(5), -9)


class Rests(Base):
    """What a pass rests on beside the tree: the seeds, the installed programs, Mathlib, the environment."""

    def setUp(self):
        super().setUp()
        seed = pathlib.Path(self.repo.top, "seed")
        seed.mkdir()
        (seed / "lean.seed").write_text("old")
        self.seed = seed / "lean.seed"
        makefile = self.repo.path.joinpath("Makefile").read_text()
        self.change({"Makefile": f"SEED ?= {seed}\nMATHLIB ?= {self.repo.top}\n" + makefile})
        self.branch()

    def once(self, **env):
        return self.repo.script("tested-tree.py", "once", "--", "make", "test-lib", **env).stdout

    def assertAgain(self, said, **env):
        """The next call runs the target and says why; the one after it does not."""
        why = self.repo.script("tested-tree.py", "why", "--", "make", "test-lib", **env).stdout
        self.assertIn(said, why)
        self.assertNotIn("already passed", self.once(**env))
        self.assertIn("already passed", self.once(**env))

    def test_the_same_tree_on_other_data(self):
        self.once()
        self.assertIn("already passed", self.once())
        self.seed.write_text("new")
        self.assertAgain("changed outside the tree: seeds/lean.seed")
        os.utime(self.seed, ns=(1, 1))   # the same size, another time
        self.assertAgain("changed outside the tree: seeds/lean.seed")
        self.seed.with_name("std.seed").write_text("one more")
        self.assertAgain("changed outside the tree: seeds/std.seed")
        olean = pathlib.Path(self.repo.top, ".lake/build/lib/lean/Mathlib.olean")
        olean.parent.mkdir(parents=True)
        olean.write_text("built")
        self.assertAgain("changed outside the tree: Mathlib/Mathlib.olean")
        for variable, name in (("HAND_SNAPSHOT", "init-eqns.lfsn"), ("HAND_ELAB", "init-eqns.elab.ndjson"), ("INIT_SNAPSHOT", "init-1.lfsn")):
            text = self.repo.path.joinpath("Makefile").read_text()
            self.change({"Makefile": f"{variable} ?= {self.repo.top}/{name}\n" + text})
            self.once()
            pathlib.Path(self.repo.top, name).write_text("made again")
            self.assertAgain(f"data/{variable}/{name}")   # (records of one time: an older one may be told, with more)
        gforth = self.repo.path / ".tools/gforth-1.0.2/bin/gforth"
        os.utime(gforth, ns=(5, 5))
        self.assertAgain("changed outside the tree: Gforth/gforth")

    def test_another_program_on_the_path(self):
        self.once()
        folder = pathlib.Path(self.repo.top, "programs")
        folder.mkdir()
        (folder / "node").write_text("#!/bin/sh\n")
        (folder / "node").chmod(0o755)
        self.assertAgain("changed outside the tree: PATH/node", PATH=f"{folder}:{os.environ['PATH']}")

    def test_the_same_tree_in_another_environment(self):
        self.once()
        self.assertAgain("the environment is another", LF_SKIP="1")
        self.assertIn("already passed", self.once(), "the first pass still stands")
        self.assertIn("already passed", self.once(UNREAD_BY_ALL="1"))
        self.change({"scripts/other.py": 'import os\nos.environ.get("UNREAD_BY_ALL")\n'})
        self.once()
        self.assertAgain("the environment is another", UNREAD_BY_ALL="1")

    def test_a_record_that_does_not_say_it(self):
        self.once()
        [path] = [p for p in self.repo.records.glob("*.json")]
        for key in ("outside", "environment"):
            entry = json.loads(path.read_text())
            del entry[key]
            path.write_text(json.dumps(entry))
            self.assertNotIn("already passed", self.once())
            [path] = [p for p in self.repo.records.glob("*.json") if {"outside", "environment"} <= json.loads(p.read_text()).keys()]

    def test_data_that_change_while_the_test_runs(self):
        self.change({"tests/cli/probe.py": f"open({str(self.seed)!r}, 'a').write('more')\n"})
        out = self.repo.script("tested-tree.py", "record", "--", "make", "test-cli")
        self.assertEqual(out.returncode, 3, out.stdout + out.stderr)
        self.assertIn("changed outside the tree: seeds/lean.seed (during the run)", out.stderr)
        self.assertEqual(self.recorded("test-cli"), [])

    def test_the_runner(self):
        out = self.run_all()
        self.assertRegex(out, r"outside the tree: .*seeds/lean.seed 3")
        self.assertNotIn("NO SEEDS", out)
        self.seed.write_text("new one")
        self.assertRegex(self.run_all(), r" [1-9]\d* jobs at")
        self.assertRegex(self.run_all(), r" 0 jobs at")
        self.seed.unlink()
        self.assertIn(", NO SEEDS", self.run_all("--list"))
        ending = "def end(self):\n    loop(self)\n    open({!r}, 'a').write('x')\nloop, run.Queue.loop = run.Queue.loop, end"
        self.assertIn("NOT CLEAN, changed outside the tree: seeds/lean.seed (during the run)",
                      self.run_all("--only", "test-lib@", patch=ending.format(str(self.seed)), code=1))


class Beside(Base):
    """Data beside the tree that a recipe names: the seeds in the main checkout, and a built Mathlib. A pass of a worktree counts
    in the main checkout, and the other way round, until they change."""

    def setUp(self):
        super().setUp()
        self.seed = self.repo.path / ".claude/work/seed/lean.seed"
        self.library = self.repo.path / ".tools/mathlib/mathlib4"
        for file in (self.seed, self.library / "Mathlib/Logic.lean", self.library / ".git/index"):
            file.parent.mkdir(parents=True)
            file.write_text("old")
        makefile = self.repo.path.joinpath("Makefile").read_text()
        rule = "reference-front:\n\tpython3 tests/front/check_front.py"
        self.assertIn(rule, makefile)
        self.change({"Makefile": "CHECKOUT := $(patsubst %/.git,%,$(shell git rev-parse --path-format=absolute --git-common-dir))\n"
                                 "SEED ?= $(CHECKOUT)/.claude/work/seed\nMATHLIB ?= $(CHECKOUT)/.tools/mathlib/mathlib4\n"
                                 + makefile.replace(rule, f'{rule} $(SEED) "$(MATHLIB)" $(CURDIR)/tests')})
        self.tree = pathlib.Path(self.repo.top, "worktree")
        self.repo.git("worktree", "add", "-q", "--detach", str(self.tree))

    def tool(self, action, where, when="2099-01-01 00:00:00"):
        return subprocess.run([sys.executable, str(ROOT / "scripts/tested-tree.py"), action, "--", "make", "reference-front",
                               f"GFORTH={self.repo.path}/.tools/gforth-1.0.2/bin/gforth",
                               f"LEAN={self.repo.path}/.tools/elan/toolchains/leanprover--lean4---v4.35.0/bin/lean"],
                              cwd=where, env={**self.repo.env, "LF_TESTED_NOW": when}, capture_output=True, text=True)

    def recorded_in(self, where, **when):
        """A pass recorded in WHERE, and a page since, so that it is no pass of the same tree."""
        run = self.tool("record", where, **when)
        self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
        page = self.repo.path / "./docs/A.md"
        self.change({"./docs/A.md": (page.read_text() if page.exists() else "") + "# a page\n"})
        self.repo.git("-C", str(self.tree), "checkout", "-q", "--detach", "main")

    def assertCounts(self, where, why=None):
        run, told = self.tool("lookup", where), self.tool("why", where).stdout
        self.assertEqual(run.returncode, 1 if why else 0, run.stdout + run.stderr + told)
        self.assertIn(why or "every target has a pass", told)

    def test_a_pass_of_a_worktree_counts_in_the_main_checkout(self):
        self.recorded_in(self.tree)
        self.assertCounts(self.repo.path)
        self.assertCounts(self.tree)
        self.seed.write_text("another")
        self.assertCounts(self.repo.path, "changed outside the tree: seeds/lean.seed")

    def test_and_the_other_way_round(self):
        self.recorded_in(self.repo.path)
        self.assertCounts(self.tree)
        other = self.repo.path / ".claude/work/other"
        other.mkdir()
        (other / "lean.seed").write_text("old")
        self.change({"Makefile": self.repo.path.joinpath("Makefile").read_text().replace("/work/seed\n", "/work/other\n")})
        self.assertCounts(self.repo.path, "changed outside the tree: seeds/lean.seed")

    def test_other_data_in_the_main_checkout_are_other_data(self):
        """Two folders with the same seeds in them, the files' times too: the recipe tells them apart, in both layouts."""
        self.recorded_in(self.tree)
        other = self.repo.path / ".claude/work/other/lean.seed"
        other.parent.mkdir()
        os.link(self.seed, other)
        self.change({"Makefile": self.repo.path.joinpath("Makefile").read_text().replace("/work/seed\n", "/work/other\n")})
        self.assertCounts(self.repo.path, "its recipe or a variable that make exports changed")

    def test_a_file_of_mathlib_changed(self):
        self.recorded_in(self.tree, when="2000-01-01 00:00:00")   # before the files were written
        self.assertCounts(self.repo.path, "its recipe reads files outside the checkout")

    def test_a_recipe_that_names_more_than_mathlib(self):
        """Beside the folder, or up and out of it: nobody looks there, so the target runs again."""
        makefile = self.repo.path.joinpath("Makefile").read_text()
        for day, name in enumerate(("$(MATHLIB)-other", "$(MATHLIB)/../other.txt", "$(MATHLIB)/Mathlib/../../other.txt"), 1):
            with self.subTest(name):
                self.change({"Makefile": makefile.replace('"$(MATHLIB)"', f'"{name}"')})
                self.recorded_in(self.repo.path, when=f"2099-01-0{day} 00:00:00")
                self.assertCounts(self.repo.path, "its recipe reads files outside the checkout")
        self.change({"Makefile": makefile.replace('"$(MATHLIB)"', '"$(MATHLIB)/Mathlib"')})
        self.recorded_in(self.repo.path, when="2099-01-09 00:00:00")
        self.assertCounts(self.repo.path)

    def test_what_a_look_at_mathlib_tells(self):
        """newest_change: a file written, one taken away in a folder below, what a link leads to, another folder beside this one,
        a link to a folder, a folder that is not there."""
        code = ("import importlib.util, sys; spec = importlib.util.spec_from_file_location('t', sys.argv[1]); "
                "t = importlib.util.module_from_spec(spec); sys.path.insert(0, sys.argv[1].rpartition('/')[0]); spec.loader.exec_module(t); "
                "print(t.newest_change(sys.argv[2]))")

        def newest():
            return float(subprocess.run([sys.executable, "-c", code, str(ROOT / "scripts/tested-tree.py"), str(self.library)],
                                        capture_output=True, text=True, check=True, cwd=ROOT).stdout)
        seen = [newest()]
        beside = pathlib.Path(self.repo.top, "beside.txt")
        beside.write_text("one")
        for act in (lambda: os.utime(self.library / "Mathlib/Logic.lean", (1, 1)), lambda: (self.library / "Mathlib/Logic.lean").unlink(),
                    lambda: (self.library / "Mathlib/Read").symlink_to(beside), lambda: beside.write_text("two"),
                    lambda: (self.library.parent / "other").mkdir(), lambda: (self.library / "Mathlib/Link").symlink_to("/usr")):
            time.sleep(0.05)
            act()
            seen.append(newest())
        self.assertEqual(seen, sorted(set(seen)))
        self.assertEqual(seen[-1], float("inf"))
        (self.library / "Mathlib/Link").unlink()
        now = newest()
        (self.library / ".git/index").write_text("git's own")
        self.assertEqual(newest(), now)
        self.library.rename(self.library.parent / "gone")
        self.assertEqual(newest(), float("inf"))

    def test_the_base_of_the_coverage_check(self):
        """It reads src/ of the commit that it measures from: pages that came to main before the branch change nothing."""
        self.change({"src/lib/free.fs": ": free-word 7 ;\n"})
        old = self.repo.git("rev-parse", "HEAD~1")
        self.change({"src/lib/free.fs": ": free-word 8 ;\n"})
        between = self.repo.git("rev-parse", "HEAD~1")
        self.repo.git("checkout", "-q", "-b", "pages", old)
        self.change({"./docs/A.md": "# main has moved\n"})
        pages = self.repo.git("rev-parse", "HEAD")
        self.repo.git("checkout", "-q", "main")
        self.repo.git("merge", "-q", "--no-ff", "-m", "merge", "pages")
        check = ("tested-tree.py", "record", "--", "make", "cover-changed", f"BASE={old}")
        self.assertEqual(self.repo.script(*check).returncode, 0)
        for base, status in ((old, 0), (pages, 0), (between, 1), ("HEAD", 1)):
            with self.subTest(base):
                run = self.repo.script("tested-tree.py", "lookup", "--", "make", "cover-changed", f"BASE={base}")
                self.assertEqual(run.returncode, status, run.stdout)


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
                                           'print("tests/front/switch.txt")\n',   # (it asks for no file: that has a rule of its own)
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

    def test_a_new_file_that_it_names(self):
        self.change({"tests/more/other.txt": "on\n"})
        self.assertCounts(True)
        self.change({"tests/front/other.txt": "on\n"})   # beside one that it names: the digest's wide list has it
        self.assertCounts(False)
        self.assertEqual(self.tool("record").returncode, 0)
        self.change({"tests/front/switch.txt": "on\n"})
        self.assertCounts(False)

    def test_a_new_file_in_a_folder_it_lists(self):
        self.change({"tests/listed/two.txt": "two\n"})
        self.assertCounts(False)

    def test_a_new_folder_in_a_folder_it_lists(self):
        self.change({"tests/listed/new/three.txt": "three\n"})
        self.assertCounts(False)

    def program(self, text, more=None, target=None):
        """The test's program is TEXT and has passed."""
        self.change({"tests/front/check_front.py": text, **(more or {})})
        self.assertEqual(self.tool("record").returncode, 0)
        self.assertCounts(True)

    HIDDEN = '"te" + "sts/li" + "b/hid" + "den.txt"'   # a name that no text shows

    def test_a_link_and_a_mode(self):
        self.program(f"open({self.HIDDEN}).read()\n", {"tests/lib/hidden.txt": "1\n", "tests/lib/other.txt": "1\n"})
        (self.repo.path / "tests/front/unread.txt").chmod(0o755)
        self.repo.commit("mode")
        self.assertCounts(False)
        self.assertEqual(self.tool("record").returncode, 0)
        self.repo.path.joinpath("tests/front/unread.txt").unlink()
        os.symlink("data.txt", self.repo.path / "tests/front/unread.txt")
        self.repo.commit("a link")
        self.assertCounts(False)

    def test_a_new_file_with_nearly_the_name_of_an_opened_one(self):
        """A file that a program tries first or beside: x.seed.manifest.json, x.partial, the same name elsewhere."""
        self.program("import sys\nsys.stdin = open('te' + 'sts/li' + 'b/x.se' + 'ed')\n", {"tests/lib/x.seed": "1\n"})
        self.change({"tests/more/y.seed": "other\n", "tests/more/x.seeds": "other\n"})
        self.assertCounts(True)
        for path in ("tests/lib/x.seed.partial", "tests/lib/x.index", "tests/more/x.seed"):
            with self.subTest(path=path):
                self.change({path: "new\n"})
                self.assertCounts(False)
                self.assertEqual(self.tool("record").returncode, 0)

    def test_a_new_file_that_no_text_names(self):
        for text in ("import os\nos.path.exists({})\n", "try:\n    open({})\nexcept OSError:\n    pass\n",
                     "import subprocess\nsubprocess.run(['sh', '-c', '[ -e \"$0\" ]', {}])\n"):
            with self.subTest(text=text):
                self.program(text.format(self.HIDDEN), {"tests/lib/hidden.txt": None} if (self.repo.path / "tests/lib/hidden.txt").exists() else None)
                self.change({"tests/lib/hidden.txt": "there\n"})
                self.assertCounts(False)

    def test_a_file_moved_away_read_and_put_back(self):
        self.program(f"import os\nn = {self.HIDDEN}\nos.rename(n, '../moved')\nopen('../moved').read()\nos.rename('../moved', n)\n",
                     {"tests/lib/hidden.txt": "1\n"})
        self.change({"tests/lib/hidden.txt": "2\n"})
        self.assertCounts(False)

    def makefile(self, old, new):
        text = self.repo.path.joinpath("Makefile").read_text()
        self.assertIn(old, text)
        self.change({"Makefile": text.replace(old, new)})

    def test_a_recipe_that_reads_the_makefile(self):
        self.makefile("\tpython3 tests/front/check_front.py", "\tgrep -c . Makefile\n\tpython3 tests/front/check_front.py")
        self.assertEqual(self.tool("record").returncode, 0)
        self.assertCounts(True)
        self.makefile("tests/lib/a.fs", "tests/lib/a.fs --more")
        self.assertCounts(False)

    def test_a_program_that_runs_make(self):
        self.program('import subprocess\nsubprocess.run(["make", "-n", "test-lib"], check=True)\n')
        self.makefile("tests/lib/a.fs", "tests/lib/a.fs --more")
        self.assertCounts(False)

    def test_a_variable_that_one_target_exports(self):
        self.change({"Makefile": self.repo.path.joinpath("Makefile").read_text() + "reference-front: export V := 1\n"})
        self.assertEqual(self.tool("record").returncode, 0)
        self.makefile("export V := 1", "export V := 2")
        self.assertCounts(False)

    def test_a_program_that_asks_git_in_other_ways(self):
        for text in ('["git",\n                "ls-files"]', '["git", "archive", "HEAD", "-o", "/dev/null"]'):
            with self.subTest(text=text):
                self.change({"tests/front/check_front.py": f"import subprocess\nsubprocess.run({text})\n"})
                self.assertEqual(self.tool("record").returncode, 0)
                self.change({"src/main.fs": f"\\ changed {len(text)}\n"})
                self.assertCounts(False)

    def test_git_checkout_as_a_command_and_in_a_message(self):
        for text, counts in (('print("this is not a git checkout")', True), ('os.system("git checkout HEAD -- docs")', False),
                             ('os.system("true; git -C . checkout HEAD -- docs")', False)):
            with self.subTest(text=text):
                self.change({"tests/front/check_front.py": f"import os\n{text}\n"})
                self.assertEqual(self.tool("record").returncode, 0)
                self.change({"src/main.fs": f"\\ changed {len(text)}\n"})
                self.assertCounts(counts)

    def test_a_run_of_two_targets(self):
        both = ("tested-tree.py", "record", "--", "make", "reference-front", "test-lib")
        self.change({"tests/front/check_front.py": f"open({self.HIDDEN}).read()\n", "tests/lib/hidden.txt": "1\n"})
        for path in self.repo.records.glob("*.json"):
            path.unlink()
        self.assertEqual(self.repo.script(*both).returncode, 0)
        self.assertCounts(True)
        self.change({"tests/lib/hidden.txt": "2\n"})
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


class RealTree(unittest.TestCase):
    """This tree itself: a word too wide in changed-tests.py's UNRESOLVED ends all reuse without any test failing."""

    def test_the_programs_that_half_of_all_targets_start(self):
        sys.path.insert(0, str(ROOT / "scripts"))
        rules = __import__("changed-tests")
        for name in ("scripts/leanforth-run.sh", "scripts/start-limit.sh", "scripts/gforth-strict.sh", "bin/leanforth"):
            code = rules.code_of(name, (ROOT / name).read_text(encoding="utf-8"))
            self.assertEqual([why for rule, why in rules.UNRESOLVED if rule.search(code)], [], name)

    @unittest.skipUnless((ROOT / ".git").exists(), "a copy without git (a planted fault's)")
    def test_how_many_targets_can_never_use_a_pass_again(self):
        code = ("import importlib.util as u, sys; s = u.spec_from_file_location('test_tier', 'scripts/test-tier.py'); "
                "t = u.module_from_spec(s); sys.modules['test_tier'] = t; s.loader.exec_module(t); i = t.Inputs(); "
                "n = [x for x in t.units(t.make_database()[0])[0] if i.target(x) is None]; print(len(n), *n)")
        run = subprocess.run([sys.executable, "-c", code], cwd=ROOT, capture_output=True, text=True,
                             env=tier_fixture.make_env())
        count, *names = run.stdout.split() or ["none"]
        self.assertTrue(count.isdigit() and 0 < int(count) <= 30, f"{run.stderr[-500:]} {count} without a digest: {names}")


if __name__ == "__main__":
    unittest.main()
