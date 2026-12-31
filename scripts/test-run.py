#!/usr/bin/env python3
"""The full tests of a branch as one queue (TESTING_STRATEGY.md, "The test runner"): what make tier would run, one
target at a time in each of several worktrees, with a memory limit for each, begun again where it stopped.

  python3 scripts/test-run.py run OUT [--base main] [--slots 4] [--day-slots 2] [--hours 20] [--spare 3000]
          [--only REGEX] [--go-on] [--full] [--no-gates] [--list] [--gforth G] [--lean L]
  python3 scripts/test-run.py limit MB [--spare 3000] -- COMMAND ARG...      one command, a trial, with a memory limit

run asks once, for all targets, which passes count (scripts/tested-tree.py: every pass is recorded there, so a second
start runs only what is missing, and make tier at the end reuses all). The order:
  1. the gates, scripts/pre-tier.sh --cheap (stale lists, stale faults, ...) and make cover-changed, and beside them
     the unit tests, those that failed last time first;
  2. the end-to-end targets and the planted faults, the longest first, only when the gates and the unit tests have
     passed (--go-on: although they have not);
  3. what failed, once more: it is told apart whether it fails always (failed, late) or not (unsteady, which is named in the
     summary and is no clean run: exit 1);
  4. make tier, which has to find a pass for everything.
--only takes the jobs alone whose name (test-rt@fast, ...) REGEX finds, without gates and make tier: a part of the run.
A slot is a worktree of its own, <main checkout>/.claude/worktrees/test-slot-N, at HEAD: two targets never share a
folder, and the watch of scripts/reads.py sees one target alone. What a target leaves behind there is moved to
OUT/left. The plan is made in one too (test-slot-plan), so the branch's own worktree is free once the run has begun:
nothing may be uncommitted in it at that moment, and what is committed there later is not tested by this run.

Memory: a target starts when its need, the largest of its last peaks and a quarter more (unknown: 2 GB for a unit test,
6 GB for others), is free beside --spare MB and what the running ones have still to take. A target over its limit
(twice its need, at least 8 GB) is ended and tried once more with twice the limit. When less than half of --spare is
left, the youngest target is ended and goes back into the queue: no failure, as when Linux ends a process or the
account's limit of 1200 threads (ulimit -u) stops one. While the load is over twice the processors nothing new starts.

Time: a job that takes over 8 times what it took last (at least 1,800 s; unknown: 5 h), or in which a `timeout` is a
minute over its time, hangs: all its processes get SIGKILL and its state is late, as when `timeout` ended it (status 124
or 137). It is never a pass. When a job ends in any way, no process that it started is left.

OUT/status.json has the state of every job, written anew at each change; OUT/results.tsv a line for each ended try;
OUT/logs/ the output. OUT/STOP (or Ctrl-C, SIGTERM) starts nothing more and waits for what runs; a second signal ends it.
--slots counts unless .claude/work/CPU_MODE of the main checkout says day: then --day-slots.
Exit status: 0 everything passed, 1 something failed or is unsteady, 75 stopped or out of time, 2 usage, 3 refused."""
import argparse
import collections
import contextlib
import fcntl
import importlib.util
import itertools
import json
import os
import re
import resource
import signal
import subprocess
import sys
import threading
import time
import uuid

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from core_limit import no_core_dumps  # noqa: E402


def load_script(name):
    spec = importlib.util.spec_from_file_location(name.replace("-", "_"), os.path.join(HERE, name + ".py"))
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


tested = load_script("tested-tree")
mutants = load_script("mutants")   # marked, end_left: the processes that a run started
test_tier = tested.test_tier

THREADS, ROOM = 1200, 1080
MARK = "LF_RUN_MARK"
CUT = re.compile(r"temporarily unavailable|cannot fork|can.t start new thread|BlockingIOError|could not start Gforth|"
                 r"cannot read the version of the|EAGAIN", re.I)
UNKNOWN = {"unit": 2000, "e2e": 6000}   # MB, of a target that no run has measured
LEAST_LIMIT = 8000
GRACE = 60          # seconds after which a `timeout` that should have ended counts as hanging
LONGEST = 5 * 3600  # seconds that a job may take when no run has measured it, and a portion of faults
PATIENCE = (1800, 8)   # else: at least so many seconds, and so many times what it took last
FAULTS_IN_ONE = 12
BAD = ("failed", "late")   # late: ended because it took too long or hung
BACK = 3      # so often a target goes back into the queue for want of memory or threads
WATCH = 2.0   # seconds between two looks at the memory


# --- the machine ---------------------------------------------------------------------

def available():
    """MB that can be given out without swapping."""
    with open("/proc/meminfo", encoding="ascii") as stream:
        return next(int(line.split()[1]) for line in stream if line.startswith("MemAvailable")) >> 10


def most_for_one(spare):
    """MB that one job can ever be given: a larger need would wait for ever."""
    with open("/proc/meminfo", encoding="ascii") as stream:
        return (int(stream.readline().split()[1]) >> 10) - 2 * spare


def ended_by_linux():
    """How many processes Linux has ended for want of memory since it started."""
    with open("/proc/vmstat", encoding="ascii") as stream:
        return next((int(line.split()[1]) for line in stream if line.startswith("oom_kill ")), 0)


def overdue(process):
    """Whether PROCESS (its folder in /proc) is a `timeout` that should have ended GRACE seconds ago. SIGTERM can hang a
    Gforth that is just forking (2026-12-31: 7 of 25), and `timeout` without -k then waits for ever."""
    try:
        words = (process / "cmdline").read_bytes().decode("utf-8", "replace").split("\0")
        if os.path.basename(words[0]) != "timeout":
            return False
        given, after = [], 0.0
        for at, word in enumerate(words[1:], 1):
            if word in ("-k", "-s", "--kill-after", "--signal"):
                after += seconds_of(words[at + 1]) if "k" in word else 0
            elif not word.startswith("-") and words[at - 1] not in ("-k", "-s", "--kill-after", "--signal"):
                given.append(word)
                break
        begun = int((process / "stat").read_text().rpartition(")")[2].split()[19]) / os.sysconf("SC_CLK_TCK")
        return bool(given) and seconds_of(given[0]) > 0 and \
            time.clock_gettime(time.CLOCK_BOOTTIME) - begun > seconds_of(given[0]) + after + GRACE
    except (OSError, ValueError, IndexError):   # it has ended, or it is no use of timeout that we know
        return False


def seconds_of(text):
    """The seconds of a duration as timeout(1) takes it: 90, 1.5, 2m, 1h."""
    return float(text.rstrip("smhd")) * {"m": 60, "h": 3600, "d": 86400}.get(text[-1:], 1)


def account_threads():
    count = 0
    for entry in os.scandir("/proc"):
        if entry.name.isdigit():
            try:
                with open(f"/proc/{entry.name}/status", encoding="utf-8", errors="replace") as stream:
                    status = stream.read()
                if int(re.search(r"^Uid:\t(\d+)", status, re.M)[1]) == os.getuid():
                    count += int(re.search(r"^Threads:\t(\d+)", status, re.M)[1])
            except (OSError, TypeError):
                pass   # it has ended
    return count


def used_by(mark):
    """MB in memory or swapped out of all processes that MARK's run started, shared pages counted once."""
    total = 0
    for process in mutants.marked(mark):
        try:
            text = (process / "smaps_rollup").read_text(errors="replace")
            total += sum(int(n) for n in re.findall(r"^(?:Pss|SwapPss):\s+(\d+)", text, re.M))
        except OSError:
            pass   # it has ended
    return total >> 10


class Limited:
    """One command whose processes are watched: peak, the largest use seen in MB, and ended, why the watch ended it."""

    def __init__(self, limit, seconds=float("inf")):
        self.limit, self.seconds, self.mark, self.session = limit, seconds, f"{os.getpid()}-{uuid.uuid4().hex}", None
        self.used = self.peak = 0
        self.ended, self.begun, self.oom = "", time.monotonic(), ended_by_linux()

    def start(self, command, env=None, **options):
        """Run COMMAND to its end; its exit status. Nothing that it started outlives it."""
        env = dict(os.environ if env is None else env, **{MARK: self.mark})
        try:
            process = subprocess.Popen(command, env=env, start_new_session=True, **options)
        except BlockingIOError:
            self.ended = "no process could be started"
            return 254
        self.session = process.pid
        try:
            status = process.wait()
        finally:
            self.sweep()
        # A test that expects a failure would pass when its program was ended from outside: never a pass.
        if not self.ended and ended_by_linux() > self.oom:
            self.ended = "Linux ended a process for want of memory while it ran"
        return 137 if self.ended else status

    def look(self):
        """Measure; end it when it is over its limit."""
        self.used = used_by(self.mark)
        self.peak = max(self.peak, self.used)
        if self.used > self.limit and not self.ended:
            self.end(f"over its limit of {self.limit} MB")
        elif not self.ended and time.monotonic() - self.begun > self.seconds:
            self.end(f"late: still running after {self.seconds:.0f} s")
        elif not self.ended and any(overdue(p) for p in mutants.marked(self.mark)):
            self.end("late: its time limit was over and it did not end")

    def end(self, why):
        self.ended = why
        self.sweep()

    def left(self):
        """The ids of the processes that it started: those with its mark, and those of its session without."""
        found = {int(p.name) for p in mutants.marked(self.mark)}
        for entry in os.scandir("/proc"):
            if entry.name.isdigit():
                try:
                    if self.session and os.getsid(int(entry.name)) == self.session:
                        found.add(int(entry.name))
                except OSError:
                    pass   # it has ended
        return found

    def sweep(self):
        """SIGKILL to all of them, until a look finds none: one may just have been starting another."""
        for _ in range(100):
            found = self.left()
            if not found:
                return
            for pid in found:
                with contextlib.suppress(OSError):
                    os.kill(pid, signal.SIGKILL)
            time.sleep(0.05)
        print(f"test-run: still there after SIGKILL: {sorted(self.left())}", file=sys.stderr, flush=True)


# --- the jobs ----------------------------------------------------------------------------

class Job:
    """One make command of the plan. NAME@WAY is its name in every list, WAY one of forth, fast, code, faults, gate."""

    def __init__(self, name, way, argv, kind, usage):
        self.name, self.way, self.argv, self.kind = f"{name}@{way}", way, argv, kind
        known = usage.get(self.name, {})
        self.seconds, self.failed_before = known.get("seconds"), known.get("failed", False)
        self.need = round(1.25 * max(known.get("peaks") or [0])) or UNKNOWN["unit" if kind == "unit" else "e2e"]
        self.limit = max(2 * self.need, LEAST_LIMIT)
        self.state, self.why, self.log, self.backs, self.tries, self.took, self.run = "waits", "", "", 0, 0, 0, None
        self.failures, self.raised = 0, False

    def patience(self):
        """How many seconds it may take: a job that hangs shall not hold up the run."""
        if self.way == "faults" or not self.seconds:
            return LONGEST
        return min(LONGEST, max(PATIENCE[0], PATIENCE[1] * self.seconds)) * (1 + self.failures)

    def told(self):
        return {"job": self.name, "state": self.state, "why": self.why, "seconds": round(self.took), "tries": self.tries,
                "needMB": self.need, "peakMB": self.run.peak if self.run else None, "log": self.log,
                "command": tested.shown(self.argv)}


def jobs_of(suite, argv, missing, make, usage, classes):
    """The jobs of a suite for its MISSING items: a job for each target of make check that holds one, the faults in
    portions; what no target holds stays with the whole command."""
    way = {"fast": "fast", "code": "code"}.get(suite.get("engine"), "forth")
    keep = [a for a in argv[1:] if tested.VARIABLE.match(a) and not a.startswith("FAULTS=")]
    faults = sorted(m[len("fault:"):] for m in missing if m.startswith("fault:"))
    if faults:
        return [Job(f"faults-{portion[0]}", "faults", [argv[0], "mutants", "FAULTS=" + ",".join(portion), *keep], "long", usage)
                for portion in (faults[i:i + FAULTS_IN_ONE] for i in range(0, len(faults), FAULTS_IN_ONE))]
    asked, found, held = make.covers(*tested.parse(argv)), [], set()
    for unit in make.units:
        mine = make.built([unit])
        if mine & missing and mine <= asked:
            kind = "unit" if test_tier.test_classes.class_of(classes, unit) == "unit" else "long"
            found.append(Job(unit, way, [argv[0], unit, *keep], kind, usage))
            held |= mine
    if missing - held:
        found.append(Job(suite["label"], way, argv, "long", usage))
    return found


def plan(args, usage):
    """(jobs, lines that say what is reused, the Make of this tree)."""
    taken = {}
    records = tested.load_records()
    for record in sorted(records, key=lambda r: r.get("date", "")):   # how long a target took before this runner
        if len(record.get("covers", ())) == 1:
            way = {"gforth-fast": "fast", "machine code": "code"}.get(record.get("gforth", "").rpartition("(")[2].rstrip(")"), "forth")
            taken[f"{record['covers'][0]}@{way}"] = round(record["seconds"])
    base, changed = test_tier.changed_files(args.base)
    args.base = base   # as it is now: main may move while the tests run
    result, make = test_tier.plan(changed, base, args.full), tested.Make()
    classes = test_tier.test_classes.read()[0]
    jobs, lines, names = [], [f"tier {result['tier']}, {len(changed)} files changed since {base[:10]}"], set()
    for suite in result["suites"]:
        argv = tested.suite_argv(suite, "make", "1", "1")
        missing, used, _ = tested.lookup(argv, make, records)
        if suite["label"] == "cover-changed":
            found = [Job("cover-changed", "gate", [*argv, "JOBS=2"], "gate", usage)] if missing else []
        else:
            found = jobs_of(suite, argv, missing, make, usage, classes) if missing else []
        found = [j for j in found if j.name not in names]
        names |= {j.name for j in found}
        jobs += found
        for job in found:
            job.seconds = job.seconds or taken.get(job.name)
        lines.append(f"{suite['label']}: {len(found)} jobs; {len(missing)} items without a pass, "
                     f"{len(make.covers(*tested.parse(argv))) - len(missing)} with one")
    return jobs, lines, make


# --- the slots ------------------------------------------------------------------------------

class Slot:
    """A worktree of the runner's own at HEAD; a lock keeps another runner out."""

    def __init__(self, number, folder, head):
        self.path = f"{folder}/test-slot-{number}"
        self.lock = open(f"{self.path}.lock", "a", encoding="ascii")   # closed when the runner ends
        try:
            fcntl.flock(self.lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            raise tested.Refused(f"{self.path} is in use by another run") from None
        if not os.path.isdir(self.path):
            tested.git("worktree", "add", "-q", "--detach", self.path, head)
        if tested.dirty(self.path):
            raise tested.Refused(f"{self.path} is not clean: " + "; ".join(tested.dirty(self.path)[:3]))
        tested.git("checkout", "-q", "--detach", head, where=self.path)

    def command(self, argv):
        """ARGV with this slot's own test host in place of the branch's."""
        host = os.path.abspath(test_tier.MACHINE_CODE)
        return [a.replace(host, os.path.join(self.path, test_tier.MACHINE_CODE)) for a in argv]

    def tidy(self, aside):
        """Move what a job left in the worktree to the folder ASIDE and put changed files back; what it was."""
        listed = subprocess.run(["git", "-C", self.path, "status", "--porcelain", "-z", "--untracked-files=all", "--no-renames"],
                                capture_output=True, check=True).stdout
        left = [(os.fsdecode(e[:2]), os.fsdecode(e[3:])) for e in listed.split(b"\0") if e]
        for code, name in left:
            source, to = os.path.join(self.path, name), os.path.join(aside, name)
            if os.path.lexists(source):
                os.makedirs(os.path.dirname(to), exist_ok=True)
                os.replace(source, to)
            if code != "??":
                tested.git("checkout", "HEAD", "--", name, where=self.path)
        return [name for _, name in left]


# --- the queue --------------------------------------------------------------------------------

class Queue:
    """Starts the jobs in order as slots, memory, threads and load allow, and sorts how each ended."""

    def __init__(self, jobs, args, make, head, usage, usage_file, folder):
        self.jobs, self.args, self.make, self.head = jobs, args, make, head
        self.usage, self.usage_file, self.folder = usage, usage_file, folder
        self.turn, self.running, self.free_slots, self.slots = threading.Condition(), {}, [], 0
        self.end = time.time() + args.hours * 3600
        self.stopping, self.told_wait, self.say_lock = "", "", threading.Lock()
        self.order()

    def order(self):
        rank = {"gate": 0, "unit": 1, "long": 2}
        self.jobs.sort(key=lambda j: (rank[j.kind], not j.failed_before, -(j.seconds or 240)))

    # what is said and written
    def say(self, text):
        with self.say_lock:
            print(time.strftime("%H:%M:%S"), text, flush=True)

    def write(self):
        states = collections.Counter(j.state for j in self.jobs)
        done = {"format": "leanforth-test-run", "version": "0.1", "head": self.head, "time": tested.now(),
                "stopping": self.stopping, "states": dict(states), "jobs": [j.told() for j in self.jobs]}
        path = os.path.join(self.args.out, "status.json")
        with open(path + ".new", "w", encoding="utf-8") as stream:
            json.dump(done, stream, indent=1)
        os.replace(path + ".new", path)

    def keep_usage(self, job, passed):
        known = self.usage.setdefault(job.name, {})
        known["failed"] = not passed
        if passed:
            known["seconds"] = round(job.took)
            known["peaks"] = (known.get("peaks", []) + [job.run.peak])[-5:]
        elif job.run.ended.startswith("over"):
            known["peaks"] = (known.get("peaks", []) + [job.run.peak])[-5:]
        with open(self.usage_file + ".new", "w", encoding="utf-8") as stream:
            json.dump(self.usage, stream, indent=0, sort_keys=True)
        os.replace(self.usage_file + ".new", self.usage_file)

    # what may start
    def most(self):
        try:
            with open(os.path.join(tested.checkout(), ".claude/work/CPU_MODE"), encoding="ascii") as stream:
                day = stream.read().split()[:1] == ["day"]
        except OSError:
            day = False
        return self.args.day_slots if day else self.args.slots

    def next_job(self):
        """The first waiting job that may run now, or None; long ones wait for the gates and the unit tests."""
        waiting = [j for j in self.jobs if j.state == "waits"]
        early = [j for j in self.jobs if j.kind != "long"]
        if not self.args.go_on and any(j.state in ("waits", "runs", *BAD) for j in early):
            waiting = [j for j in waiting if j.kind != "long"]
        if not waiting:
            return None
        owed = sum(max(0, j.need - j.run.used) for j in self.running.values())
        room = available() - owed - self.args.spare
        most = most_for_one(self.args.spare)
        fitting = next((j for j in waiting if min(j.need, most) <= room), None)
        why = ""
        if fitting is None:
            why = f"memory: {waiting[0].name} needs {waiting[0].need} MB, {room} MB can be given"
        elif account_threads() > ROOM:
            why = "threads: the account is near its limit"
        elif self.running and os.getloadavg()[0] > 2 * (os.cpu_count() or 1):
            why = f"load: {os.getloadavg()[0]:.0f}"
        if why.split(":")[0] != self.told_wait:
            self.told_wait = why.split(":")[0]
            if why:
                self.say(f"waits  {why}")
        return None if why else fitting

    # one job
    def work(self, job, slot):
        begun = time.monotonic()
        name = next(n for n in (f"{job.name}.{i}" for i in itertools.count(1))    # an earlier start's logs stay
                    if not os.path.exists(os.path.join(self.args.out, "logs", n + ".log")))
        job.log = os.path.join(self.args.out, "logs", name + ".log")
        try:
            status = tested.record(slot.command(job.argv), log=job.log, nice=self.args.nice, make=self.make, where=slot.path,
                                   start=job.run.start, tell=lambda *_, **__: None)
            why = f"exit {status}" if status else ""
        except tested.Refused as error:
            status, why = 3, str(error)
        except Exception as error:   # the runner's own fault must neither pass nor stop the others
            status, why = 3, f"the runner: {type(error).__name__}: {error}"
        try:
            left = slot.tidy(os.path.join(self.args.out, "left", name))
        except (OSError, subprocess.CalledProcessError, tested.Refused) as error:
            left, slot = [f"{slot.path} is given up: {error}"], None
        with self.turn:
            del self.running[job.name]
            if slot:
                self.free_slots.append(slot)
            job.took = time.monotonic() - begun
            self.sort(job, status, "; ".join([why, *(["it left " + ", ".join(left[:3])] if left else [])]).strip("; "))
            with open(os.path.join(self.args.out, "results.tsv"), "a", encoding="utf-8") as stream:
                stream.write(f"{job.name}\t{job.state}\t{job.took:.0f}\t{job.run.peak}\t{job.why}\n")
            self.write()
            self.turn.notify_all()

    def cut(self, job):
        """Why a try that did not pass says nothing about the job, or ""."""
        if job.run.ended:
            return "" if job.run.ended.startswith(("over", "late")) else job.run.ended
        try:
            with open(job.log, encoding="utf-8", errors="replace") as stream:
                return "the limit of threads" if CUT.search(stream.read()) else ""
        except OSError:
            return ""

    def sort(self, job, status, why):
        if status == 0:
            job.state, job.why = ("unsteady", f"failed before: {job.why}") if job.failures else ("passed", "")
            self.keep_usage(job, True)
        elif self.stopping == "at once":
            job.state, job.why = "waits", "stopped"
        elif self.cut(job) and job.backs < BACK:
            job.backs += 1
            job.state, job.why = "waits", f"put back: {self.cut(job)}"
        elif job.run.ended.startswith("over") and not job.raised:
            job.raised = True
            job.need, job.limit = max(job.need, job.run.peak), 2 * job.limit
            job.state, job.why = "waits", f"ended, {job.run.ended}; once more with {job.limit} MB"
            self.keep_usage(job, False)
        else:
            job.failures += 2 if job.run.ended.startswith("over") else 1   # (it has had its second try)
            job.state = "late" if job.run.ended.startswith("late") or self.timed_out(job) else "failed"
            job.why = "; ".join(w for w in (job.run.ended, why, self.telling(job)) if w)
            self.keep_usage(job, False)
        self.say(f"{job.state:8} {job.name} {job.took:.0f} s, {job.run.peak} MB  {job.why}"[:400])

    @staticmethod
    def timed_out(job):
        """Whether make says that timeout(1) ended it: status 124, or 137 when SIGTERM was not enough."""
        try:
            with open(job.log, encoding="utf-8", errors="replace") as stream:
                return any(re.match(r"make.*\*\*\* \[.*\] Error (?:124|137)$", line.rstrip()) for line in stream)
        except OSError:
            return False

    @staticmethod
    def telling(job):
        """The line of a failed job's log that most likely says why."""
        try:
            with open(job.log, encoding="utf-8", errors="replace") as stream:
                lines = [line.strip() for line in stream]
        except OSError:
            return ""
        marks = re.compile(r"FAILED|INCORRECT|WRONG NUMBER|Traceback|Error:|survived|stale|never-run")
        return next((line for line in lines if marks.search(line) and not line.startswith("ok")), "")[:200]

    def watch(self, over):
        """Measure the running jobs; when the memory gets low, end the youngest."""
        while not over.wait(WATCH):
            with self.turn:
                now = list(self.running.values())
            for job in now:
                job.run.look()
            now = [j for j in now if not j.run.ended]
            if available() < self.args.spare // 2 and now:
                youngest = max(now, key=lambda j: j.run.begun)
                youngest.run.end(f"only {available()} MB were free")

    def loop(self):
        while True:
            with self.turn:
                if os.path.exists(os.path.join(self.args.out, "STOP")) and not self.stopping:
                    self.stopping = "OUT/STOP"
                if time.time() > self.end and not self.stopping:
                    self.stopping = "the time is up"
                job = None if self.stopping or len(self.running) >= self.most() else self.next_job()
                if job:
                    slot = self.free_slots.pop() if self.free_slots else self.new_slot()
                    job.tries += 1
                    job.state, job.run = "runs", Limited(job.limit, job.patience())
                    self.running[job.name] = job
                    threading.Thread(target=self.work, args=(job, slot), daemon=True).start()
                    self.write()
                elif not self.running and (self.stopping or not self.second_try()):
                    return
                else:
                    self.turn.wait(2)

    def new_slot(self):
        while True:
            self.slots += 1
            try:
                return Slot(self.slots, self.folder, self.head)
            except tested.Refused as why:
                self.say(f"slot {self.slots} left out: {why}")
                if self.slots >= 64:
                    raise

    def second_try(self):
        """Whether there is still something to start: when all else is done, what failed once is tried again."""
        if any(j.state == "waits" for j in self.jobs) and (self.args.go_on or not any(
                j.state in BAD for j in self.jobs if j.kind != "long")):
            return True
        again = [j for j in self.jobs if j.state in BAD and j.failures == 1]
        for job in again:
            job.state = "waits"
        return bool(again)

    def signalled(self, *_):
        if self.stopping:
            self.stopping = "at once"
            for job in list(self.running.values()):
                job.run.end("stopped")
        else:
            self.stopping = "a signal"


def gate_jobs(args, usage):
    """The cheap checks as a job, unless they passed on this tree."""
    if args.no_gates:
        return []
    argv = ["make", "pre-tier-cheap", f"BASE={args.base}", f"GFORTH={tested.default_gforth()}", f"LEAN={tested.default_lean()}"]
    here = tested.tree()
    if any(r["tree"] == here and r["suite"] == "pre-tier-cheap" and r["variables"].get("BASE") == args.base
           for r in tested.load_records()):
        return []
    return [Job("pre-tier-cheap", "gate", argv, "gate", usage)]


def run(args):
    os.chdir(tested.git("rev-parse", "--show-toplevel"))
    if tested.dirty():
        raise tested.Refused("the worktree differs from HEAD: " + "; ".join(tested.dirty()[:5]))
    args.out = os.path.abspath(args.out)
    os.makedirs(os.path.join(args.out, "logs"), exist_ok=True)
    usage_file = os.path.join(os.path.dirname(os.path.abspath(tested.tested_dir())), "test-usage.json")
    try:
        with open(usage_file, encoding="utf-8") as stream:
            usage = json.load(stream)
    except (OSError, ValueError):
        usage = {}
    head, begun = tested.git("rev-parse", "HEAD"), time.monotonic()
    folder = os.path.join(tested.checkout(), ".claude/worktrees")
    os.makedirs(folder, exist_ok=True)
    planned = Slot("plan", folder, head)
    os.chdir(planned.path)
    tested.HERE = os.path.join(planned.path, "scripts")   # what it starts later comes from this commit too
    jobs, lines, make = plan(args, usage)
    if args.only:
        jobs = [j for j in jobs if re.search(args.only, j.name)]
    elif any(j.kind == "unit" or j.kind == "long" for j in jobs):
        jobs = gate_jobs(args, usage) + jobs
    queue = Queue(jobs, args, make, head, usage, usage_file, folder)
    for line in lines:
        queue.say(line)
    queue.say(f"{len(jobs)} jobs at {head[:10]}, planned in {time.monotonic() - begun:.0f} s, "
              f"{sum(j.seconds or 240 for j in jobs) / 3600:.1f} h of work (240 s where no run has measured)")
    if args.list:
        for job in queue.jobs:
            print(f"{job.kind:5} {job.name} {job.need} MB {job.seconds or '?'} s: {tested.shown(job.argv)}"[:300])
        return 0
    for name in (signal.SIGTERM, signal.SIGINT):
        signal.signal(name, queue.signalled)
    over = threading.Event()
    watcher = threading.Thread(target=queue.watch, args=(over,), daemon=True)
    watcher.start()
    queue.write()
    queue.loop()
    over.set()
    states = collections.Counter(j.state for j in jobs)
    bad = [j for j in jobs if j.state in (*BAD, "unsteady")]
    for job in bad:
        queue.say(f"{job.state}: {job.name}: {job.why} | {job.log}")
    queue.say(f"END {head[:10]}: " + ", ".join(f"{n} {s}" for s, n in sorted(states.items())) + f", {time.monotonic() - begun:.0f} s"
              + (f"; stopped: {queue.stopping}" if queue.stopping else ""))
    if bad:
        return 1
    if queue.stopping or states["waits"]:
        return 75
    if args.only:
        return 0
    closing = tested.main(["tier", "--base", args.base, "--jobs", "2", "--gforth", tested.default_gforth(),
                           "--lean", tested.default_lean(), "--summary", os.path.join(args.out, "tier.txt")])
    queue.say(f"make tier on {head[:10]}: exit {closing}")
    return 1 if closing else 0


def limit(args):
    """One command under the watch: ended over MB, or when the machine has little left."""
    job, over = Limited(args.megabytes), threading.Event()

    def watch():
        while not over.wait(0.5):
            job.look()
            if available() < args.spare // 2 and not job.ended:
                job.end(f"only {available()} MB were free")
    threading.Thread(target=watch, daemon=True).start()
    status = job.start(args.command)
    over.set()
    print(f"test-run: peak {job.peak} MB" + (f"; ENDED: {job.ended}" if job.ended else ""), file=sys.stderr)
    return 137 if job.ended else status


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    actions = parser.add_subparsers(dest="action", required=True)
    one = actions.add_parser("run")
    one.add_argument("out")
    one.add_argument("--base", default="main")
    one.add_argument("--slots", type=int, default=4)
    one.add_argument("--day-slots", type=int, default=2)
    one.add_argument("--hours", type=float, default=20)
    one.add_argument("--spare", type=int, default=3000)
    one.add_argument("--nice", type=int, default=10)
    for flag in ("--go-on", "--full", "--no-gates", "--list"):
        one.add_argument(flag, action="store_true")
    one.add_argument("--only")
    one.add_argument("--gforth")
    one.add_argument("--lean")
    two = actions.add_parser("limit")
    two.add_argument("megabytes", type=int)
    two.add_argument("--spare", type=int, default=3000)
    two.add_argument("command", nargs="+")
    args = parser.parse_args()
    no_core_dumps()
    soft, hard = resource.getrlimit(resource.RLIMIT_NPROC)
    resource.setrlimit(resource.RLIMIT_NPROC, (THREADS if soft == resource.RLIM_INFINITY else min(soft, THREADS), hard))
    if args.action == "limit":
        return limit(args)
    # As scripts/tested-tree.py sets them for a recorded run, and the limits by the clock for a busy machine.
    os.environ.update(REQUIRE_MATHLIB="1", REQUIRE_INIT_SNAPSHOT="1")
    for name, seconds in (("TEST_TIMEOUT", "7200"), ("MUTANT_TEST_TIMEOUT", "900"), ("MUTANTS_TIMEOUT", "10800")):
        os.environ.setdefault(name, seconds)
    tools = os.path.join(tested.checkout(), ".tools")   # a worktree has none: the main checkout's
    gforth, lean = tested.gforth_pin.local(tools, "gforth"), os.path.join(tools, tested.LOCAL_LEAN)
    tested.TOOLS.update(gforth=tested.absolute(args.gforth or str(gforth or "gforth")),
                        lean=tested.absolute(args.lean or (lean if os.path.exists(lean) else "lean")))
    try:
        return run(args)
    except tested.Refused as error:
        print(f"test-run: refused: {error}", file=sys.stderr)
        return 3


if __name__ == "__main__":
    sys.exit(main())
