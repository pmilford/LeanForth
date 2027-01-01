"""One command run within limits and measured: for runners whose cases may use much processor time
or memory, or may never end (scripts/mathlib-survey.py, tests/il/mathlib-cases.py).

    from bounded_run import bounded
    run = bounded(command, cwd=..., env=..., cpu_seconds=600, memory_mb=8000)

The command runs in a process group of its own, with standard input closed and its output kept in
unlinked temporary files. The whole group is killed at a limit, and also when the command ends,
so that nothing it started stays behind. Limits are on the group: the processor seconds of its
processes (with those their ended children took), their resident memory, and the wall time. The
result is a subprocess.CompletedProcess with `limit` ("cpu", "memory", "wall", "stopped" or
None), `cpu` and `wall` seconds and `peak` resident MB. A run the system refused to start (no
process or thread to be had) has the status parallel_runs.REFUSED, which patient_run tries again.

With free_mb, a run waits until that much memory is free beside what the runs under way may still
take. interrupted() (a signal handler) ends every run under way and starts no other.

What belongs to a run is said by `processes`: its process group (Group), or something that follows it further
(scripts/test-run.py's Marked, also through sessions of their own). `output`, a pair of files, takes the output in place
of the temporary ones.
"""
import contextlib
import math
import os
import pathlib
import signal
import subprocess
import tempfile
import threading
import time

import parallel_runs

STOP = threading.Event()
RUNNING = {}            # process group -> resident MB, of the runs under way
LOCK = threading.Lock()
REFUSALS = ("Resource temporarily unavailable", "a process could not be started",
            "could not start a process")


def usage_of(group, proc="/proc"):
    """(resident MB, processor seconds) of the processes of a process group now; the seconds hold
    what their ended children took. A killed group's time is only seen this way: wait4 does not
    count the children that no parent was left to wait for. A process's name may be any bytes."""
    pages = ticks = 0
    for stat in pathlib.Path(proc).glob("[0-9]*/stat"):
        try:
            fields = stat.read_bytes().rsplit(b")", 1)[1].split()
            if int(fields[2]) == group:
                pages += int(fields[21])
                ticks += sum(int(t) for t in fields[11:15])
        except (OSError, IndexError, ValueError):
            continue
    return pages * os.sysconf("SC_PAGE_SIZE") / 1e6, ticks / os.sysconf("SC_CLK_TCK")


def available():
    """MemAvailable of the machine, in MB; without /proc/meminfo no run waits."""
    try:
        for line in pathlib.Path("/proc/meminfo").read_bytes().splitlines():
            if line.startswith(b"MemAvailable:"):
                return int(line.split()[1]) / 1e3
    except (OSError, IndexError, ValueError):
        pass
    return math.inf


def room_for_one_more(free_mb, running, available_mb):
    """Whether another run may start: none is under way, or there is free_mb for it beside what
    the runs under way may still take."""
    pending = sum(max(0.0, free_mb - used) for used in running)
    return not running or available_mb - pending >= free_mb


def kill_group(group):
    try:
        os.killpg(group, signal.SIGKILL)
    except (ProcessLookupError, PermissionError):
        pass


class Group:
    """The processes of a run: its process group."""

    def started(self, pid):
        """Told once, of the command's own process, the leader of a session and a group."""
        self.pid = pid

    def usage(self):
        """(MB, processor seconds) now."""
        return usage_of(self.pid)

    def over(self):
        """Another reason to end the run now, or None."""

    def kill(self):
        """End them all; also asked when the command has ended by itself (it is still a zombie then)."""
        kill_group(self.pid)


def interrupted(*_):
    STOP.set()
    for group in list(RUNNING):
        kill_group(group)


@contextlib.contextmanager
def ended_by_signals():
    """For the block: Ctrl-C, TERM and HUP end every run under way (interrupted). The runs are in
    sessions of their own, so a signal to the caller reaches none of them by itself."""
    before = {number: signal.signal(number, interrupted)
              for number in (signal.SIGINT, signal.SIGTERM, signal.SIGHUP)}
    try:
        yield
    finally:
        for number, handler in before.items():
            signal.signal(number, handler)


def refused(status, stderr):
    """A run that never got going because the system refused a process or a thread."""
    return status != 0 and any(text in stderr for text in REFUSALS)


class Run(subprocess.CompletedProcess):
    def __init__(self, args, returncode, stdout, stderr, limit, cpu, wall, peak):
        super().__init__(args, returncode, stdout, stderr)
        self.limit, self.cpu, self.wall, self.peak = limit, cpu, wall, peak


def bounded(command, cwd=None, env=None, cpu_seconds=math.inf, memory_mb=math.inf,
            wall_seconds=math.inf, free_mb=0, poll=0.5, processes=None, output=None):
    """command run within the limits and measured (the module's text)."""
    while True:
        with LOCK:
            if STOP.is_set():
                return Run(command, -signal.SIGINT, "", "", "stopped", 0.0, 0.0, 0.0)
            if not free_mb or room_for_one_more(free_mb, RUNNING.values(), available()):
                break
        time.sleep(poll)
    processes = processes or Group()
    with contextlib.ExitStack() as files:
        out, err = output or (files.enter_context(tempfile.TemporaryFile()) for _ in range(2))
        start = time.monotonic()
        with LOCK:
            process = subprocess.Popen(command, cwd=cwd, env=env, stdin=subprocess.DEVNULL,
                                       stdout=out, stderr=err, start_new_session=True)
            processes.started(process.pid)
            RUNNING[process.pid] = 0.0
        limit, peak, seen = None, 0.0, 0.0
        try:
            # WNOWAIT: the ended command keeps its number, so the kill below can hit no other.
            while not os.waitid(os.P_PID, process.pid, os.WEXITED | os.WNOHANG | os.WNOWAIT):
                used, spent = processes.usage()
                RUNNING[process.pid], peak, seen = used, max(peak, used), max(seen, spent)
                limit = "cpu" if spent > cpu_seconds else "memory" if used > memory_mb else \
                    "wall" if time.monotonic() - start > wall_seconds else \
                    "stopped" if STOP.is_set() else processes.over()
                if limit:
                    break
                # Looks close together at first, so that a short run is measured and does not wait for the next.
                time.sleep(min(poll, max(0.02, (time.monotonic() - start) / 10)))
        finally:
            processes.kill()
            with LOCK:
                RUNNING.pop(process.pid, None)
            _, status, usage = os.wait4(process.pid, 0)
            process.returncode = os.waitstatus_to_exitcode(status)
        wall = time.monotonic() - start
        texts = ["", ""] if output else []
        for stream in () if output else (out, err):
            stream.seek(0)
            texts.append(stream.read().decode("utf-8", "replace"))
    code = process.returncode
    if limit is None and refused(code, texts[1]):
        code = parallel_runs.REFUSED
    return Run(command, code, *texts, limit, max(seen, usage.ru_utime + usage.ru_stime), wall,
               max(peak, usage.ru_maxrss / 1e3))
