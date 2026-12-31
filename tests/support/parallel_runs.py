"""Independent subprocess cases of a test runner, run side by side, results in order.

The slow Python runners (tests/front/check_s2.py, check_tactics.py, check_showcase.py and the
tactic runners of tests/front/tactics/) start one fresh `bin/leanforth` or Gforth process for each
.lf file, wrong proof or case. The cases do not depend on each other, so a runner builds the list
of its commands, runs them through run_all, and then reads the results one by one in the order of
the list: its messages, golden comparisons and failure reports are those of the serial run.

    from parallel_runs import run_all
    for command, done in zip(commands, run_all(commands)):
        if done.returncode != 0:
            raise Failure(...)

run_all(commands, jobs=None, run=default_run) -> an iterator of run(command), in the order of
commands:
  jobs 1     each command runs when its result is asked for, exactly as in a plain loop: a runner that
             stops at the first failure never starts the later commands.
  jobs > 1   at most jobs commands at once, all submitted up front; the result of the n-th command
             is yielded after those of the commands before it. An exception that run raised (a
             timeout, a missing program) is raised when its result is asked for, so the first
             failure in the order is the one reported, as in the serial run; when the caller stops
             early, the commands not yet started are cancelled and the running ones are waited for.
A command is whatever `run` takes, by default an argument list for subprocess.run with the
standard input closed and the output captured as text.

Only cases that share nothing belong in one run_all: no temporary file written by two of them, no
cache folder written while another reads it, no case that reads what an earlier one wrote.

job_count() is the number of jobs: the environment variable LEANFORTH_TEST_JOBS when it is a whole
number of at least 1, else min(DEFAULT_JOBS, the machine's cores). The default is 4 because each case
may itself start several processes and the runs go under `ulimit -u 1200`.

patient_run(command, **options) is subprocess.run, but a start the system refuses (the process limit
counts every thread of the account, other programs' included) is no result: it is tried again every few
seconds, for at most $LF_START_WAIT seconds (600), and then given as it is, an exception or status 254 (bash's own
when it cannot fork), which every caller counts as a failure. default_run, scripts/mathlib-survey.py, scripts/coverage.py and
scripts/test-hosts.py start their runs with it.

Usage (from the repository root): python3 tests/scripts/test_parallel_runs.py
"""
import concurrent.futures
import os
import re
import subprocess
import time

DEFAULT_JOBS = 4
REFUSED = 254        # bash's status when it could not fork (scripts/start-limit.sh)
START_PAUSE = 5      # seconds between two tries of a refused start
JOBS_VARIABLE = "LEANFORTH_TEST_JOBS"


def job_count(environ=None):
    """The number of cases to run at once: $LEANFORTH_TEST_JOBS (1 or more), else min(4, cores)."""
    text = (os.environ if environ is None else environ).get(JOBS_VARIABLE, "").strip()
    if text.isdigit() and int(text) >= 1:
        return int(text)
    return max(1, min(DEFAULT_JOBS, os.cpu_count() or 1))


def patient_run(command, start=None, **options):
    """subprocess.run, or start (a runner of the same shape, e.g. one with a memory limit), a
    refused start tried again; the last try's result or exception stands."""
    end = time.monotonic() + float(os.environ.get("LF_START_WAIT") or 600)
    while True:
        try:
            done = (start or subprocess.run)(command, **options)
            if done.returncode != REFUSED or time.monotonic() >= end:
                return done
        except BlockingIOError:
            if time.monotonic() >= end:
                raise
        time.sleep(START_PAUSE)


def default_run(command, cwd=None, env=None, timeout=None):
    """patient_run of an argument list: standard input closed, output captured as text."""
    return patient_run(command, cwd=cwd, env=env, stdin=subprocess.DEVNULL,
                       capture_output=True, text=True, timeout=timeout)


def run_all(commands, jobs=None, run=default_run):
    """run(command) for each of commands, at most jobs at once; an iterator in input order."""
    commands = list(commands)
    jobs = job_count() if jobs is None else jobs
    if jobs <= 1 or len(commands) <= 1:
        return (run(command) for command in commands)
    return _ordered(commands, min(jobs, len(commands)), run)


def _ordered(commands, jobs, run):
    pool = concurrent.futures.ThreadPoolExecutor(max_workers=jobs)
    try:
        futures = [pool.submit(run, command) for command in commands]
        for future in futures:
            yield future.result()
    finally:
        pool.shutdown(wait=True, cancel_futures=True)


# A Forth test's own report of a failure (stdout), which a tail of stdout and stderr together loses
# behind the messages of the runs it made (2026-12-30: a test that fails at times, three times unseen).
TELLING = re.compile(r"INCORRECT RESULT|WRONG NUMBER OF RESULTS|: error: |^Traceback |^(?:FAIL|ERROR): ")


def last_lines(text, count, telling=3):
    """The last COUNT lines of TEXT, after the first TELLING lines before them that say what failed."""
    lines = text.rstrip().splitlines()
    before = [line for line in lines[:-count] if TELLING.search(line)][:telling]
    return before + lines[-count:]
