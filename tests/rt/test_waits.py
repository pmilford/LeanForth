#!/usr/bin/env python3
"""src/rt/tasks.fs's waits on stacks of their own, where a process of its own is needed: no memory for
one more area, Ctrl-C while a task runs in one, no panic when a sync task waits for a thunk, the line
on standard error when tasks only wake each other.

  GFORTH=... python3 tests/rt/test_waits.py
"""
import os
import pathlib
import resource
import signal
import subprocess
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[2]
MOST = pathlib.Path("/proc/sys/vm/max_map_count")
START = (f"require {ROOT}/src/rt/sync.fs lf-rt order+ lf-rt-private order+ init-task-manager "
         ": spawn ( xt -- t ) 1 0 alloc-closure 0 box task-spawn ; ")


def program(text, gforth=os.environ["GFORTH"]):
    return [gforth, "-e", START + text + " bye"]


def said(text, limits=None):
    return subprocess.run(program(text), stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=60,
                          preexec_fn=limits)


@unittest.skipUnless(said("areas? .").stdout.startswith("-1"), "this Forth has no areas")
class Waits(unittest.TestCase):
    def test_no_memory_for_an_area_is_a_refusal(self):
        # An area is 257 MB of addresses: with 2 GB the seventh or so is refused, and the program goes on.
        run = said(": deeper ( w -- v ) recursive drop ['] deeper spawn task-get ; "
                   ": deep ( -- ) ['] deeper spawn task-get drop ; "
                   "' deep catch rt-many-waits = . waiters @ . current-task @ .",
                   lambda: resource.setrlimit(resource.RLIMIT_AS, (1 << 31, 1 << 31)))
        self.assertEqual((run.returncode, run.stdout.split()), (0, ["-1", "0", "0"]), run.stderr)
        self.assertIn("no room for the stacks of one more waiting task", run.stderr)

    @unittest.skipUnless(MOST.exists() and int(MOST.read_text()) < 1 << 21, "no limit on mappings that a test can reach")
    def test_no_more_mappings_is_a_refusal(self):
        # Linux's limit on mappings, ten for an area: the seventh wait or so is refused, with a true message.
        run = said(f"require {ROOT}/tests/support/mappings.fs "
                   ": deeper ( w -- v ) recursive drop ['] deeper spawn task-get ; "
                   ": deep ( -- ) 60 used-up ['] deeper spawn task-get drop ; "
                   "' deep catch rt-many-waits = . waiters @ . current-task @ .")
        self.assertEqual((run.returncode, run.stdout.split()), (0, ["-1", "0", "0"]), run.stderr)
        self.assertIn("no room for the stacks of one more waiting task", run.stderr)

    def test_ctrl_c_goes_to_the_waiter(self):
        # The signal is for Gforth itself, not for the wrapper that tests run it through.
        real = os.environ.get("LEANFORTH_GFORTH") or os.environ["GFORTH"]
        process = subprocess.Popen(program(
            ": spins ( w -- v ) .\\\" ready\\\" cr stdout flush-file drop begin again ; "
            ": waits ( -- ) ['] spins spawn task-get drop ; "
            "' waits catch . waiters @ . current-task @ .".replace('\\"', '"'), real),
            stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        while "ready" not in (line := process.stdout.readline()):
            self.assertTrue(line, "the program ended before the task ran")
        process.send_signal(signal.SIGINT)
        out, error = process.communicate(timeout=30)
        # (A signal in the middle of the flush can have the text written twice.)
        self.assertEqual((process.returncode, out.split()[-3:]), (0, ["-28", "0", "0"]), error)

    def test_a_sync_task_may_wait_for_a_thunk(self):
        # Lean's panic for a wait inside a sync task is Task.get's, not a thunk's.
        run = said("io-promise-new constant p1 io-promise-new constant p2 0 value lazy "
                   ": resolve ( p -- ) 0 box swap io-promise-resolve drop ; "
                   ": computes ( w -- v ) drop p1 promise-m-result @ wait-for 42 box ; "
                   "' computes 1 0 alloc-closure mk-thunk to lazy "
                   ": forces ( w -- v ) drop lazy thunk-get unbox . 0 box ; "
                   ": in-sync ( x w -- v ) 2drop lazy thunk-get unbox . 0 box ; "
                   ": wakes ( w -- v ) drop p2 resolve 0 box ; : frees ( w -- v ) drop p1 resolve 0 box ; "
                   "' in-sync 2 0 alloc-closure p2 promise-m-result @ 0 box 1 io-map-task drop "
                   "' forces spawn drop ' wakes spawn drop ' frees spawn drop drain waiters @ .")
        self.assertEqual((run.returncode, run.stdout.split(), run.stderr), (0, ["42", "42", "0"], ""))

    def test_tasks_that_only_wake_each_other_are_told(self):
        run = said("io-promise-new constant p1 io-promise-new constant p2 "
                   ": resolve ( p -- ) 0 box swap io-promise-resolve drop ; "
                   ": await ( p -- ) promise-m-result @ wait-for ; "
                   ": last ( w -- v ) drop handovers-most 2 - handovers ! p1 resolve p2 resolve 0 box ; "
                   ": one ( w -- v ) drop p1 await 0 box ; : two ( w -- v ) drop p2 await 0 box ; "
                   "' one spawn drop ' two spawn drop ' last spawn drop drain waiters @ .")
        self.assertEqual((run.returncode, run.stdout.split()), (0, ["0"]), run.stderr)
        self.assertEqual(run.stderr.count("LeanForth: tasks only wake each other, and none begins\n"), 1)


if __name__ == "__main__":
    unittest.main()
