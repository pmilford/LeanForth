#!/usr/bin/env python3
"""Tests of the planted-fault runner, scripts/mutants.py (make test-mutants).

Run from the repository root: python3 tests/mutants/test_mutants.py

Each case builds a small tree in a temporary directory (a file and a shell
test that fails when the file loses its first line), writes a fault list
beside it and runs the runner on that tree. It checks the reported verdicts
and the exit status for every result the runner can give (caught, survived
as listed, survived unexpectedly, caught though listed as surviving, stale,
timed out, a failing control, a malformed list, a temporary directory inside
the tree), and after every run that the tree is exactly as before: the same
files with the same bytes and modification times. A test that changes or
removes a file of its copy is an error of its fault (or of the controls), and
the next test finds the copy, its scratch folder and its temporary folder as
they were (2026-11-20: one fault's test wrote over a fixture of the copy and
spoiled the 600 faults after it); new files are named and removed. The last case checks that
the checked-in list, tests/mutants/faults.toml with tests/mutants/faults.d/, is well formed.
The files of a faults.d folder beside a list are read as part of it: their faults run, an id
given in two files and a malformed file refuse the whole list (fail closed), and the history
rule follows a fault across files. Needs only
Python 3.11 and bash; runs no Forth.
"""
import contextlib
import io
import os
import re
import resource
import sys
import tempfile
import time
import unittest
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
import mutants  # noqa: E402

CHECK = "#!/bin/sh\ngrep -qx alpha src/word.txt\n"
def alive(pid):
    """Whether pid runs, half a second given to a process just killed (an ended one is no more)."""
    for _ in range(25):
        try:
            if Path(f"/proc/{pid}/stat").read_bytes().rsplit(b")", 1)[1].split()[0] == b"Z":
                return False
        except OSError:
            return False
        time.sleep(0.02)
    return True


SLOW = "#!/bin/sh\ngrep -qx alpha src/word.txt || sleep 30\n"
# Uses 400 MB for some seconds when alpha is gone, and says that all is well.
GROWS = """import pathlib, time
if "alpha" not in pathlib.Path("src/word.txt").read_text():
    taken = bytearray(400 << 20)
    time.sleep(8)
"""


def entry(ident, old, new, test="sh check.sh", **extra):
    lines = [f"[[fault]]", f'id = "{ident}"', 'file = "src/word.txt"',
             f"old = '''{old}'''", f"new = '''{new}'''", f'test = "{test}"',
             'reason = "planted for the runner test"']
    lines += [f'{key} = "{value}"' if isinstance(value, str) else
              f"{key} = {str(value).lower()}" for key, value in extra.items()]
    return "\n".join(lines) + "\n\n"


CAUGHT = entry("drops-alpha", "alpha", "gamma")
EQUIVALENT = entry("changes-beta", "beta", "delta", equivalent="check.sh reads alpha only")
GAP_CAUGHT = entry("gap-but-caught", "alpha", "gamma", gap="said to be untested")
SURVIVOR = entry("unseen", "beta", "delta")
STALE = entry("gone", "omega", "psi")


def snapshot(root):
    """Every file under root with its bytes and modification time."""
    return {str(path.relative_to(root)): (path.read_bytes(), path.stat().st_mtime_ns)
            for path in sorted(root.rglob("*")) if path.is_file()}


class RunnerTest(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory(prefix="mutants-test-")
        base = Path(self.temporary.name)
        self.root = base / "tree"
        (self.root / "src").mkdir(parents=True)
        (self.root / "src/word.txt").write_text("alpha\nbeta\n")
        (self.root / "check.sh").write_text(CHECK)
        (self.root / "slow.sh").write_text(SLOW)
        (self.root / "grows.py").write_text(GROWS)
        self.list = base / "faults.toml"
        self.before = snapshot(self.root)

    def tearDown(self):
        self.temporary.cleanup()

    def run_list(self, text, *options):
        """(exit status, output) of the runner on the tree with this list."""
        self.list.write_text(text)
        output = io.StringIO()
        with contextlib.redirect_stdout(output):
            status = mutants.main(["--root", str(self.root), "--list", str(self.list),
                                   "--gforth", "gforth", "--timeout", "3", *options])
        self.assertEqual(snapshot(self.root), self.before, "the runner changed the tree")
        return status, output.getvalue()

    def test_caught_and_equivalent(self):
        status, output = self.run_list(CAUGHT + EQUIVALENT)
        self.assertEqual(status, 0, output)
        self.assertRegex(output, r"(?m)^caught +drops-alpha")
        self.assertRegex(output, r"(?m)^survived \(known equivalent\) +changes-beta")
        self.assertIn("2 run, 1 caught, 1 survived as listed", output)

    def test_unexpected_survivor_fails(self):
        status, output = self.run_list(CAUGHT + SURVIVOR)
        self.assertEqual(status, 1, output)
        self.assertRegex(output, r"(?m)^SURVIVED +unseen")

    def test_listed_survivor_caught_fails(self):
        status, output = self.run_list(GAP_CAUGHT)
        self.assertEqual(status, 1, output)
        self.assertRegex(output, r"(?m)^CAUGHT, listed as known gap +gap-but-caught")

    def test_stale_entry_fails(self):
        status, output = self.run_list(CAUGHT + STALE)
        self.assertEqual(status, 1, output)
        self.assertRegex(output, r"(?m)^STALE +gone +src/word.txt: old text found 0 times")
        self.assertRegex(output, r"(?m)^caught +drops-alpha")

    def test_an_entry_whose_test_file_is_missing_is_stale(self):
        """2027-01-01: a fault named a test that nobody had written, and --check said nothing."""
        gone = entry("no-test", "alpha", "gamma", test="sh tests/none.sh Some.case")
        status, output = self.run_list(gone + CAUGHT, "--check")
        self.assertEqual(status, 1, output)
        self.assertRegex(output, r"(?m)^STALE +no-test +src/word.txt: its test names tests/none.sh, which is not there")
        self.assertIn("1 stale", output)

    def test_check_runs_nothing(self):
        status, output = self.run_list(CAUGHT + STALE, "--check")
        self.assertEqual(status, 1, output)
        self.assertNotIn("caught", output)
        status, output = self.run_list(CAUGHT, "--check")
        self.assertEqual(status, 0, output)

    def test_quick_and_only(self):
        quick = entry("quick-one", "alpha", "gamma", quick=True)
        status, output = self.run_list(quick + SURVIVOR, "--quick")
        self.assertEqual(status, 0, output)
        self.assertIn("1 run, 1 caught", output)
        status, output = self.run_list(CAUGHT + SURVIVOR, "--only", "drops-alpha")
        self.assertEqual(status, 0, output)
        status, output = self.run_list(CAUGHT, "--only", "nonesuch")
        self.assertEqual(status, 2, output)

    def test_tools_path_in_a_test_fails_the_check(self):
        """A relative .tools/ path exists only in the main checkout: --check refuses it."""
        for test in ("LEAN=.tools/elan/bin/lean sh check.sh", "./.tools/gforth/bin/gforth x.fs",
                     'sh $PWD/.tools/x', "cd . && .tools/a/b"):
            status, output = self.run_list(entry("uses-tools", "alpha", "gamma", test=test), "--check")
            self.assertEqual(status, 1, (test, output))
            self.assertRegex(output, r"(?m)^TOOLS PATH +uses-tools")
            self.assertIn("1 tests naming .tools/", output)
        for test in ("sh check.sh", "/home/me/.tools/gforth/bin/gforth check.sh", "$GFORTH check.sh",
                     "sh check.sh # not.tools/ here"):
            status, output = self.run_list(entry("fine", "alpha", "gamma", test=test), "--check")
            self.assertEqual(status, 0, (test, output))
            self.assertIn("0 tests naming .tools/", output)

    def test_the_checked_in_list_names_no_tools_path(self):
        self.assertEqual(mutants.tools_path_faults(mutants.load_list(ROOT / mutants.DEFAULT_LIST)), [])

    def list_with_slow_first(self):
        """Four faults, the first slowest, with every kind of result, for the parallel runs."""
        slow = entry("slow-first", "alpha", "gamma", test="sh slow-caught.sh")
        return slow + CAUGHT + EQUIVALENT + SURVIVOR + GAP_CAUGHT

    def write_slow_caught(self):
        (self.root / "slow-caught.sh").write_text("#!/bin/sh\nsleep 1\ngrep -qx alpha src/word.txt\n")
        self.before = snapshot(self.root)

    @staticmethod
    def without_times(output):
        return re.sub(r" +\d+\.\ds$", "", output, flags=re.M)

    def test_parallel_output_is_the_serial_output(self):
        self.write_slow_caught()
        text = self.list_with_slow_first()
        serial = self.run_list(text, "--jobs", "1")
        for jobs in ("2", "4", "9"):
            parallel = self.run_list(text, "--jobs", jobs)
            self.assertEqual(parallel[0], serial[0], (jobs, parallel))
            self.assertEqual(self.without_times(parallel[1]), self.without_times(serial[1]), jobs)
        self.assertEqual(serial[0], 1, serial)
        self.assertRegex(serial[1], r"(?m)^slow-first|^caught +slow-first")
        order = re.findall(r"(?m)^(?:caught|survived|SURVIVED|CAUGHT)[^\n]*?(\S+) +exit", serial[1])
        self.assertEqual(order, ["slow-first", "drops-alpha", "changes-beta", "unseen", "gap-but-caught"])

    def test_no_crash_dump(self):
        """Controls and faults run with a core limit of 1 byte (scripts/core_limit.py), whatever this test's own is."""
        resource.setrlimit(resource.RLIMIT_CORE, (0, resource.getrlimit(resource.RLIMIT_CORE)[1]))
        limit = "grep -q '^Max core file size  *1  *1 ' /proc/self/limits"
        text = (entry("control-needs-the-limit", "alpha", "gamma", test=f"{limit} && sh check.sh") +
                entry("fault-has-the-limit", "beta", "delta", test=f"{limit}", equivalent="only the limit is read"))
        status, output = self.run_list(text)
        self.assertEqual(status, 0, output)

    def test_faults_run_at_once_each_in_its_own_copy(self):
        """Two tests that both see their own fault planted, and each other's marker: only side
        by side, in copies of their own, can both find the other's marker in time."""
        folder = self.list.parent / "markers"
        folder.mkdir()
        script = ("#!/bin/sh\nif ! grep -qx alpha src/word.txt; then\n  touch \"$1/run-$2\"\n"
                  "  for i in 1 2 3 4 5 6 7 8 9 10 11 12; do [ -e \"$1/run-$3\" ] && break; sleep 0.2; done\n"
                  "  [ -e \"$1/run-$3\" ] && touch \"$1/both-$2\"\n  exit 1\nfi\nexit 0\n")
        (self.root / "meet.sh").write_text(script)
        self.before = snapshot(self.root)
        text = (entry("first-one", "alpha", "gamma", test=f"sh meet.sh {folder} a b") +
                entry("second-one", "alpha", "delta", test=f"sh meet.sh {folder} b a"))
        status, output = self.run_list(text, "--jobs", "2", "--timeout", "20")
        self.assertEqual(status, 0, output)
        self.assertEqual(sorted(p.name for p in folder.iterdir()), ["both-a", "both-b", "run-a", "run-b"])

    def test_serial_run_does_not_meet(self):
        folder = self.list.parent / "markers"
        folder.mkdir()
        (self.root / "meet.sh").write_text("#!/bin/sh\nif ! grep -qx alpha src/word.txt; then\n"
                                           f"  touch {folder}/run-$1\n  [ -e {folder}/run-$2 ] && touch {folder}/both-$1\nfi\n"
                                           "grep -qx alpha src/word.txt\n")
        self.before = snapshot(self.root)
        text = (entry("first-one", "alpha", "gamma", test="sh meet.sh a b") +
                entry("second-one", "alpha", "delta", test="sh meet.sh b a"))
        status, output = self.run_list(text, "--jobs", "1")
        self.assertEqual(status, 0, output)
        self.assertEqual(sorted(p.name for p in folder.iterdir()), ["both-b", "run-a", "run-b"],
                         "serial: the second fault's run finds the first's marker, never the reverse")

    def test_controls_run_once_whatever_the_jobs(self):
        folder = self.list.parent / "controls"
        folder.mkdir()
        (self.root / "count.sh").write_text(f"#!/bin/sh\necho x >> {folder}/log\ngrep -qx alpha src/word.txt\n")
        self.before = snapshot(self.root)
        text = entry("one", "alpha", "gamma", test="sh count.sh") + entry("two", "alpha", "delta", test="sh count.sh")
        status, output = self.run_list(text, "--jobs", "2")
        self.assertEqual(status, 0, output)
        self.assertEqual(len((folder / "log").read_text().split()), 3, "one control and two faults")

    def write_spoiler(self, action):
        """src/other.txt, read by fixture.sh, and spoil.sh: a test that catches the planted fault
        and, only then, does action to the copy (as cli-check-direct-unguarded's test wrote a run
        record over tests/reference/composition.ndjson when the fault was planted)."""
        (self.root / "src/other.txt").write_text("clean\n")
        (self.root / "spoil.sh").write_text(
            f"#!/bin/sh\ngrep -qx alpha src/word.txt && exit 0\n{action}\nexit 1\n")
        (self.root / "fixture.sh").write_text(
            "#!/bin/sh\ngrep -qx clean src/other.txt && test ! -e src/new.txt\n")
        self.before = snapshot(self.root)
        # The spoiler first; then a fault that survives, as listed, only on a clean copy.
        return (entry("spoils", "alpha", "gamma", test="sh spoil.sh") +
                entry("reads-fixture", "beta", "delta", test="sh fixture.sh",
                      equivalent="fixture.sh reads src/other.txt only"))

    def test_a_test_that_changes_its_copy_is_an_error(self):
        for action in ("echo spoiled > src/other.txt", "rm src/other.txt",
                       "chmod a+x src/other.txt", "echo x >> check.sh"):
            text = self.write_spoiler(action)
            for jobs in ("1", "2"):
                status, output = self.run_list(text, "--jobs", jobs)
                self.assertEqual(status, 1, (action, output))
                self.assertRegex(output, r"(?m)^CHANGED THE COPY \(caught\) +spoils +exit 1", action)
                changed = "check.sh" if "check.sh" in action else "src/other.txt"
                self.assertIn(f"its test changed or removed files of its copy (rebuilt): {changed};",
                              output)
                self.assertRegex(output, r"(?m)^survived \(known equivalent\) +reads-fixture",
                                 (action, jobs, "the next test must find the copy rebuilt"))
                self.assertIn("1 not as listed (1 changed their copy)", output)

    def test_new_files_are_named_and_removed(self):
        text = self.write_spoiler("touch src/new.txt")
        status, output = self.run_list(text, "--jobs", "1")
        self.assertEqual(status, 0, output)
        self.assertRegex(output, r"(?m)^caught +spoils +exit 1")
        self.assertIn("note: its test left new files in its copy (removed): src/new.txt", output)
        self.assertRegex(output, r"(?m)^survived \(known equivalent\) +reads-fixture")
        self.assertIn("0 not as listed (0 changed their copy)", output)

    def test_scratch_and_temporary_folders_start_empty(self):
        (self.root / "leave.sh").write_text(
            '#!/bin/sh\ntouch "$LF_TEST_SCRATCH/left" "$TMPDIR/left"\ngrep -qx alpha src/word.txt\n')
        (self.root / "find.sh").write_text(
            '#!/bin/sh\ntest -d "$LF_TEST_SCRATCH" && test -d "$TMPDIR" && '
            'test -z "$(ls -A "$LF_TEST_SCRATCH")" && test -z "$(ls -A "$TMPDIR")"\n')
        self.before = snapshot(self.root)
        text = (entry("leaves", "alpha", "gamma", test="sh leave.sh") +
                entry("finds-none", "beta", "delta", test="sh find.sh", equivalent="find.sh only looks"))
        for jobs in ("1", "2"):
            status, output = self.run_list(text, "--jobs", jobs)
            self.assertEqual(status, 0, output)
            self.assertRegex(output, r"(?m)^survived \(known equivalent\) +finds-none")
            self.assertNotIn("note:", output)

    def test_a_control_that_changes_its_copy_fails(self):
        (self.root / "dirty.sh").write_text("#!/bin/sh\necho x >> src/word.txt\nexit 0\n")
        self.before = snapshot(self.root)
        status, output = self.run_list(entry("dirty", "alpha", "gamma", test="sh dirty.sh"))
        self.assertEqual(status, 2, output)
        self.assertIn("control FAILED (changed the copy) on the unchanged copy: sh dirty.sh", output)
        self.assertIn("files of its copy (rebuilt): src/word.txt;", output)

    def test_tree_state_sees_content_mode_links_and_folders(self):
        top = Path(self.temporary.name) / "state"
        (top / "a").mkdir(parents=True)
        (top / "a/f").write_text("x")
        (top / "link").symlink_to("a/f")
        before = mutants.tree_state(top)
        self.assertEqual(sorted(before), ["a", "a/f", "link"])
        self.assertEqual(mutants.departures(before, before), ([], []))
        for change, want in ((lambda: (top / "a/f").write_text("y"), (["a/f"], [])),
                             (lambda: (top / "a/f").chmod(0o700), (["a/f"], [])),
                             (lambda: ((top / "link").unlink(), (top / "link").symlink_to("a")),
                              (["link"], [])),
                             (lambda: (top / "a/g").mkdir(), ([], ["a/g"]))):
            change()
            self.assertEqual(mutants.departures(mutants.tree_state(top), before), want)
            for path in ("a/f", "link", "a/g"):
                target = top / path
                if target.is_symlink():
                    target.unlink()
                elif target.is_dir():
                    target.rmdir()
            (top / "a/f").write_text("x")
            (top / "a/f").chmod(before["a/f"][2])
            (top / "link").symlink_to("a/f")
            self.assertEqual(mutants.departures(mutants.tree_state(top), before), ([], []))

    def test_parallel_failing_control_stops(self):
        status, output = self.run_list(entry("broken", "alpha", "gamma", test="false"), "--jobs", "3")
        self.assertEqual(status, 2, output)
        self.assertIn("control FAILED", output)

    def test_timeout_counts_as_caught(self):
        status, output = self.run_list(entry("hangs", "alpha", "gamma", test="sh slow.sh"))
        self.assertEqual(status, 0, output)
        self.assertRegex(output, r"(?m)^caught +hangs +timeout")

    def test_the_limit_is_of_processor_time(self):
        # One second allowed: a loop is ended for the second it used, a test that waits longer is not.
        start = time.monotonic()
        status, _ = mutants.run_test("while :; do :; done", self.root, os.environ, 1)
        self.assertNotIn(status, (0, None))
        self.assertEqual(mutants.run_test("sleep 2; echo end", self.root, os.environ, 1), (0, b"end\n"))
        self.assertEqual(mutants.run_test("sleep 60", self.root, os.environ, 1)[0], None)
        self.assertLess(time.monotonic() - start, 50)

    def test_a_test_that_takes_too_much_memory_is_ended(self):
        # Told as caught when a fault does it, and a failure when the unchanged copy does. (200 MB allowed here.)
        self.addCleanup(setattr, mutants, "MEMORY", mutants.MEMORY)
        mutants.MEMORY = 200 << 10
        status, output = self.run_list(entry("grows", "alpha", "gamma", test="python3 grows.py || true"))
        self.assertEqual(status, 0, output)
        self.assertRegex(output, r"(?m)^caught +grows +exit 137")
        (self.root / "src/word.txt").write_text("gamma\nbeta\n")
        self.before = snapshot(self.root)
        status, output = self.run_list(entry("grows", "beta", "delta", test="python3 grows.py"))
        self.assertNotEqual(status, 0)
        self.assertRegex(output, r"control FAILED \(exit 137\)[^\0]*used more memory")
        # Its name cut inside a character, as the system cuts one at 15 bytes, does not end the watch.
        name = "open('/proc/self/comm', 'wb').write(b'cut\\xc3'); "
        grows = (self.root / "grows.py").read_text()
        (self.root / "named.py").write_text(name + "\n" + grows)
        self.assertEqual(mutants.run_test("python3 named.py", self.root, os.environ, 60)[0], 137)

    def test_no_test_goes_on_when_its_watch_cannot_start(self):
        def refused(thread):
            raise RuntimeError("can't start new thread")
        started, popen = [], mutants.subprocess.Popen
        def noted(*args, **options):
            started.append(popen(*args, **options))
            return started[-1]
        # A process that starts a program shows no environment, and so no mark, for up to 10 ms on a busy machine
        # (2026-12-28; `sleep 60` is a second program after bash): the second time none shows its mark.
        for marked in (mutants.marked, lambda *of: []):
            with self.subTest(marked=marked), mock.patch.object(mutants, "marked", marked), \
                    mock.patch.object(mutants.threading.Thread, "start", refused), \
                    mock.patch.object(mutants.subprocess, "Popen", noted), self.assertRaises(RuntimeError):
                mutants.run_test("sleep 60", self.root, os.environ, 60)
            self.assertIsNotNone(started[-1].wait(10))

    def test_nothing_a_test_started_outlives_it(self):
        # In a session of its own, its output elsewhere: a kill of the test's group misses it.
        left = "setsid sleep 60 >/dev/null 2>&1 & echo $!; "
        for ending, limit, want in (("sleep 0.5", 5, 0), ("sleep 60", 1, None)):
            with self.subTest(ending=ending):
                status, output = mutants.run_test(left + ending, self.root, os.environ, limit)
                self.assertEqual(status, want)
                self.assertFalse(alive(int(output)))
        # One that holds the test's output does not hold up the end either.
        start = time.monotonic()
        self.assertIsNone(mutants.run_test("setsid sleep 60 & sleep 60", self.root, os.environ, 1)[0])
        self.assertLess(time.monotonic() - start, 30)

    def test_change_that_does_not_load_fails(self):
        (self.root / "src/mod.py").write_text("x = 1\n")
        self.before = snapshot(self.root)
        broken = entry("syntax", "x = 1", "x = = 1", test="python3 src/mod.py")
        broken = broken.replace('file = "src/word.txt"', 'file = "src/mod.py"')
        status, output = self.run_list(broken)
        self.assertEqual(status, 1, output)
        self.assertRegex(output, r"(?m)^BROKEN: the change does not load +syntax")

    def module_fault(self, ident, old, new, name="src/mod.py"):
        """A fault of a Python file, whose test would stop any run that ran it."""
        return entry(ident, old, new, test="false").replace('file = "src/word.txt"', f'file = "{name}"')

    def test_load_names_each_fault_that_does_not_load_and_runs_no_test(self):
        (self.root / "src/mod.py").write_text("x = 1\ny = 2\n")
        self.before = snapshot(self.root)
        text = (self.module_fault("fine", "x = 1", "x = 3") +
                self.module_fault("syntax-one", "x = 1", "x = = 1") +
                self.module_fault("syntax-two", "y = 2", "y = (2") +
                self.module_fault("no-check", "alpha", "gamma", name="src/word.txt"))
        status, output = self.run_list(text, "--load", "--jobs", "3")
        self.assertEqual(status, 1, output)
        self.assertEqual(re.findall(r"(?m)^BROKEN: the change does not load +(\S+)", output),
                         ["syntax-one", "syntax-two"])
        self.assertIn("mutants: 2 faults do not load: syntax-one, syntax-two\n", output)
        self.assertRegex(output, r"3 changed files loaded in [0-9.]+s, 1 with no load check")
        self.assertNotIn("control", output)
        status, output = self.run_list(text, "--load", "--only", "fine,no-check")
        self.assertEqual(status, 0, output)
        self.assertIn("1 changed files loaded", output)

    def test_load_says_a_file_that_does_not_load_unchanged(self):
        (self.root / "src/mod.py").write_text("x = = 1\ny = 2\n")
        self.before = snapshot(self.root)
        status, output = self.run_list(self.module_fault("of-a-bad-file", "y = 2", "y = 3"), "--load")
        self.assertEqual(status, 2, output)
        self.assertRegex(output, r"(?m)^UNCHANGED DOES NOT LOAD +of-a-bad-file")

    def test_load_loads_a_forth_file_with_the_gforth_given(self):
        """(A stand-in for Gforth: it says something of a file that holds `broken`.)"""
        gforth = self.list.parent / "fake-gforth"
        gforth.write_text('#!/bin/sh\nfor f; do [ -f "$f" ] && grep -q broken "$f" && echo "$f: undefined"; done\nexit 0\n')
        gforth.chmod(0o755)
        (self.root / "src/mod.fs").write_text(": x 1 ;\n")
        self.before = snapshot(self.root)
        text = (self.module_fault("fine-word", ": x 1", ": x 2", name="src/mod.fs") +
                self.module_fault("broken-word", "1 ;", "broken ;", name="src/mod.fs"))
        status, output = self.run_list(text, "--load", "--gforth", str(gforth))
        self.assertEqual(status, 1, output)
        self.assertIn("mutants: 1 faults do not load: broken-word\n", output)

    def test_load_with_check_does_both(self):
        status, output = self.run_list(CAUGHT + STALE, "--check", "--load")
        self.assertEqual(status, 1, output)
        self.assertRegex(output, r"(?m)^STALE +gone")
        self.assertIn("2 entries, 1 stale", output)
        self.assertIn("with no load check", output)
        status, output = self.run_list(CAUGHT, "--check", "--load")
        self.assertEqual(status, 0, output)
        uses = entry("uses-tools", "alpha", "gamma", test=".tools/a")   # a failed check, nothing stale
        self.assertEqual(self.run_list(uses, "--check", "--load")[0], 1)

    def test_failing_control_stops(self):
        status, output = self.run_list(entry("broken", "alpha", "gamma", test="false"))
        self.assertEqual(status, 2, output)
        self.assertIn("control FAILED", output)

    def test_temporary_directory_inside_tree_refused(self):
        status, output = self.run_list(CAUGHT, "--tmpdir", str(self.root / "src"))
        self.assertEqual(status, 2, output)
        self.assertIn("refused", output)

    def test_malformed_lists_refused(self):
        for text in ('[[fault]]\nid = "x"\n',
                     CAUGHT + CAUGHT,
                     CAUGHT.replace('file = "src/word.txt"', 'file = "../word.txt"'),
                     entry("same", "alpha", "alpha"),
                     entry("both", "alpha", "gamma", gap="g", equivalent="e"),
                     CAUGHT.replace("drops-alpha", "Drops Alpha"),
                     "title = 1\n" + CAUGHT):
            status, output = self.run_list(text)
            self.assertEqual(status, 2, (text, output))
            self.assertIn("bad fault list", output)

    def faults_d(self, **files):
        folder = self.list.parent / mutants.FAULTS_DIR
        folder.mkdir(exist_ok=True)
        for name, text in files.items():
            (folder / f"{name}.toml").write_text(text)

    def test_faults_d_files_are_part_of_the_list(self):
        self.faults_d(tactic=EQUIVALENT)
        (self.list.parent / mutants.FAULTS_DIR / "notes.txt").write_text("not a fault file\n")
        status, output = self.run_list(CAUGHT)
        self.assertEqual(status, 0, output)
        self.assertRegex(output, r"(?m)^caught +drops-alpha")
        self.assertRegex(output, r"(?m)^survived \(known equivalent\) +changes-beta")
        self.assertIn("2 run, 1 caught, 1 survived as listed", output)
        status, output = self.run_list(CAUGHT, "--only", "changes-beta")
        self.assertEqual(status, 0, output)
        self.assertEqual([f["id"] for f in mutants.load_list(self.list)], ["drops-alpha", "changes-beta"])

    def test_faults_d_id_given_twice_refused(self):
        self.faults_d(tactic=CAUGHT.replace("gamma", "epsilon"))
        status, output = self.run_list(CAUGHT)
        self.assertEqual(status, 2, output)
        self.assertIn("bad fault list", output)
        self.assertIn("faults.d/tactic.toml: fault drops-alpha: id must be unique", output)
        self.faults_d(tactic=SURVIVOR, other=SURVIVOR.replace("delta", "eta"))
        status, output = self.run_list(CAUGHT)
        self.assertEqual(status, 2, output)
        self.assertIn("other.toml gives it too", output)

    def test_malformed_faults_d_file_refused(self):
        for text in ("[[fault]\nid = broken\n", "title = 1\n" + SURVIVOR, '[[fault]]\nid = "x"\n', ""):
            self.faults_d(tactic=text)
            status, output = self.run_list(CAUGHT)
            self.assertEqual(status, 2, (text, output))
            self.assertIn("bad fault list", output)
            self.assertIn("tactic.toml", output)
            status, output = self.run_list(CAUGHT, "--check")
            self.assertEqual(status, 2, (text, output))

    def test_checked_in_list_keeps_the_history_rule(self):
        status = mutants.main(["--root", str(ROOT), "--history"])
        self.assertEqual(status, 0)

    def test_checked_in_list_is_well_formed(self):
        faults = mutants.load_list(ROOT / mutants.DEFAULT_LIST)
        self.assertGreaterEqual(len(faults), 40)
        for fault in faults:
            self.assertTrue((ROOT / fault["file"]).is_file(), fault["id"])


class HistoryTest(unittest.TestCase):
    """The history rule (plan 9.4.8j) on a throw-away git repository: a commit that changes
    an existing fault's replacement text must name the fault."""

    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory(prefix="mutants-history-")
        self.root = Path(self.temporary.name)
        (self.root / "src").mkdir()
        (self.root / "src/word.txt").write_text("alpha\nbeta\n")
        (self.root / "check.sh").write_text(CHECK)
        self.git("init", "-q", "-b", "main")
        self.git("config", "user.email", "test@example.invalid")
        self.git("config", "user.name", "test")
        self.commit(CAUGHT, "the list")
        self.git("checkout", "-q", "-b", "work")

    def tearDown(self):
        self.temporary.cleanup()

    def git(self, *args):
        mutants.subprocess.run(["git", "-C", str(self.root), *args], check=True,
                               capture_output=True)

    def commit(self, text, message):
        (self.root / "tests").mkdir(exist_ok=True)
        (self.root / mutants.DEFAULT_LIST).parent.mkdir(parents=True, exist_ok=True)
        (self.root / mutants.DEFAULT_LIST).write_text(text)
        self.git("add", "-A")
        self.git("commit", "-q", "-m", message)

    def check(self, *options):
        output = io.StringIO()
        with contextlib.redirect_stdout(output):
            status = mutants.main(["--root", str(self.root), *options])
        return status, output.getvalue()

    def test_load_is_limited_to_the_faults_the_branch_touched(self):
        (self.root / "src/mod.py").write_text("x = 1\ny = 2\nz = 3\n")

        def fault(ident, old, new):
            return entry(ident, old, new).replace('file = "src/word.txt"', 'file = "src/mod.py"')
        old = fault("old-broken", "x = 1", "x = = 1") + fault("old-changed", "y = 2", "y = 4")
        self.git("checkout", "-q", "main")
        self.commit(old, "two faults")
        self.git("checkout", "-q", "work")
        self.git("merge", "-q", "--ff-only", "main")
        status, output = self.check("--load", "--base", "main")
        self.assertEqual(status, 0, output)
        self.assertIn("0 changed files loaded", output)
        changed = old.replace("y = 4", "y = (4") + fault("new-broken", "z = 3", "z = [3")
        self.commit(changed, "old-changed now broken, and a new one")
        for committed in (True, False):
            if not committed:           # the working tree's list counts as well
                (self.root / mutants.DEFAULT_LIST).write_text(changed + fault("not-committed", "z = 3", "z = {"))
            status, output = self.check("--load", "--base", "main")
            self.assertEqual(status, 1, output)
            names = ["old-changed", "new-broken"] + ([] if committed else ["not-committed"])
            self.assertEqual(re.findall(r"(?m)^BROKEN: the change does not load +(\S+)", output), names)
        status, output = self.check("--load")
        self.assertIn("4 faults do not load: old-broken,", output)
        status, output = self.check("--load", "--base", "no-such-ref")
        self.assertEqual(status, 2, output)
        self.assertIn("no merge base", output)

    def test_an_unnamed_replacement_fails(self):
        self.commit(CAUGHT.replace("gamma", "epsilon"), "rewrite a fault quietly")
        for option in ("--history", "--check"):
            status, output = self.check(option)
            self.assertEqual(status, 1, output)
            self.assertRegex(output, r"(?m)^REPLACED UNNAMED +drops-alpha +commit [0-9a-f]+ ")

    def test_a_named_replacement_passes(self):
        self.commit(CAUGHT.replace("gamma", "epsilon"), "Re-target drops-alpha at epsilon")
        self.assertEqual(self.check("--history")[0], 0)
        self.assertEqual(self.check("--check")[0], 0)

    def test_a_name_inside_another_id_does_not_count(self):
        self.commit(CAUGHT.replace("gamma", "epsilon"), "Re-target drops-alpha-two")
        self.assertEqual(self.check("--history")[0], 1)

    def test_reason_and_new_faults_are_free(self):
        changed = CAUGHT.replace("planted for the runner test", "another reason")
        self.commit(changed + entry("new-one", "beta", "delta"), "add a fault, reword one")
        self.assertEqual(self.check("--history")[0], 0)

    def test_an_unnamed_retarget_fails(self):
        # Review reuse-out-2 L2: changing a fault's old text or its file is a change too.
        self.commit(CAUGHT.replace("old = '''alpha'''", "old = '''beta'''"), "retarget quietly")
        self.assertEqual(self.check("--history")[0], 1)
        self.commit(CAUGHT.replace('file = "src/word.txt"', 'file = "src/other.txt"'), "move it")
        status, output = self.check("--history")
        self.assertEqual(status, 1, output)
        self.assertEqual(output.count("REPLACED UNNAMED"), 2, output)

    def test_a_commit_before_the_rule_is_held_to_new_only(self):
        # A commit whose own scripts/mutants.py lacks RETARGET_RULE is judged as it was then.
        (self.root / "scripts").mkdir(exist_ok=True)
        (self.root / "scripts/mutants.py").write_text("# the older rule\n")
        self.commit(CAUGHT.replace("old = '''alpha'''", "old = '''beta'''"), "retarget quietly")
        self.assertEqual(self.check("--history")[0], 0)
        self.commit(CAUGHT.replace("gamma", "epsilon"), "rewrite quietly")
        self.assertEqual(self.check("--history")[0], 1)

    def test_a_later_commit_names_an_earlier_change(self):
        # Slice S1's fix round: a later commit that cites the earlier one and names the fault.
        self.commit(CAUGHT.replace("gamma", "epsilon"), "rewrite a fault quietly")
        earlier = mutants.git_text(self.root, "rev-parse", "HEAD").strip()
        for k, (message, status) in enumerate(((f"Name {earlier[:12]}'s drops-alpha-two", 1),
                                               (f"Name drops-alpha of {earlier[:11]}", 1),
                                               (f"Name {earlier[:12]}'s drops-alpha", 0))):
            (self.root / "src/word.txt").write_text(f"alpha\nbeta\n{k}\n")
            self.commit(CAUGHT.replace("gamma", "epsilon"), message)
            self.assertEqual(self.check("--history")[0], status, message)

    def test_a_named_retarget_passes(self):
        self.commit(CAUGHT.replace("old = '''alpha'''", "old = '''beta'''"), "Re-target drops-alpha")
        self.assertEqual(self.check("--history")[0], 0)

    def test_a_broken_list_hides_nothing(self):
        # Review reuse-out-2 L2: a commit that breaks the list and changes a fault, then one
        # that repairs it, still needs the name; it is compared with the last list that parsed.
        changed = CAUGHT.replace("gamma", "epsilon")
        self.commit(changed + "[[fault]\nid = broken\n", "break the list")
        self.commit(changed, "repair the list")
        status, output = self.check("--history")
        self.assertEqual(status, 1, output)
        self.assertRegex(output, r"(?m)^REPLACED UNNAMED +drops-alpha +commit [0-9a-f]+ ")
        self.commit(CAUGHT.replace("gamma", "zeta"), "Re-target drops-alpha at zeta")
        self.assertEqual(self.check("--history")[0], 1)

    def test_only_the_branch_is_read(self):
        self.commit(CAUGHT.replace("gamma", "epsilon"), "Re-target drops-alpha")
        self.git("checkout", "-q", "main")
        self.commit(CAUGHT.replace("gamma", "zeta"), "a quiet change on main itself")
        self.assertEqual(self.check("--history")[0], 0)
        self.assertEqual(self.check("--history", "--base", "HEAD~1")[0], 1)

    def test_a_merge_counts_only_new_text(self):
        self.commit(CAUGHT.replace("gamma", "epsilon"), "Re-target drops-alpha")
        self.git("checkout", "-q", "main")
        self.commit(CAUGHT + entry("on-main", "beta", "delta"), "add a fault on main")
        self.git("checkout", "-q", "work")
        self.git("merge", "-q", "--no-edit", "main")
        self.assertEqual(self.check("--history")[0], 0)

    def commit_d(self, name, text, message):
        folder = self.root / Path(mutants.DEFAULT_LIST).parent / mutants.FAULTS_DIR
        folder.mkdir(parents=True, exist_ok=True)
        (folder / f"{name}.toml").write_text(text)
        self.git("add", "-A")
        self.git("commit", "-q", "-m", message)

    def test_history_follows_faults_d(self):
        # A fault moved unchanged into faults.d is no change; one changed there needs its name.
        (self.root / mutants.DEFAULT_LIST).write_text(SURVIVOR)
        self.commit_d("tactic", CAUGHT, "move a fault into faults.d")
        self.assertEqual(self.check("--history")[0], 0)
        self.commit_d("tactic", CAUGHT.replace("gamma", "epsilon"), "rewrite it quietly")
        status, output = self.check("--history")
        self.assertEqual(status, 1, output)
        self.assertRegex(output, r"(?m)^REPLACED UNNAMED +drops-alpha +commit [0-9a-f]+ ")

    def test_no_repository_passes(self):
        self.git("checkout", "-q", "main")
        status, output = self.check("--history", "--base", "no-such-branch")
        self.assertEqual(status, 0, output)


if __name__ == "__main__":
    os.chdir(ROOT)
    unittest.main(verbosity=1)
