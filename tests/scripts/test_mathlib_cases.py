#!/usr/bin/env python3
"""Unit tests of tests/il/mathlib-cases.py (no Lean, no Gforth, no Mathlib): the cases of a text,
their flags and wanted lines, the routine and the daily choice; the module folders of a checkout; a
damaged copy that leaves the original alone; the verdict on every kind of run; and a signal to the
script ending its runs."""
import importlib.util
import os
import pathlib
import signal
import subprocess
import sys
import tempfile
import time
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[2]
SPEC = importlib.util.spec_from_file_location("mathlib_cases", ROOT / "tests/il/mathlib-cases.py")
mc = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(mc)
TEXT = "/- header -/\n-- case a\nimport A\n#check a\n-- case b daily\nimport B\n" \
       "-- case c refused\nimport C\n-- want: no %s\n"


class Cases(unittest.TestCase):
    def test_routine_leaves_out_daily(self):
        self.assertEqual(mc.cases(TEXT, False),
                         [("a", [], "import A\n#check a\n", None), ("c", ["refused"], "import C\n", "no %s")])

    def test_daily_takes_all_and_only_names(self):
        self.assertEqual([c[0] for c in mc.cases(TEXT, True)], ["a", "b", "c"])
        self.assertEqual([c[0] for c in mc.cases(TEXT, False, ("b",))], ["b"])

    def test_committed_cases(self):
        text = mc.CASES.read_text(encoding="utf-8")
        routine, daily = mc.cases(text, False), mc.cases(text, True)
        self.assertGreaterEqual(len(routine), 8)
        self.assertGreaterEqual(len(daily), 30)
        self.assertEqual(len({c[0] for c in daily}), len(daily))
        self.assertTrue(all(c[2].startswith("import ") for c in daily))


class Folders(unittest.TestCase):
    def test_library_path_and_damage(self):
        with tempfile.TemporaryDirectory() as tmp:
            root, out = pathlib.Path(tmp) / "m", pathlib.Path(tmp) / "out"
            qq = root / ".lake/packages/Qq/.lake/build/lib/lean"
            (qq / "Qq").mkdir(parents=True)
            (root / ".lake/build/lib/lean").mkdir(parents=True)
            (root / ".lake/packages/unbuilt").mkdir()
            out.mkdir()
            (qq / "Qq/Typ.ir").write_bytes(b"x" * 3000)
            self.assertEqual(mc.library_path(root), [str(root / ".lake/build/lib/lean"), str(qq)])
            sizes = [(pathlib.Path(mc.damaged(k, root, out)) / "Qq/Typ.ir").stat().st_size
                     for k in ("garbage", "truncated")]
            self.assertEqual(sizes, [7, 1000])
            self.assertEqual((qq / "Qq/Typ.ir").stat().st_size, 3000)


# The script with each case one run that only sleeps, below a shell that notes its number.
SLEEPER = """
import importlib.util, sys
spec = importlib.util.spec_from_file_location("mathlib_cases", sys.argv[1])
mc = importlib.util.module_from_spec(spec)
spec.loader.exec_module(mc)
def run_case(case, args, scratch):
    ours = mc.measured(["bash", "-c", 'sleep 60 & echo $! >"$0"; wait', sys.argv[2]], None)
    return case[0], "stopped", None, ours, ours
mc.run_case = run_case
sys.exit(mc.main(["lean", "--seed-dir", sys.argv[3], "--mathlib", sys.argv[3], "--jobs", "1"]))
"""


def running(pid):
    try:
        return pathlib.Path(f"/proc/{pid}/stat").read_bytes().rsplit(b")", 1)[1].split()[0] != b"Z"
    except OSError:
        return False


class Signals(unittest.TestCase):
    def test_a_signal_to_the_script_ends_its_runs_at_once(self):
        for number in (signal.SIGINT, signal.SIGTERM, signal.SIGHUP):
            with self.subTest(number=number), tempfile.TemporaryDirectory() as tmp:
                root = pathlib.Path(tmp)
                for lake in (root / ".lake", root / ".lake/packages/Qq/.lake"):
                    (lake / "build/lib/lean").mkdir(parents=True)
                (root / "lean.seed").write_bytes(b"")
                note = root / "child"
                script = subprocess.Popen([sys.executable, "-c", SLEEPER, str(ROOT / "tests/il/mathlib-cases.py"),
                                           str(note), tmp], stdout=subprocess.PIPE, text=True)
                self.addCleanup(script.kill)
                deadline = time.monotonic() + 30
                while time.monotonic() < deadline and not (note.exists() and note.read_text().strip()):
                    time.sleep(0.05)
                child = int(note.read_text())
                script.send_signal(number)
                try:
                    said = script.communicate(timeout=20)[0]
                    for _ in range(100):
                        if not running(child):
                            break
                        time.sleep(0.05)
                    self.assertEqual((script.returncode, running(child)), (130, False), said)
                    self.assertEqual(said, "mathlib-cases: interrupted\n")
                finally:
                    if running(child):
                        os.kill(child, signal.SIGKILL)


class Verdicts(unittest.TestCase):
    def test_same(self):
        self.assertEqual(mc.verdict((0, 'x : A\n"ok"\n', ""), (0, "x : A\n", ""), None), "")
        self.assertEqual(mc.verdict((0, '"ok"\n', ""), (0, "", ""), None), "")
        self.assertEqual(mc.verdict((0, 'e\n"failed"\n', ""), (1, "e\n", ""), None), "")

    def test_wrong(self):
        for ours, lean in (((0, 'y\n"ok"\n', ""), (0, "x\n", "")), ((0, 'x\n"ok"\n', ""), (1, "x\n", "")),
                           ((0, 'x\n"failed"\n', ""), (0, "x\n", "")), ((5, 'x\n"ok"\n', ""), (0, "x\n", "")),
                           ((0, "x\n", ""), (0, "x\n", "")), ((0, "", "stopped"), (0, "", ""))):
            self.assertTrue(mc.verdict(ours, lean, None), (ours, lean))

    def test_wanted_refusal(self):
        self.assertEqual(mc.verdict((0, 'f: no A\n"failed"\n', ""), (0, "", ""), "no A"), "")
        self.assertTrue(mc.verdict((0, 'f: no A\n"ok"\n', ""), (0, "", ""), "no A"))
        self.assertTrue(mc.verdict((0, 'fine\n"failed"\n', ""), (0, "", ""), "no A"))


if __name__ == "__main__":
    unittest.main()
