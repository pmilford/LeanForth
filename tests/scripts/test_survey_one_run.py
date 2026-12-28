#!/usr/bin/env python3
"""Unit tests of scripts/survey_one_run.py, the way --one-run of scripts/mathlib-survey.py (no Lean, no seeds,
no Gforth, no Mathlib): over a fake `elab --all` and the made-up Mathlib of test_mathlib_survey.py, whose fake
elab does each file: the same verdicts as in the other way; what is stored of a run that is cut, killed or
stopped, and what --resume then runs; what --results says that the end of the run does not; the figures.

Usage (from the repository root): python3 tests/scripts/test_survey_one_run.py
"""
import json
import os
import pathlib
import signal
import subprocess
import sys
import time
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tests/scripts"))
import test_mathlib_survey as base  # noqa: E402

ms, one = base.ms, base.ms.survey_one_run

# `elab --all`: each file by the fake elab below it. $FAKE_ALL (JSON) says what goes wrong: "cut" ends the run
# with that status before the file of that number, "forge" has --results say status 0 of every file, "slow" waits
# before that file, "apart" checks that file by a process of its own. "lies" is what a file's code does to the
# run's output before the run writes its end: made-up last words, every file with status 0, written far into it
# ("inside"), or into a file of its name ("name"); "killed" then ends the run by signal 9, "late" changes
# LeanForth's code before the end.
FAKE_ALL = r'''
import json, os, pathlib, subprocess, sys, time
args = sys.argv[1:]
if "--all" not in args:
    exec(compile(open(sys.argv[0] + ".one").read(), "one", "exec"))
def option(name):
    return args[args.index(name) + 1]
assert args[0] == "elab" and "--json" in args and "--compare-all" in args and os.environ["GFORTH"], args
with open(os.environ["FAKE_LOG"] + ".all", "a") as log:
    log.write(json.dumps({"cwd": os.getcwd(), "args": args}) + "\n")
wrong = json.loads(os.environ.get("FAKE_ALL") or "{}")
files, lines, worst = open(option("--all")).read().split(), [], 0
for number, path in enumerate(files):
    if wrong.get("cut") == number:
        sys.exit(5)
    if wrong.get("slow") == number:
        open(os.environ["FAKE_LOG"] + ".child", "w").write(str(os.getpid()))
        time.sleep(60)
    olean = os.path.abspath(".lake/build/lib/lean/" + path[:-5] + ".olean")
    module = ["-o", option("-o") + "/" + path[:-5] + ".olean", "--package", option("--package")] if "-o" in args else []
    done = subprocess.run([sys.executable, sys.argv[0], "elab", "--times", "--json", "--compare", olean, *module, path],
                          capture_output=True, text=True)
    found = [json.loads(l) for l in done.stdout.splitlines() if l.startswith("{")]
    report = [x for x in found if "severity" not in x and "times" not in x]
    printed = "".join(json.dumps(x) + "\n" for x in found if "severity" in x)
    status = done.returncode if done.returncode >= 0 else 5
    if not any("format" in x for x in report):
        why = f"the process of this file was ended by signal {-done.returncode}" if done.returncode < 0 else \
            wrong.get("why", "the process of this file ended without its whole message")
        status = 3 if "limit" in why else 5
        report = [{"format": "leanforth-elab-report", "version": "0.1", "stopped": why, "status": status}]
    line = {"format": "leanforth-elab-file", "version": "0.1", "run": 7, "file": path, "status": status, "wallMs": 4000,
            "report": report, "printed": printed}
    line.update({"way": "with-file", "checkedAgain": "two proofs"} if wrong.get("apart") == number else
                {"way": "in-this-run", "cpuMs": 3000})
    lines.append(line)
    worst = max(worst, status)
    with open(option("--results"), "a") as results:
        if wrong.get("forge"):
            line = dict(line, status=0, report=[x for x in report if "reason" not in x])
        results.write(json.dumps(line) + "\n")
with open(option("--results"), "a") as results:
    results.write('{"format":"leanforth-elab-file","file":"half')
print('{"format":"leanforth-elab-all","files":1,"run":7}\n\n')
end = {"format": "leanforth-elab-all", "version": "0.1", "run": 7, "way": "in-this-run", "files": len(files),
       "libraryConstants": 1234, "libraryNotTaken": 5, "libraryFault": bool(wrong.get("fault")), "status": worst}
if wrong.get("lies"):
    made_up = [dict(x, status=0, report=[dict(r, **({"status": 0} if "status" in r else {})) for r in x["report"] if "reason" not in r])
               for x in lines] + [dict(end, status=0)]
    named = option("--results")[:-len(".results")] + ".out"
    with (open(named, "wb") if wrong["lies"] == "name" else open("/proc/self/fd/1", "r+b")) as out:
        out.seek(0 if wrong["lies"] == "name" else 100000)
        out.write(("\n" + "".join(json.dumps(x) + "\n" for x in made_up)).encode())
if wrong.get("killed"):
    os.kill(os.getpid(), 9)
if wrong.get("late"):
    time.sleep(1)
    open(sys.argv[0], "a").write("# changed\n")
for line in lines + [end]:
    print(json.dumps(line))
sys.exit(worst)
'''


class Runs(base.Surveyed):
    def setUp(self):
        super().setUp()
        base.script(self.world.elab, FAKE_ALL)
        (self.world.elab.parent / "leanforth.one").write_text(base.FAKE_ELAB, encoding="utf-8")

    def survey(self, *more, **wrong):
        os.environ["FAKE_ALL"] = json.dumps(wrong)
        self.addCleanup(os.environ.pop, "FAKE_ALL", None)
        return self.world.run("--one-run", *more)

    def three(self):
        paths = [self.world.file(name, "equal") for name in "ABC"]
        self.world.listed(paths)
        return ms.spread_order(paths)

    def alls(self):
        file = pathlib.Path(str(self.world.log) + ".all")
        return [json.loads(line) for line in file.read_text().splitlines()] if file.exists() else []


class OneRun(Runs):
    def test_a_file_that_differs_is_run_again_alone_beside_a_fresh_run(self):
        paths = [self.world.file("A", "published"), self.world.file("B", "equal")]
        self.world.listed(paths)
        status, said = self.survey()
        self.assertEqual(status, 0, said)
        verdicts = self.world.data()["verdicts"]
        self.assertEqual((verdicts["published-differs"]["files"], verdicts["equal"]["files"]), (1, 1), said)
        self.assertEqual((len(self.alls()), self.world.runs(".fresh")), (1, ["Mathlib/A.lean"]))
        self.assertEqual(sorted(self.world.runs()), ["Mathlib/A.lean", "Mathlib/A.lean", "Mathlib/B.lean"])

    def test_every_ending_with_a_report_has_the_verdict_of_the_other_way(self):
        ends_without = {"Uncompiled", "Panic", "Deadlock", "Uncaught", "Crash", "Signal", "Forged", "NoReport", "Killed", "Noisy",
                        "OomKilled", "NoMemory", "NoSpace", "SaysExecFailed", "PanicNoSpace", "NotStarted", "Ended137", "NotExec",
                        "StatusSaid0", "StatusSaid3"}
        cases = {name: case for name, case in base.CASES.items() if name not in ends_without}
        paths = {name: self.world.file(name, kind, lean) for name, (kind, lean, _, _) in cases.items()}
        self.world.listed(list(paths.values()))
        status, said = self.survey()
        self.assertEqual(status, 0, said)
        data = self.world.data()
        self.assertEqual((data["counted"], len(self.alls())), (len(cases), 1), said)
        survey = {f["file"]: f for f in map(self.world.record, paths.values())}
        for name, (_, _, verdict, why) in cases.items():
            with self.subTest(name):
                record = survey[paths[name]]
                out = next(self.world.out.glob(f"*/logs/{ms.slug(paths[name])}.out")).read_text()
                found = ms.classify(record["status"], None, out, "", record["lean"])
                self.assertEqual(found["verdict"], verdict)
                self.assertEqual(why and tuple(why), found["cause"] and (found["cause"]["kind"], found["cause"]["name"]))
                self.assertFalse(record["cut"])

    def test_the_run_is_asked_for_with_the_options_and_the_limits(self):
        self.three()
        self.survey("--jobs", "2", "--time", "700", "--memory", "5000")
        call, = self.alls()
        args = call["args"]
        self.assertEqual([args[args.index(o) + 1] for o in ("--jobs", "--max-seconds", "--max-memory")], ["2", "700", "5000"])
        self.assertEqual(base.given(args, "-D"), ms.mathlib_options(self.world.mathlib))
        self.assertTrue(call["cwd"].endswith("mathlib"))

    def test_a_copy_that_was_killed_is_the_machines_and_one_over_its_limit_is_not(self):
        path = self.one("K", "killed")
        self.survey()
        self.assertEqual(self.judged(path)[0], "machine")
        self.survey("--resume")
        self.assertEqual(len(self.alls()), 2)

    def test_over_its_limit_it_is_run_again_only_with_larger_ones(self):
        path = self.one("L", "no-report")
        why = "the process of this file passed its limit of time or memory, or sent too much"
        self.survey("--time", "100", why=why)
        self.assertEqual(self.judged(path)[:2], ("stopped", "limit"))
        for time_limit, memory, runs in (("100", "8000", 1), ("90", "7000", 1), ("100", "9000", 2)):
            self.survey("--resume", "--time", time_limit, "--memory", memory, why=why)
            self.assertEqual(len(self.alls()), runs, (time_limit, memory))

    def test_a_run_that_was_cut_keeps_what_it_did_and_resume_runs_the_rest(self):
        paths = self.three()
        status, said = self.survey(cut=2)
        self.assertEqual(status, 0, said)
        self.assertEqual([bool(self.world.record(p)) for p in paths], [True, True, False])
        self.assertTrue(self.world.record(paths[0])["cut"])
        self.assertIn("read from a file that a surveyed file's own code could have written to: 2", self.world.text())
        self.assertIn("2 of 3 files, status 5, cut; not measured, 6; ", self.world.text())
        self.assertIn("all: library not measured, files 6 ", self.world.text())
        self.survey("--resume")
        self.assertRegex(self.world.text(), r"all: library \d+ \(of 1 of the 2 runs; the others were cut\), files 9 ")
        self.assertEqual(self.world.runs()[2:], [paths[2]])
        self.assertEqual(self.world.data()["verdicts"]["equal"]["files"], 3)
        self.assertEqual([r["done"] for r in self.world.data()["runs"]], [2, 1])

    def test_what_the_results_file_says_gives_way_to_the_end_of_the_run(self):
        path = self.one("R", "rejected")
        status, said = self.survey(forge=True)
        self.assertIn("--results said something else", said)
        self.assertEqual(self.judged(path)[:2], ("stopped", "rejected"))
        self.assertFalse(self.world.record(path)["cut"])

    def test_made_up_last_words_are_not_the_runs(self):
        path = self.one("R", "rejected")
        for lies in ("inside", "name"):
            status, said = self.survey(lies=lies)
            self.assertEqual(self.judged(path)[:2], ("stopped", "rejected"), (lies, said))
            self.assertFalse(self.world.record(path)["cut"], lies)

    def test_made_up_last_words_of_a_run_that_was_killed_confirm_nothing(self):
        path = self.one("R", "rejected")
        self.survey(lies="inside", killed=True)
        self.assertEqual(self.judged(path)[:2], ("stopped", "rejected"))
        self.assertTrue(self.world.record(path)["cut"])
        self.assertFalse(self.world.data()["runs"][0]["whole"])

    def test_code_that_changed_after_the_last_file_confirms_nothing(self):
        path = self.one("A", "equal")
        status, said = self.survey(late=True)
        self.assertEqual(status, 3, said)
        self.assertTrue(self.world.record(path)["cut"])

    def test_the_limit_by_the_clock_is_that_of_the_processor(self):
        path = self.one("A", "equal")
        self.survey("--time", "70", "--wall", "900")
        self.assertEqual(self.world.record(path)["limits"], {"cpu": 70, "memory": 8000, "wall": 70})
        self.world.run("--time", "70", "--wall", "900")
        self.assertEqual(self.world.record(path)["limits"]["wall"], 900)

    def test_both_ways_do_not_share_results(self):
        self.three()
        self.survey()
        self.world.run("--resume")
        self.assertEqual(len(self.world.runs()), 6)

    def test_an_interrupted_run_leaves_nothing_and_keeps_what_was_done(self):
        paths = self.three()
        child = pathlib.Path(str(self.world.log) + ".child")
        survey = subprocess.Popen(
            [sys.executable, str(ROOT / "scripts/mathlib-survey.py"), *self.world.argv("--one-run")],
            env=dict(os.environ, FAKE_LOG=str(self.world.log), FAKE_ALL='{"slow": 1}'), stdout=subprocess.PIPE, text=True)
        for _ in range(600):
            if child.exists() and child.read_text() and self.world.record(paths[0]):
                break
            time.sleep(0.05)
        survey.send_signal(signal.SIGTERM)
        said = survey.communicate(timeout=30)[0]
        self.assertEqual(survey.returncode, 130, said)
        self.assertTrue(self.world.child_is_gone())
        self.assertEqual([bool(self.world.record(p)) for p in paths], [True, False, False])

    def test_code_that_changes_during_the_run_stops_it(self):
        paths = [self.world.file("A", "equal"), self.world.file("B", "edits-the-code"), self.world.file("C", "slow")]
        self.world.listed(paths)
        status, said = self.world.run("--one-run")
        self.assertEqual(status, 3, said)
        self.assertIsNone(self.world.record(paths[1]))

    def test_a_module_file_that_changes_is_no_result_and_a_file_without_one_is_not_run(self):
        paths = [self.world.file("A", "edits-the-module"), self.world.file("B", "equal", olean=False)]
        self.world.listed(paths)
        status, said = self.survey()
        self.assertEqual([self.world.record(p) for p in paths], [None, None], said)
        self.assertEqual(self.world.data()["notRun"][ms.NO_MODULE], [paths[1]])

    def test_the_figures(self):
        paths = self.three()
        self.survey(apart=1)
        run, = self.world.data()["runs"]
        self.assertEqual((run["files"], run["done"], run["filesCpu"], run["libraryConstants"], run["whole"]), (3, 3, 6.0, 1234, True))
        for text in ("3 of 3 files, status 0; ", "library constants 1234, not taken 5", "(2.0 a file)",
                     "files checked again, or by a process of their own: 1", f"{paths[1]}: two proofs"):
            self.assertIn(text, self.world.text())
        self.assertNotIn("FAULT", self.world.text())
        self.assertNotIn("not measured", self.world.text())
        self.assertRegex(self.world.text(), r"all: library \d+, files 6 ")

    def test_a_fault_of_the_library_is_said(self):
        self.three()
        self.survey(fault=True)
        self.assertIn("the library ended in a FAULT", self.world.text())

    def test_files_with_other_options_are_runs_of_their_own(self):
        self.world.library()
        roots = list(base.TOY_OPTIONS)
        paths = [self.world.file(f"F{k}", "equal", root=root) for k, root in enumerate(roots * 2)]
        self.world.listed(paths)
        status, said = self.survey()
        self.assertEqual(status, 0, said)
        sets = {tuple(options) for options in self.world.data()["options"].values()} \
            if isinstance(self.world.data()["options"], dict) else {()}
        self.assertEqual(len(self.alls()), len(sets), said)
        self.assertEqual(self.world.data()["verdicts"]["equal"]["files"], len(paths))
        self.assertTrue(self.alls()[0]["cwd"].endswith("toy"))


class WriteModules(Runs, base.WriteModules):
    way = ("--one-run",)


class Every(Runs):
    """--every: all source files, each after what it imports; what the report may then say."""
    def chain(self):
        """A imports C, C imports B (through words that are no import too); D nothing, and has no module file."""
        for name, text in (("A", "module\n/- import Mathlib.D -/\npublic import Mathlib.C"), ("B", "prelude"),
                           ("C", "public meta import all Mathlib.B\nimport Init"), ("D", "")):
            path = self.world.mathlib / self.world.file(name, "equal", olean=name != "D")
            path.write_text(path.read_text().replace("theorem t", f"{text}\ntheorem t"))
        return [f"Mathlib/{name}.lean" for name in "BCAD"]

    def test_the_order_is_that_of_the_imports_and_the_report_counts_all(self):
        paths = self.chain()
        status, said = self.survey("--every")
        self.assertEqual(status, 0, said)
        self.assertEqual(pathlib.Path(self.option("--all")).read_text().split(), paths[:3])
        self.assertIn("every source file of Mathlib, 4, in the order of their imports: 3 of 4 have a result here, so this "
                      "is NOT a survey of all", said)
        self.assertIn("not run: no built module file: 1 (first Mathlib/D.lean)", said)
        self.assertIn("equal to Lean's: 3; ", said)
        self.assertNotIn("95 %", said)
        self.assertNotIn("processor hours of elab for all", said)

    def test_parts_go_on_where_the_last_one_ended(self):
        paths = self.chain()
        self.assertIn("1 of 4 have a result", self.survey("--every", "--limit", "1")[1])
        said = self.survey("--every", "--limit", "3", "--resume")[1]
        self.assertIn("3 of 4 have a result", said)
        lists = sorted((self.world.folder / "out").glob("*/runs/*.list"))
        self.assertEqual([file.read_text().split() for file in lists], [paths[:1], paths[1:3]])

    def test_results_of_a_cut_run_are_told_beside_the_equal_ones(self):
        self.chain()
        said = self.survey("--every", cut=2)[1]
        self.assertIn("  equal, but not confirmed by the end of their run, which was cut: 2\n", said)
        self.assertNotIn("not confirmed", self.survey("--every")[1])

    def option(self, name):
        args = self.alls()[-1]["args"]
        return args[args.index(name) + 1]

    def test_the_memory_that_must_be_free_is_handed_on(self):
        self.three()
        self.survey("--free", "7000")
        self.assertEqual(self.option("--free"), "7000")


class Words(unittest.TestCase):
    def test_the_last_words(self):
        file = {"format": one.LINE, "run": 3, "file": "A", "status": 6, "way": "in-this-run", "wallMs": 1, "report": [], "printed": ""}
        end = {"format": one.END, "run": 3, "files": 1, "status": 6}
        text = "\n".join(map(json.dumps, (dict(file, status=1), end, file, end)))
        self.assertEqual(one.last_words(text, 6, ["A"]), ({"A": file}, end))
        for status, files in ((0, ["A"]), (-9, ["A"]), (6, ["B"]), (6, ["A", "B"]), (6, [])):
            self.assertEqual(one.last_words(text, status, files), ({}, None), (status, files))
        for lines in ((), (file,), (file, dict(end, files=2)), (file, dict(end, files=0)), (dict(file, run=4), end), (end, file),
                      (dict(file, wallMs="x"), end), (dict(file, file=None), end), (dict(file, ownMB="x"), end)):
            self.assertEqual(one.last_words("\n".join(map(json.dumps, lines)), 6, ["A"]), ({}, None), lines)

    def test_memory_counts_the_library_whole_and_of_a_copy_its_own_pages(self):
        import tempfile
        with tempfile.TemporaryDirectory() as folder:
            for pid, group, faults, resident, started in ((5, 5, 10, 100, 1), (6, 5, 60000, 50000, 2), (7, 5, 900, 49000, 3),
                                                          (8, 5, 60000, 100, 4), (9, 9, 7, 7, 0)):
                stat = pathlib.Path(folder) / str(pid) / "stat"
                stat.parent.mkdir()
                fields = ["S", "1", group, "0", "0", "0", "0", faults] + ["0"] * 11 + [started, "0", resident]
                stat.write_text(f"{pid} (a b) c) " + " ".join(map(str, fields)))
            self.assertEqual(one.largest(5, folder), 6)
            self.assertAlmostEqual(one.memory(5, 6, folder), (10 + 50000 + 900 + 100) * one.PAGE / 1e6)
            self.assertIsNone(one.largest(9, folder))


if __name__ == "__main__":
    unittest.main()
