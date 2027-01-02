#!/usr/bin/env python3
"""Unit tests of scripts/mathlib-sections.py over a fake `elab --all` and a made-up Mathlib of three files (no Lean, no
seeds, no Gforth): the three ways of a file, what is kept and deleted, going on after a stop, what is run again, waiting
for others, and the summary.

Usage (from the repository root): python3 tests/scripts/test_mathlib_sections.py
"""
import contextlib
import importlib.util
import io
import json
import os
import pathlib
import tempfile
import threading
import time
import unittest
import unittest.mock

ROOT = pathlib.Path(__file__).resolve().parents[2]
SPEC = importlib.util.spec_from_file_location("mathlib_sections", ROOT / "scripts/mathlib-sections.py")
ms = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(ms)

# `elab --all`: $FAKE (JSON) has for a path what goes wrong with it: "status", the constants of --compare's "groups",
# an "error" of Lean's, a "refused" reason, "bytes" of its module file, "noText" (why), "lost" (why its process gave no
# report; "lostOnce" the first time), as elab-all.fs says it; "cut" (a number) ends the run
# with status 5 before the file of that number, "none" at once, "dies" (a path) before that file, "diesOnce" the first time; "quiet" is a
# file that the first run makes at its end.
FAKE = r'''#!/usr/bin/env python3
import json, os, pathlib, sys
args = sys.argv[1:]
def options(name):
    return [args[i + 1] for i, a in enumerate(args) if a == name]
wrong = json.loads(os.environ.get("FAKE") or "{}")
with open(os.environ["FAKE_LOG"], "a") as log:
    log.write(json.dumps({"cwd": os.getcwd(), "args": args, "kept": os.environ["LEANFORTH_KEPT"]}) + "\n")
if wrong.get("none"):
    sys.exit(5)
files = open(options("--all")[0]).read().split()
texts, modules = (options("-o") + [None, None])[:2]
none = {"constants": 0, "first": []}
def counted(names):
    return {"constants": len(names), "first": names[:5]}
lines, worst = [], 0
for number, path in enumerate(files):
    if wrong.get("cut") == number:
        sys.exit(5)
    once = pathlib.Path(os.environ["FAKE_LOG"] + ".died")
    if wrong.get("dies") == path or wrong.get("diesOnce") == path and not once.exists():
        once.touch()
        sys.exit(5)
    how = wrong.get(path, {})
    lost = how.get("lost") or not once.exists() and how.get("lostOnce")
    if lost:
        once.touch()
        report = [{"format": "leanforth-elab-report", "version": "0.1", "stopped": lost, "leanErrorsShown": False, "status": 3}]
        lines.append({"format": "leanforth-elab-file", "version": "0.1", "run": 7, "way": "in-this-run", "file": path, "status": 3,
                      "wallMs": 4000, "cpuMs": 3000, "ownMB": 100, "report": report, "printed": "",
                      **({"text": None} if texts else {})})
        worst = max(worst, 3)
        continue
    status, stem, report, printed = how.get("status", 0), path.rsplit(".", 1)[0], [], ""
    if "error" in how:
        printed = json.dumps({"severity": "error", "pos": {"line": 3, "column": 1}, "data": how["error"]}) + "\n"
    if "refused" in how:
        report.append({"declaration": "t", "verdict": "rejected", "reason": how["refused"]})
    if status in (0, 7) and not how.get("uncompared"):
        groups = {g: counted(how.get("groups", {}).get(g, [])) for g in ("different", "renumbered", "noted", "quoted", "placed")}
        report.append({"comparedWith": "x", "same": status == 0, "checked": {"equal": counted(["a", "b"]), **groups},
                       "unsafeOrPartial": {"equal": none, "different": none}})
    report.append({"format": "leanforth-elab-report", "version": "0.1", "accepted": 2, "refused": 0, "status": status})
    line = {"format": "leanforth-elab-file", "version": "0.1", "run": 7, "way": "in-this-run", "file": path, "status": status,
            "wallMs": 4000, "cpuMs": 3000, "ownMB": 100, "report": report, "printed": printed}
    if texts:
        text = pathlib.Path(texts, stem + ".lf")
        if "noText" in how:
            line["text"] = {"file": str(text), "written": False, "reason": how["noText"]}
        else:
            text.parent.mkdir(parents=True, exist_ok=True)
            text.write_text("text")
            line["text"] = {"file": str(text), "written": True, "translatedInFull": how.get("full", True), "commands": 10,
                            "translated": 10 if how.get("full", True) else 8, "withPicture": 0, "mixed": 0 if how.get("full", True) else 2,
                            "stillLean": 0, "comments": 1, "otherSigns": 3}
    if modules:
        file = pathlib.Path(modules, stem + ".olean")
        if status in (0, 7):
            file.parent.mkdir(parents=True, exist_ok=True)
            file.write_bytes(how.get("bytes", "olean").encode())
            report.append({"moduleFile": str(file), "written": True, "parts": []})
        else:
            report.append({"moduleFile": str(file), "written": False, "reason": "not everything was accepted"})
    lines.append(line)
    worst = max(worst, status)
    with open(options("--results")[0], "a") as results:
        results.write(json.dumps(line) + "\n")
end = {"format": "leanforth-elab-all", "version": "0.1", "run": 7, "files": len(files), "libraryConstants": 9, "libraryKept": 4,
       "libraryFault": False, "status": worst}
if "quiet" in wrong and len(open(os.environ["FAKE_LOG"]).readlines()) == 1:
    pathlib.Path(wrong["quiet"]).touch()
for line in [*lines, end, {"format": "leanforth-elab-kept", "version": "0.1", "file": "x"}]:
    print(json.dumps(line))
sys.exit(worst)
'''
A, B, C = ("Mathlib/Order/A.lean", "Mathlib/Order/B.lean", "Mathlib/Order/C.lean")


class Sections(unittest.TestCase):
    def setUp(self):
        held = tempfile.TemporaryDirectory()
        self.addCleanup(held.cleanup)
        self.top = pathlib.Path(held.name)
        self.mathlib, self.out, self.log = self.top / "mathlib", self.top / "out", self.top / "log"
        (self.top / "seeds").mkdir()
        # (A needs C, so the order is C, A, B.)
        for path, text in ((A, "import Mathlib.Order.C\n"), (B, "theorem b : True := trivial\n"), (C, "")):
            source, built = self.mathlib / path, self.mathlib / ".lake/build/lib/lean" / (path[:-5] + ".olean")
            for file, data in ((source, text), (built, "olean")):
                file.parent.mkdir(parents=True, exist_ok=True)
                file.write_text(data)
        self.elab = self.top / "leanforth/bin/leanforth"
        self.elab.parent.mkdir(parents=True)
        self.elab.write_text(FAKE)
        self.elab.chmod(0o755)
        ms.bounded_run.STOP.clear()
        self.said = None       # the text to which run_it writes, when a test reads it meanwhile

    def run_it(self, *more, folder="Mathlib/Order", **wrong):
        with unittest.mock.patch.dict(os.environ, FAKE=json.dumps(wrong), FAKE_LOG=str(self.log)), \
                contextlib.redirect_stdout(self.said or io.StringIO()) as said:
            status = ms.main(["--mathlib", str(self.mathlib), "--out", str(self.out), "--seeds", str(self.top / "seeds"),
                              "--gforth", "/bin/true", "--lean", "/bin/true", "--leanforth", str(self.elab), "--free", "0",
                              "--nice", "0", "--poll", "0.05", *more, folder])
        return status, said.getvalue()

    def lines(self):
        return ms.stored(self.out / "lines.ndjson")

    def calls(self):
        return [json.loads(line) for line in self.log.read_text().splitlines()] if self.log.exists() else []

    def listed(self):
        """The files of each run, by the order of the lines."""
        return [json.loads(line)["file"] for line in (self.out / "lines.ndjson").read_text().splitlines()]

    def test_each_file_goes_three_ways_and_only_the_text_stays(self):
        status, said = self.run_it()
        self.assertEqual(status, 0, said)
        self.assertEqual(self.listed(), [C, A, B])
        line = self.lines()[A]
        self.assertEqual((line["lean"]["status"], line["text"]["status"], line["module"]["written"], line["module"]["other"]),
                         (0, 0, True, []))
        self.assertEqual((line["commands"], line["translated"], line["translatedInFull"]), (10, 10, True))
        self.assertTrue((self.out / "texts.lf/Mathlib/Order/A.lf").is_file())
        self.assertEqual([f for f in (self.out / "modules").rglob("*") if f.is_file()], [])
        self.assertIn("files done: 3 of 3; all three ways as Lean's: 3", said + (self.out / "summary.txt").read_text())
        first, second = self.calls()
        self.assertEqual((first["cwd"], second["cwd"]), (str(self.mathlib), str(self.out / "texts.lf")))
        self.assertEqual((first["args"].count("-o"), second["args"].count("-o")), (2, 0))
        for call in (first, second):
            self.assertEqual((call["args"][:2], call["kept"]), (["elab", "--kept"], str(self.out / "kept.bin")))
            self.assertIn("--compare-all", call["args"])

    def test_a_module_file_that_is_not_mathlibs_stays_and_is_told(self):
        status, _ = self.run_it(**{B: {"bytes": "other"}})
        self.assertEqual(status, 0)
        self.assertEqual(self.lines()[B]["module"]["other"], [".olean"])
        self.assertEqual([f.name for f in (self.out / "modules").rglob("*") if f.is_file()], ["B.olean"])
        self.assertIn("other bytes: Mathlib/Order/B.lean (.olean)", (self.out / "summary.txt").read_text())

    def test_each_kind_of_failure_has_its_cause(self):
        sign = "_private.Mathlib.Order.B.0._aux_Mathlib_Order_B___macroRules__private_Mathlib_Order_B_0_term_x__1"
        text_b = B[:-5] + ".lf"
        self.run_it(**{A: {"status": 1, "error": "unknown identifier 'x'", "noText": "Lean reported an error"},
                       text_b: {"status": 7, "groups": {"different": [sign], "renumbered": ["y"]}},
                       C[:-5] + ".lf": {"status": 1, "refused": "a type differs"}})
        a, b, c = (self.lines()[f] for f in (A, B, C))
        self.assertEqual(a["lean"]["cause"], "error of Lean's: unknown identifier _")
        self.assertEqual((a["text"]["status"], a["text"]["cause"]), (None, "no text: Lean reported an error"))
        self.assertEqual(a["module"], {"written": False, "reason": "not everything was accepted"})
        self.assertEqual(b["text"]["cause"], "different: Lean's helper macroRules of a sign of this file only")
        self.assertEqual(b["text"]["others"]["renumbered"], [1, ["y"]])
        self.assertEqual(c["text"]["cause"], "rejected: a type differs")
        self.assertIn("a type differs", c["text"]["detail"][0])
        said = (self.out / "summary.txt").read_text()
        self.assertIn("text: status 1: 1, 7: 1, none: 1", said)
        self.assertIn("1 x different: Lean's helper", said)

    def test_a_made_up_number_in_a_quoted_name_is_a_cause_of_its_own(self):
        sign = "_private.M.0._aux_M___macroRules__private_M_0_term_x__1"
        self.run_it(**{A[:-5] + ".lf": {"status": 7, "groups": {"quoted": [sign]}},
                       B[:-5] + ".lf": {"status": 7, "groups": {"different": [sign]}}})
        self.assertEqual(self.lines()[A]["text"]["cause"], "quoted: Lean's helper macroRules of a sign of this file only")
        said = (self.out / "summary.txt").read_text()
        self.assertIn("1 x quoted: Lean's helper", said)
        self.assertIn("1 x different: Lean's helper", said)

    def test_classes_that_count_for_a_text_are_a_cause_only_when_nothing_else_is(self):
        place = {"placed": [1, ["f"]]}
        self.assertEqual(ms.cause_of(7, {}, place, ""), "placed: a constant of the file")
        self.assertEqual(ms.cause_of(7, {}, {**place, "different": [1, ["g"]]}, ""), "different: a constant of the file")
        self.assertIsNone(ms.cause_of(0, {"comparison": {"same": True}}, place, ""))

    def test_a_text_that_was_not_compared_is_not_as_leans(self):
        self.run_it(**{A[:-5] + ".lf": {"uncompared": True}})
        self.assertEqual(self.lines()[A]["text"]["cause"], "not compared")
        self.assertIn("all three ways as Lean's: 2", (self.out / "summary.txt").read_text())

    def test_names_of_one_sort_have_one_cause(self):
        for name, kind in (("A._aux_A___unexpand_f_1", "Lean's helper unexpand of a sign"), ("f.match_1", "a made-up constant match"),
                           ("f._proof_1_2", "a made-up constant _proof"), ("f.left", "a constant of the file"), ("public meta import all X.Y", "not those of Lean's file"),
                           ("import X", "not those of Lean's file")):
            self.assertEqual(ms.kind_of(name), kind)

    def test_other_imports_are_a_cause(self):
        said = {"checked": {"equal": {"constants": 2, "first": ["a", "b"]}},
                "imports": {"onlyHere": ["import X"], "onlyInLean": ["public import X"]}}
        equal, others = ms.comparison({"comparison": said})
        self.assertEqual((equal, others), (2, {"imports": [2, ["import X", "public import X"]]}))
        self.assertEqual(ms.cause_of(7, {}, others, ""), "imports: not those of Lean's file")

    def test_it_goes_on_with_the_files_that_have_no_line(self):
        self.assertEqual(self.run_it("--blocks", "1", "--first", "1")[0], 0)
        self.assertEqual(self.listed(), [C])
        self.assertEqual(self.run_it()[0], 0)
        self.assertEqual(self.listed(), [C, A, B])
        self.assertEqual(self.run_it()[0], 0)
        self.assertEqual(len(self.calls()), 4)

    def test_again_runs_the_files_whose_line_holds_the_text_once(self):
        self.run_it(**{B: {"bytes": "other"}})
        self.assertEqual(self.run_it("--blocks", "5", "--again", "Order/A.lean", "--again", '"other": [".olean"]')[0], 0)
        self.assertEqual(self.listed(), [C, A, B, A, B])
        self.assertEqual(self.lines()[B]["module"]["other"], [])

    def test_the_files_for_later_are_left_out_and_counted(self):
        later = self.top / "later"
        later.write_text(f"{B} 2792\n\nMathlib/Other.lean 3\n")
        self.assertEqual(self.run_it("--later", str(later))[0], 0)
        self.assertEqual(self.listed(), [C, A])
        said = (self.out / "summary.txt").read_text()
        self.assertIn("Mathlib/Order: 3 files, 1 left for later\nfiles done: 2 of 2;", said)
        with contextlib.redirect_stderr(io.StringIO()), self.assertRaises(SystemExit) as refused:
            self.run_it("--later", str(self.top / "none"))
        self.assertEqual(refused.exception.code, 2)

    def test_two_sections_share_a_store_and_each_has_its_summary(self):
        other = self.mathlib / "Mathlib/Data/D.lean"
        other.parent.mkdir(parents=True)
        other.write_text("")
        self.run_it()
        self.run_it(folder="Mathlib/Data")
        said = (self.out / "summary.txt").read_text()
        self.assertIn("Mathlib/Data: 1 files, 0 left for later\nfiles done: 1 of 1;", said)
        self.assertIn("time: 1 blocks", said)
        self.assertEqual(len({c["kept"] for c in self.calls()}), 1)

    def test_a_run_that_is_cut_keeps_what_was_done(self):
        status, _ = self.run_it("--blocks", "1", cut=1)
        self.assertEqual(status, 1)
        self.assertEqual((self.lines()[C]["lean"]["status"], self.lines()[A]["lean"]["status"]), (0, None))
        self.assertIn("no result", self.lines()[A]["lean"]["cause"])
        self.assertEqual(self.lines()[A]["module"]["written"], False)

    def test_the_files_of_a_run_that_died_run_again_one_by_one(self):
        status, _ = self.run_it(diesOnce=A)
        self.assertEqual((status, self.listed()), (0, [C, A, B, A, B]))
        self.assertIn("all three ways as Lean's: 3", (self.out / "summary.txt").read_text())

    def test_a_file_that_ends_its_run_twice_is_named_and_the_status_says_so(self):
        self.assertEqual((self.run_it(dies=A)[0], self.listed()), (1, [C, A, B, A, B]))
        self.assertIn(f"1 x no result: the run ended before this file: {A}", (self.out / "summary.txt").read_text())
        self.assertEqual((self.run_it(dies=A)[0], len(self.listed())), (1, 5))
        self.assertEqual((self.run_it("--again", "no result")[0], self.lines()[A]["lean"]["status"]), (0, 0))

    def test_a_text_whose_run_died_counts_as_without_a_result(self):
        self.assertEqual(self.run_it("--blocks", "1", dies=A[:-5] + ".lf")[0], 1)
        self.assertEqual((self.lines()[A]["lean"]["status"], self.lines()[A]["text"]["status"]), (0, None))

    def test_a_file_whose_process_was_lost_has_no_result_and_is_named_with_the_reason(self):
        why = "the process of this file passed its limit of time or memory"
        self.assertEqual((self.run_it(**{A: {"lost": why}})[0], self.listed()), (1, [C, A, B, A]))
        line = self.lines()[A]
        self.assertEqual((line["lean"]["status"], line["lean"]["cause"], line["tries"]), (3, f"no result: {why}", 2))
        self.assertEqual((line["text"]["status"], line["text"]["cause"]), (None, "no text: the Lean file gave none"))
        self.assertFalse(line["module"]["written"])
        said = (self.out / "summary.txt").read_text()
        self.assertIn("files done: 2 of 3, 1 without a result; all three ways as Lean's: 2\n", said)
        self.assertIn(f"without a result: {A}: lean: {why}\n", said)

    def test_a_lost_file_or_text_that_has_a_result_the_second_time_counts_as_any_other(self):
        for file in (A, A[:-5] + ".lf"):
            with self.subTest(file):
                for old in (self.out / "lines.ndjson", pathlib.Path(f"{self.log}.died")):
                    old.unlink(missing_ok=True)
                self.assertEqual((self.run_it(**{file: {"lostOnce": "x"}})[0], self.listed()), (0, [C, A, B, A]))
                self.assertIn("files done: 3 of 3; all three ways as Lean's: 3", (self.out / "summary.txt").read_text())

    def test_a_file_that_changed_runs_again(self):
        self.run_it()
        (self.mathlib / B).write_text("theorem b : True := by trivial\n")
        self.run_it()
        self.assertEqual(self.listed(), [C, A, B, B])

    def test_a_run_without_any_result_ends_the_script(self):
        status, _ = self.run_it("--first", "1", none=True)
        self.assertEqual((status, self.listed()), (1, [C, C, A]))

    def run_and_wait(self, seconds=0, **wrong):
        """(status, what was said, the calls made before the wait) of a run whose QUIET goes SECONDS after it has said that it
        waits: no clock decides whether it does."""
        quiet, ended, before = self.top / "QUIET", threading.Event(), []
        def end():
            while "waiting: " not in self.said.getvalue():
                if ended.wait(0.01):
                    return
            before.extend(self.calls())
            ended.wait(seconds)
            quiet.unlink()
        self.said = io.StringIO()
        waiter = threading.Thread(target=end)
        waiter.start()
        try:
            status, said = self.run_it("--quiet", str(quiet), **wrong)
        finally:
            ended.set()
            waiter.join()
        self.assertIn("waiting: ", said)
        return status, said, before

    def test_it_waits_while_another_measures(self):
        (self.top / "QUIET").touch()
        status, _, before = self.run_and_wait()
        self.assertEqual((status, before, len(self.calls())), (0, [], 2))

    def test_a_wait_between_the_two_runs_of_a_block_is_not_its_time(self):
        status, said, before = self.run_and_wait(1.6, quiet=str(self.top / "QUIET"))   # made at the end of the first run
        self.assertEqual((status, len(before), len(self.calls())), (0, 1, 2))
        block = json.loads((self.out / "blocks.ndjson").read_text())
        self.assertIn(f"block of 3: {block['lean']['wall'] + block['text']['wall']:.0f} s;", said)

    def test_the_file_of_the_day_says_how_many_at_once(self):
        day = self.top / "mode"
        def jobs(text):
            day.write_text(text)
            self.log.unlink(missing_ok=True)
            self.run_it("--day", str(day), "--jobs", "3", "--day-jobs", "1", "--again", "Order/B")
            args = self.calls()[0]["args"]
            return args[args.index("--jobs") + 1]
        self.assertEqual((jobs("full\n"), jobs("day\n")), ("3", "1"))

    def test_a_stop_writes_no_line(self):
        def stopped(*_, **__):
            ms.bounded_run.STOP.set()
            return ms.bounded_run.Run([], -2, "", "", "stopped", 0.0, 0.0, 0.0)
        bounded, calls = ms.bounded_run.bounded, []
        def stopped_at_the_text(command, **more):
            calls.append(command)
            return (bounded if len(calls) == 1 else stopped)(command, **more)
        for run in (stopped, stopped_at_the_text):
            ms.bounded_run.STOP.clear()
            with self.subTest(run.__name__), unittest.mock.patch.object(ms.bounded_run, "bounded", run):
                self.assertEqual(self.run_it()[0], 130)
                self.assertEqual(self.lines(), {})

    def test_a_line_that_was_cut_does_not_spoil_the_next(self):
        file = self.top / "lines"
        file.write_text('{"file": "x", "n": 1}\n{"file": "y", "n"')
        ms.add(file, {"file": "z", "n": 2})
        self.assertEqual(ms.stored(file), {"x": {"file": "x", "n": 1}, "z": {"file": "z", "n": 2}})

    def test_the_size_of_a_block_follows_the_time(self):
        self.assertEqual([ms.next_size(8, 100, 600), ms.next_size(8, 600, 600), ms.next_size(8, 1200, 600), ms.next_size(1, 9000, 600),
                          ms.next_size(80, 10, 600)], [16, 8, 4, 1, ms.MOST])

    def test_the_summary_alone_runs_nothing_and_a_wrong_folder_is_refused(self):
        status, said = self.run_it("--summary")
        self.assertEqual((status, self.calls()), (0, []))
        self.assertIn("files done: 0 of 3", said)
        with contextlib.redirect_stderr(io.StringIO()), self.assertRaises(SystemExit) as refused:
            self.run_it(folder="Mathlib/None")
        self.assertEqual(refused.exception.code, 2)


if __name__ == "__main__":
    unittest.main()
