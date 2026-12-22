#!/usr/bin/env python3
"""Unit tests of scripts/mathlib-survey.py (no Lean, no seeds, no Gforth, no Mathlib): the sample;
the options; the verdict of every way a run can end, over a fake elab, a fake pinned Lean and a
made-up Mathlib folder, through the script's own command line; the limits; resuming; the report.

Usage (from the repository root): python3 tests/scripts/test_mathlib_survey.py
"""
import contextlib
import importlib.util
import io
import json
import os
import pathlib
import signal
import subprocess
import sys
import tempfile
import time
import unittest
from unittest import mock

ROOT = pathlib.Path(__file__).resolve().parents[2]
SPEC = importlib.util.spec_from_file_location("mathlib_survey", ROOT / "scripts/mathlib-survey.py")
ms = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(ms)

# The fake elab: what it does is named by the first line of the file it is given (`-- fake: KIND`).
# It notes each run in $FAKE_LOG.
FAKE_ELAB = r'''
import json, os, signal, subprocess, sys, time
args, path = sys.argv[1:], sys.argv[-1]
assert args[0] == "elab" and "--times" in args and "--json" in args, args
assert os.getcwd().endswith("mathlib") and os.environ["GFORTH"], os.getcwd()
with open(os.environ["FAKE_LOG"], "a") as log:
    log.write(path + "\n")
kind = open(path).readline().split("fake:")[1].strip()
olean = args[args.index("--compare") + 1]

def out(value):
    print(json.dumps(value), flush=True)

def times():
    out({"times": [{"part": p, "cpuMs": 1000, "wallMs": 2000} for p in ("seeds", "imports", "leanCode")]})

def message(text, severity="warning"):
    out({"severity": severity, "data": text, "pos": {"line": 3, "column": 0}, "endPos": None})

def group(n=0, *names):
    return {"constants": n, "first": list(names)}

def hows(**given):
    return {k: given.get(k, group()) for k in
            ("equal", "otherBinders", "otherProof", "different", "onlyHere", "onlyInLean")}

def report(status, refused=(), same=True, lean_errors=False, checked=None, not_compared=None):
    for who, verdict, reason in refused:
        out({"declaration": who, "verdict": verdict, "reason": reason})
    out({"declaration": "a", "verdict": "accepted", "proved": True, "axioms": [], "importedConstants": 3})
    if not_compared:
        out({"comparedWith": olean, "notCompared": not_compared})
    else:
        out({"comparedWith": olean, "same": same, "checked": checked or hows(equal=group(1, "a")),
             "unsafeOrPartial": hows()})
    out({"format": "leanforth-elab-report", "version": "0.1", "leanErrors": lean_errors, "accepted": 1,
         "acceptedAuxiliary": 0, "notProved": 0, "relaxed": 0, "refused": len(refused), "wrongAttempts": 0,
         "status": status})
    times()
    sys.exit(status)

def stops(status, error=None, stderr=None):
    if stderr:
        print(stderr, file=sys.stderr, flush=True)
    if error:
        print("error: " + error)
    times()
    sys.exit(status)

if kind == "equal":
    report(0)
elif kind == "warning":                    # the same warning as Lean's
    message("unused variable 'x'")
    report(0)
elif kind == "equal-other-warning":
    message("only LeanForth warns")
    report(0)
elif kind == "differ":
    report(7, same=False, checked=hows(different=group(1, "Foo.bar"), onlyHere=group(2, "x", "y")))
elif kind == "binders":
    report(7, same=False, checked=hows(equal=group(1, "a"), otherBinders=group(1, "Foo.imp")))
elif kind == "message":
    message("unknown identifier 'foo12'", "error")
    report(1, lean_errors=True)
elif kind == "lean-too":
    message("boom", "error")
    report(1, lean_errors=True)
elif kind == "unsupported":
    report(2, refused=[("t", "not supported yet by LeanForth", "unsafe inductive types are not supported yet")])
elif kind == "rejected":
    report(1, refused=[("t", "rejected", "it uses 'u', which was refused"),
                       ("u", "rejected", "application type mismatch in declaration 'u'")])
elif kind == "import":
    report(1, refused=[("t", "rejected", "it uses the imported 'Nat.bad', which LeanForth's kernel rejected")])
elif kind == "fuel":
    report(3, refused=[("t", "not checked", "out of fuel")])
elif kind == "import-memory":
    report(3, refused=[("t", "not checked", "it uses the imported 'Big.one', whose check ran out of memory")])
elif kind == "parts-differ":
    report(4, refused=[("t", "not checked", "it uses the imported 'A.exists_mk'_eq': the exported and the "
                        "private part of 'A.mk'_surjective' (module M.Defs) differ; rebuild the module")])
elif kind == "import-reason":
    report(1, refused=[("t", "rejected", "it uses the imported 'A.mk'': application type mismatch in 'x'")])
elif kind == "uncompiled":
    stops(2, "not supported yet by LeanForth: the file runs Lean code that LeanForth cannot compile; "
             "nothing of it is reported",
          "leanforth: refused: the IR of Lean.Foo.bar\nleanforth: the reason: no such word")
elif kind == "panic":
    stops(5, "internal fault; nothing of the file is reported", "INTERNAL PANIC: unreachable code has been reached")
elif kind == "deadlock":
    stops(2, "not supported yet by LeanForth: a task waits for what only a task waiting below it can finish")
elif kind == "uncaught":
    stops(5, "uncaught exception: unknown constant 'x'; nothing of the file is reported")
elif kind == "crash":
    print("leanforth: internal fault: Gforth ended with status 139", file=sys.stderr)
    sys.exit(5)
elif kind == "oom-killed":
    print("leanforth: internal fault: Gforth ended with status 137", file=sys.stderr)
    sys.exit(5)
elif kind == "signal":
    os.kill(os.getpid(), signal.SIGSEGV)
elif kind == "slow":                       # with a child of its own, which must die too
    child = subprocess.Popen([sys.executable, "-c", "import time; time.sleep(60)"])
    open(os.environ["FAKE_LOG"] + ".child", "w").write(str(child.pid))
    time.sleep(60)
elif kind == "memory":
    hold = bytearray(400 * 10 ** 6)
    time.sleep(60)
elif kind == "refused-start":
    print("fork: Resource temporarily unavailable", file=sys.stderr)
    sys.exit(5)
elif kind == "forged":                     # the file prints a whole report of success, then dies
    try:
        report(0)
    except SystemExit:
        pass
    stops(5, "internal fault; nothing of the file is reported")
elif kind == "no-report":
    sys.exit(0)
sys.exit("unknown fake " + kind)
'''

# The fake pinned Lean: `-- lean: TEXT SEVERITY` lines of the file are its messages.
FAKE_LEAN = r'''
import json, os, sys
if "--version" in sys.argv:
    print("Lean (version 4.35.0, x86_64, commit 0, Release)")
    sys.exit(0)
assert "--json" in sys.argv and "-D" in sys.argv and os.environ["LEAN_PATH"], sys.argv
with open(os.environ["FAKE_LOG"] + ".lean", "a") as log:
    log.write(sys.argv[-1] + "\n")
status = 0
for line in open(sys.argv[-1]):
    if line.startswith("-- lean:"):
        severity, text = line[len("-- lean:"):].split(None, 1)
        status = 1 if severity == "error" else status
        print(json.dumps({"severity": severity, "data": text.strip(), "pos": {"line": 3, "column": 0},
                          "endPos": None, "fileName": sys.argv[-1]}))
sys.exit(status)
'''

# name: (fake's kind, Lean's messages, the verdict, the cause's kind and name)
CASES = {
    "Equal": ("equal", [], "equal", None),
    "Warning": ("warning", ["warning unused variable 'x'"], "equal", None),
    "OtherWarning": ("equal-other-warning", [], "equal", None),
    "Differ": ("differ", [], "differs", ("constants-differ", "different+onlyHere")),
    "Binders": ("binders", [], "differs", ("constants-differ", "otherBinders")),
    "Message": ("message", [], "stopped", ("message-differs", "ours only: error: unknown identifier _")),
    "LeanToo": ("lean-too", ["error boom"], "stopped", ("lean-refuses", "boom")),
    "Unsupported": ("unsupported", [], "stopped",
                    ("not-supported", "unsafe inductive types are not supported yet")),
    "Rejected": ("rejected", [], "stopped", ("rejected", "application type mismatch in declaration _")),
    "Import": ("import", [], "stopped", ("import-refused", "Nat.bad: which LeanForth's kernel rejected")),
    "Fuel": ("fuel", [], "stopped", ("limit", "kernel fuel")),
    "ImportMemory": ("import-memory", [], "stopped",
                     ("limit", "kernel memory, checking the imported Big.one")),
    "PartsDiffer": ("parts-differ", [], "stopped",
                    ("malformed", "the exported and private part of A.mk'_surjective (module M.Defs) differ")),
    "ImportReason": ("import-reason", [], "stopped", ("import-refused", "A.mk': application type mismatch in _")),
    "Uncompiled": ("uncompiled", [], "stopped", ("no-code", "Lean.Foo.bar")),
    "Panic": ("panic", [], "stopped", ("panic", "unreachable code has been reached")),
    "Deadlock": ("deadlock", [], "stopped", ("deadlock", "a task waits below what it needs")),
    "Uncaught": ("uncaught", [], "stopped", ("exception", "unknown constant _")),
    "Crash": ("crash", [], "stopped", ("died", "Gforth ended with status 139")),
    "OomKilled": ("oom-killed", [], "stopped", ("limit", "memory (killed by the system)")),
    "Signal": ("signal", [], "stopped", ("died", "signal 11")),
    "Forged": ("forged", [], "stopped", ("died", "status N: internal fault; nothing of the file is reported")),
    "NoReport": ("no-report", [], "stopped", ("died", "status 0 without a report")),
}
LAKEFILE = """abbrev mathlibOnlyLinters : Array LeanOption := #[⟨`linter.x, true⟩]
abbrev mathlibLeanOptions := #[
    ⟨`pp.unicode.fun, true⟩, -- pretty
    ⟨`autoImplicit, false⟩,
    ⟨`maxSynthPendingDepth, .ofNat 3⟩,
    ⟨`weak.linter.unreachableTactic, false⟩,
  ] ++ mathlibOnlyLinters
"""


def script(path, text):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(f"#!{sys.executable}\n{text}", encoding="utf-8")
    path.chmod(0o755)
    return path


class World:
    """A made-up Mathlib, pinned Lean, Gforth, seeds and elab in a temporary folder."""
    def __init__(self, folder):
        self.folder = pathlib.Path(folder)
        self.mathlib = self.folder / "mathlib"
        (self.mathlib / "Mathlib").mkdir(parents=True)
        (self.mathlib / "lakefile.lean").write_text(LAKEFILE, encoding="utf-8")
        self.lean = script(self.folder / "toolchains/pinned/bin/lean", FAKE_LEAN)
        (self.folder / "toolchains/pinned/lib/lean").mkdir(parents=True)
        self.elab = script(self.folder / "fake/bin/leanforth", FAKE_ELAB)
        self.gforth = script(self.folder / "gforth-fast", "print('gforth 1.0.0')\n")
        (self.folder / "seeds").mkdir()
        (self.folder / "seeds/init.seed").write_bytes(b"seed")
        self.sample = self.folder / "sample.txt"
        self.out = self.folder / "out"
        self.log = self.folder / "log"

    def file(self, name, kind, lean=(), olean=True):
        path = f"Mathlib/{name}.lean"
        lines = [f"-- fake: {kind}", *[f"-- lean: {m}" for m in lean], "theorem t : True := trivial"]
        (self.mathlib / path).parent.mkdir(parents=True, exist_ok=True)
        (self.mathlib / path).write_text("\n".join(lines) + "\n", encoding="utf-8")
        built = self.mathlib / f".lake/build/lib/lean/Mathlib/{name}.olean"
        if olean:
            built.parent.mkdir(parents=True, exist_ok=True)
            built.write_bytes(b"olean")
        return path

    def argv(self, *more):
        return ["--mathlib", str(self.mathlib), "--sample", str(self.sample), "--out", str(self.out),
                "--seeds", str(self.folder / "seeds"), "--lean", str(self.lean), "--gforth", str(self.gforth),
                "--leanforth", str(self.elab), "--poll", "0.02", "--free", "1", *more]

    def listed(self, paths, total=10):
        self.sample.write_text(f"# files {total} without-declarations 2 with-declarations {total - 2}\n"
                               + "".join(f"size\t{p}\n" for p in paths), encoding="utf-8")

    def run(self, *more, wait="0"):
        argv = self.argv(*more)
        said = io.StringIO()
        with mock.patch.dict(os.environ, FAKE_LOG=str(self.log), LF_START_WAIT=wait), \
                contextlib.redirect_stdout(said):
            status = ms.main(argv)
        return status, said.getvalue()

    def runs(self, suffix=""):
        file = pathlib.Path(str(self.log) + suffix)
        return file.read_text().split() if file.exists() else []

    def data(self):
        return json.loads(next(self.out.glob("*/report.json")).read_text())

    def record(self, path):
        found = list(self.out.glob(f"*/files/{ms.slug(path)}.json"))
        return json.loads(found[0].read_text()) if found else None


def alive(pid):
    try:
        return pathlib.Path(f"/proc/{pid}/stat").read_text().rsplit(")", 1)[1].split()[0] != "Z"
    except OSError:
        return False


class Sample(unittest.TestCase):
    def test_comments_and_strings_hide_no_declaration_and_make_none(self):
        for text in ("import A\n/- theorem x /- def y -/ lemma z -/\n", "-- def x\nimport A\n",
                     'attribute [local simp] foo "def x /-"\n', "open Foo in\nattribute [instance] bar\n",
                     "/-- def -/\ndeprecated_module (since := \"x\")\n", "initialize_simps_projections Foo\n"):
            self.assertFalse(ms.has_declaration(text), text)
        for text in ("theorem x : True := trivial\n", "@[simp, to_additive (attr := simp)]\nlemma y : a = a := rfl\n",
                     "@[expose] public section\nprotected noncomputable def z := 1\n",
                     "set_option maxHeartbeats 1 in theorem w : True := trivial\n",
                     'def s := "/-"\ntheorem after : True := trivial\n', "syntax \"x\" : term\n",
                     "scoped[Foo] notation \"ℕ\" => Nat\n", "initialize registerX\n", "alias a := b\n",
                     "deriving instance DecidableEq for Foo\n", "c '\"' d\nexample : True := trivial\n"):
            self.assertTrue(ms.has_declaration(text), text)

    def test_evenly_and_quotas(self):
        self.assertEqual(ms.evenly(list(range(10)), 5), [1, 3, 5, 7, 9])
        self.assertEqual(ms.evenly([1, 2], 5), [1, 2])
        got = ms.quotas({"Big": 80, "Mid": 19, "One": 1}, 10)
        self.assertEqual(sum(got.values()), 10)
        self.assertEqual((got["One"], got["Big"] > got["Mid"] >= 1), (1, True))
        self.assertEqual(ms.quotas({"a": 2, "b": 1}, 9), {"a": 2, "b": 1})

    def test_the_sample_is_made_again_the_same_and_read_back(self):
        files = [(f"Mathlib/{top}/F{i:02}.lean", 100 + 7 * i, i % 5 != 0)
                 for top in ("A", "B") for i in range(20)] + [("Mathlib/Tactic.lean", 900, False)]
        text = ms.sample_text(files, 4, 6)
        self.assertEqual(ms.sample_text(list(reversed(files)), 4, 6), text)
        sets, totals = ms.read_sample(text)
        self.assertEqual(totals, {"files": 41, "without-declarations": 9, "with-declarations": 32})
        self.assertEqual((len(sets["size"]), len(sets["folder"])), (4, 6))
        self.assertEqual({ms.top_folder(p) for p in sets["folder"]}, {"A", "B"})
        empty = {p for p, _, one in files if not one}
        self.assertFalse(empty & set(sets["size"] + sets["folder"]))
        self.assertEqual(ms.chosen(sets, "all"), list(dict.fromkeys(sets["size"] + sets["folder"])))
        self.assertEqual(ms.chosen(sets, "size", spread=2), [sets["size"][1], sets["size"][3]])
        self.assertEqual(ms.chosen(sets, "folder", limit=2), sets["folder"][:2])

    def test_the_committed_sample(self):
        sets, totals = ms.read_sample(ms.SAMPLE.read_text(encoding="utf-8"))
        self.assertEqual((len(sets["size"]), len(sets["folder"])), (100, 300))
        self.assertEqual(totals["files"], totals["with-declarations"] + totals["without-declarations"])
        self.assertEqual(len(set(sets["size"])), 100)

    def test_make_sample_from_the_command_line(self):
        with tempfile.TemporaryDirectory() as tmp:
            world = World(tmp)
            world.file("A/One", "equal")
            (world.mathlib / "Mathlib/All.lean").write_text("import Mathlib.A.One\n")
            with contextlib.redirect_stdout(io.StringIO()):
                self.assertEqual(ms.main(["--mathlib", str(world.mathlib), "--sample", str(world.sample),
                                          "--make-sample"]), 0)
            sets, totals = ms.read_sample(world.sample.read_text())
            self.assertEqual((sets["size"], totals["without-declarations"]), (["Mathlib/A/One.lean"], 1))


class Options(unittest.TestCase):
    def test_the_lakefile_without_its_linters(self):
        with tempfile.TemporaryDirectory() as tmp:
            world = World(tmp)
            self.assertEqual(ms.mathlib_options(world.mathlib),
                             ["pp.unicode.fun=true", "autoImplicit=false", "maxSynthPendingDepth=3"])
            self.assertEqual(ms.mathlib_options(world.folder), list(ms.OPTIONS))


class Verdicts(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.world = World(cls.tmp.name)
        cls.paths = [cls.world.file(f"Cases/{n}", kind, lean) for n, (kind, lean, _, _) in CASES.items()]
        cls.paths.append(cls.world.file("Cases/Unbuilt", "equal", olean=False))
        cls.world.listed(cls.paths, total=102)
        cls.status, cls.said = cls.world.run("--jobs", "4")

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def test_every_ending_has_its_verdict_and_cause(self):
        self.assertEqual(self.status, 0, self.said)
        for name, (_, _, verdict, why) in CASES.items():
            record = self.world.record(f"Mathlib/Cases/{name}.lean")
            found = record["cause"] and (record["cause"]["kind"], record["cause"]["name"])
            self.assertEqual((record["verdict"], found), (verdict, why), (name, record))

    def test_a_missing_module_file_is_no_comparison_and_no_run(self):
        record = self.world.record("Mathlib/Cases/Unbuilt.lean")
        self.assertEqual((record["verdict"], record["cause"]["kind"]), ("stopped", "not-compared"))
        self.assertNotIn("Mathlib/Cases/Unbuilt.lean", self.world.runs())

    def test_leans_answer_is_taken_with_the_options_and_kept(self):
        self.assertEqual(sorted(self.world.runs(".lean")), sorted(self.paths[:-1]))
        answer = json.loads((self.world.out / "lean" / f"{ms.slug(self.paths[1])}.json").read_text())
        self.assertEqual((answer["status"], answer["messages"][0][5]), (0, "unused variable 'x'"))

    def test_warnings_that_differ_are_said_of_an_equal_file(self):
        data = self.world.data()
        self.assertEqual(data["equalWithOtherMessages"], ["Mathlib/Cases/OtherWarning.lean"])
        self.assertIn("Lean's messages differ: 1", self.said)

    def test_the_groups_are_the_schemas(self):
        schema = json.loads((ROOT / "schemas" / "elab-report-0.1.schema.json").read_text())
        self.assertEqual(["equal", *ms.OTHER_WAYS], schema["$defs"]["comparison"]["required"])

    def test_the_report(self):
        data = self.world.data()
        self.assertEqual((data["format"], data["version"]), (ms.FORMAT, ms.FORMAT_VERSION))
        self.assertEqual(data["verdicts"], {"equal": 3, "differs": 2, "stopped": len(CASES) - 5 + 1})
        self.assertEqual((data["ran"], data["notRun"]), (len(CASES) + 1, []))
        self.assertEqual(data["parts"]["seeds"]["cpu"]["median"], 1.0)
        self.assertEqual(data["parts"]["all"]["wall"]["median"], 6.0)
        self.assertLessEqual(len(data["slowest"]), 10)
        self.assertEqual(list(data["perSet"]), ["size"])   # only the set that was chosen
        self.assertEqual({e["set"] for e in data["estimate"]}, {"size"})
        whole = data["estimate"][0]
        self.assertEqual((whole["set"], whole["basis"], whole["files"]), ("size", "all runs", len(CASES)))
        self.assertAlmostEqual(whole["cpuHours"], whole["meanCpuSeconds"] * 100 / 3600, delta=0.1)
        text = next(self.world.out.glob("*/report.txt")).read_text()
        self.assertIn("equal to Lean's: 3; accepted, constants differ: 2", text)
        self.assertIn("no-code: Lean.Foo.bar", text)
        self.assertIn("not run:", text)


class Causes(unittest.TestCase):
    def test_the_most_frequent_first_with_the_cheapest_example(self):
        def record(name, kind, cpu):
            return {"file": name, "cpu": cpu, "cause": ms.cause(kind, "x", name)}
        records = [record("a", "died", 1), record("b", "rejected", 5), record("c", "rejected", 2)]
        self.assertEqual([(c["kind"], c["files"], c["example"]) for c in ms.causes(records)],
                         [("rejected", 2, "c"), ("died", 1, "a")])

    def test_names_and_numbers_are_masked_so_equal_causes_group(self):
        self.assertEqual(ms.mask("no field 'a.b' in `C` at 12"), "no field _ in _ at N")
        self.assertEqual(ms.mask("the kernel's step of u64"), "the kernel's step of u64")
        self.assertEqual(ms.mask("no 'A.mk'_of' in mk' of 'b''"), "no _ in mk' of _")

    def test_messages(self):
        warn, error = ("warning", 1, 0, 1, 2, "w"), ("error", 4, 0, 4, 1, "bad 'x'\nmore")
        self.assertIsNone(ms.message_difference([warn, error], [error, warn]))
        self.assertEqual(ms.message_difference([warn, error], [])[0], "ours only: error: bad _")
        self.assertEqual(ms.message_difference([], [warn])[0], "Lean's only: warning: w")

    def test_a_report_of_another_status_than_the_process_is_no_success(self):
        summary = {"format": ms.REPORT_FORMAT, "status": 0, "refused": 0, "leanErrors": False,
                   "accepted": 1, "acceptedAuxiliary": 0, "notProved": 0, "relaxed": 0}
        comparison = {"comparedWith": "x", "same": True}
        out = "\n".join(json.dumps(o) for o in (comparison, summary))
        self.assertEqual(ms.classify(0, None, out, "")["verdict"], "equal")
        self.assertEqual(ms.classify(1, None, out, "")["cause"]["kind"], "died")
        self.assertEqual(ms.classify(0, None, out + "\nprinted after", "")["verdict"], "stopped")
        self.assertEqual(ms.classify(0, None, json.dumps(summary), "")["cause"]["kind"], "not-compared")


class Limits(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.world = World(self.tmp.name)

    def tearDown(self):
        self.tmp.cleanup()

    def test_the_time_limit_ends_the_run_and_what_it_started(self):
        path = self.world.file("Slow", "slow")
        self.world.listed([path])
        self.world.run("--time", "1")
        record = self.world.record(path)
        self.assertEqual((record["cause"]["kind"], record["cause"]["name"]), ("limit", "time"))
        self.assertGreater(record["cpu"], 0)
        child = int(pathlib.Path(str(self.world.log) + ".child").read_text())
        for _ in range(100):
            if not alive(child):
                break
            time.sleep(0.05)
        self.assertFalse(alive(child))

    def test_the_memory_limit(self):
        path = self.world.file("Big", "memory")
        self.world.listed([path])
        self.world.run("--memory", "200", "--time", "30")
        record = self.world.record(path)
        self.assertEqual((record["cause"]["kind"], record["cause"]["name"]), ("limit", "memory"))
        self.assertGreater(record["peakMB"], 200)

    def test_an_interrupted_survey_leaves_nothing_running_and_stores_no_result(self):
        path = self.world.file("Slow", "slow")
        self.world.listed([path])
        child = pathlib.Path(str(self.world.log) + ".child")
        survey = subprocess.Popen(
            [sys.executable, str(ROOT / "scripts/mathlib-survey.py"), *self.world.argv()],
            env=dict(os.environ, FAKE_LOG=str(self.world.log)), stdout=subprocess.PIPE, text=True)
        for _ in range(600):
            if child.exists() and child.read_text():
                break
            time.sleep(0.05)
        survey.send_signal(signal.SIGTERM)
        said = survey.communicate(timeout=30)[0]
        self.assertEqual(survey.returncode, 130, said)
        self.assertIsNone(self.world.record(path))
        self.assertIn("interrupted", said)
        for _ in range(100):
            if not alive(int(child.read_text())):
                break
            time.sleep(0.05)
        self.assertFalse(alive(int(child.read_text())))

    def test_a_refused_start_is_no_result(self):
        path = self.world.file("Refused", "refused-start")
        self.world.listed([path])
        status, said = self.world.run()
        self.assertEqual((status, self.world.record(path)), (0, None))
        self.assertIn(ms.NEVER, said)
        self.assertEqual(self.world.data()["notRun"], [path])

    def test_a_refused_start_is_tried_again(self):
        path = self.world.file("Refused", "refused-start")
        self.world.listed([path])
        with mock.patch.object(ms.parallel_runs, "START_PAUSE", 0.05):
            self.world.run(wait="1")
        self.assertGreater(len(self.world.runs()), 1)

    def test_room_for_another(self):
        self.assertTrue(ms.room_for_one_more(3500, [], 10))
        self.assertFalse(ms.room_for_one_more(3500, [500.0], 6000))
        self.assertTrue(ms.room_for_one_more(3500, [500.0], 6600))
        self.assertTrue(ms.room_for_one_more(3500, [4000.0], 3600))

    def test_the_run_is_under_ulimit_and_nice(self):
        run = ms.bounded(ms.limited(["bash", "-c", "ulimit -u; nice"], 900, 7), poll=0.02)
        self.assertEqual(run.stdout.split(), ["900", str(min(19, os.nice(0) + 7))])


class Resume(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.world = World(self.tmp.name)
        self.paths = [self.world.file("A", "equal"), self.world.file("B", "slow")]
        self.world.listed(self.paths)
        self.world.run("--time", "1")

    def tearDown(self):
        self.tmp.cleanup()

    def test_resume_runs_only_what_has_no_result(self):
        self.world.run("--time", "1", "--resume")
        self.assertEqual(sorted(self.world.runs()), self.paths)
        self.world.run("--time", "1")
        self.assertEqual(len(self.world.runs()), 4)
        self.assertEqual(len(self.world.runs(".lean")), 2, "Lean's answers are kept")

    def test_a_larger_limit_or_another_source_runs_again(self):
        self.world.run("--time", "2", "--resume")
        self.assertEqual(self.world.runs().count(self.paths[1]), 2)
        self.assertEqual(self.world.runs().count(self.paths[0]), 1)
        self.world.file("A", "differ")
        self.world.run("--time", "2", "--resume")
        self.assertEqual(self.world.runs().count(self.paths[0]), 2)
        self.assertEqual(self.world.record(self.paths[0])["verdict"], "differs")

    def test_another_code_version_has_its_own_folder(self):
        with self.world.elab.open("a") as out:
            out.write("# changed\n")
        self.world.run("--time", "1", "--resume")
        self.assertEqual(len(list(self.world.out.glob("*/report.json"))), 2)
        self.assertEqual(len(self.world.runs()), 4)

    def test_report_only_runs_nothing(self):
        status, said = self.world.run("--report-only")
        self.assertEqual((status, len(self.world.runs())), (0, 2))
        self.assertIn("run: 2 of the 2 files chosen", said)


class Refusals(unittest.TestCase):
    def test_a_folder_without_mathlib_and_a_missing_sample(self):
        with tempfile.TemporaryDirectory() as tmp:
            world = World(tmp)
            with contextlib.redirect_stderr(io.StringIO()):
                self.assertEqual(world.run()[0], 3)
                self.assertEqual(ms.main(["--mathlib", tmp, "--make-sample"]), 3)
                with self.assertRaises(SystemExit) as stop:
                    ms.main(["--mathlib", str(world.mathlib)])
            self.assertEqual(stop.exception.code, 2)


if __name__ == "__main__":
    unittest.main()
