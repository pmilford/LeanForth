#!/usr/bin/env python3
"""Unit tests of scripts/mathlib-survey.py and tests/support/bounded_run.py (no Lean, no seeds, no
Gforth, no Mathlib): the sample and the order it runs in; the options; the verdict of every way a
run can end, over a fake elab, a fake pinned Lean and a made-up Mathlib folder, through the
script's own command line; another library beside Mathlib (--library), made up, and what of it
is refused; the limits; what a stored result depends on and what --resume keeps;
the report, its intervals and its estimate.

Usage (from the repository root): python3 tests/scripts/test_mathlib_survey.py
"""
import contextlib
import importlib.util
import io
import json
import os
import pathlib
import resource
import signal
import subprocess
import sys
import tempfile
import threading
import time
import unittest
from unittest import mock

ROOT = pathlib.Path(__file__).resolve().parents[2]


def module(name, file):
    spec = importlib.util.spec_from_file_location(name, ROOT / file)
    loaded = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(loaded)
    return loaded


ms = module("mathlib_survey", "scripts/mathlib-survey.py")
br = ms.bounded_run

# The fake elab: what it does is named by the first line of the file it is given (`-- fake: KIND`).
# It notes each run in $FAKE_LOG.
FAKE_ELAB = r'''
import json, os, signal, subprocess, sys, time
args, path = sys.argv[1:], sys.argv[-1]
assert args[0] == "elab" and "--times" in args and "--json" in args, args
assert "--trust-imports" not in args, "the survey asks for full checks alone"
assert os.getcwd().endswith(("mathlib", "toy")) and os.path.isfile(path) and os.environ["GFORTH"], os.getcwd()
with open(os.environ["FAKE_LOG"], "a") as log:
    log.write(path + "\n")
with open(os.environ["FAKE_LOG"] + ".args", "a") as log:
    log.write(json.dumps({"program": "elab", "cwd": os.getcwd(), "args": args}) + "\n")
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
            ("equal", "otherBinders", "otherProof", "different", "onlyHere", "onlyInLean", "renumbered", "noted", "quoted", "placed")}

def operation(verdict):
    return {"operation": "Lean.Environment.addDeclCore", "verdict": verdict, "reason": "it may differ"}

BARE, UNSURE = operation("answered without binder names"), operation("not supported yet by LeanForth")

def report(status, refused=(), same=True, lean_errors=False, checked=None, not_compared=None,
           said=None, count=None, comparison=None, not_proved=0, unsafe=None, operations=(), module=b"olean"):
    if "-o" in args:
        name = args[args.index("-o") + 1]
        assert args[args.index("--package") + 1] in ("mathlib", "Toy"), args
        os.makedirs(os.path.dirname(name), exist_ok=True)
        if status in (0, 7):
            open(name, "wb").write(module)
        out({"moduleFile": name, "written": status in (0, 7),
             **({"parts": []} if status in (0, 7) else {"reason": "not everything was accepted", "olderThere": False})})
    for who, verdict, reason in refused:
        out({"declaration": who, "verdict": verdict, "reason": reason})
    for line in operations:                    # (after the refused, before the accepted)
        out(line)
    out({"declaration": "a", "verdict": "accepted", "proved": True, "axioms": [], "importedConstants": 3})
    if comparison is not None:
        out({"comparedWith": olean, **comparison})
    elif not_compared:
        out({"comparedWith": olean, "notCompared": not_compared})
    else:
        out({"comparedWith": olean, "same": same, "checked": checked or hows(equal=group(1, "a")),
             "unsafeOrPartial": unsafe or hows()})
    out({"format": "leanforth-elab-report", "version": "0.1", "leanErrors": lean_errors, "accepted": 1,
         "acceptedAuxiliary": 0, "notProved": not_proved, "relaxed": 0,
         "refused": len(refused) if count is None else count, "wrongAttempts": 0,
         "status": status if said is None else said})
    times()
    sys.stdout.flush()
    sys.exit(status)

def stops(status, error=None, stderr=None):
    if stderr:
        print(stderr, file=sys.stderr, flush=True)
    if error:
        print("error: " + error)
    times()
    sys.exit(status)

def child(code):
    """A process of the run's own, as Gforth is below the launcher. Each ends by itself within 60 s:
    a killed test, or a planted fault that takes the kill away, leaves nothing for good."""
    return subprocess.Popen([sys.executable, "-c", code])

def leave(code):
    open(os.environ["FAKE_LOG"] + ".child", "w").write(str(child(code).pid))

if kind == "equal":
    report(0)
elif kind == "other-bytes":
    report(0, module=b"other")
elif kind == "not-proved":
    report(0, not_proved=2)
elif kind == "warning":                    # the same warning as Lean's
    message("unused variable 'x'")
    report(0)
elif kind == "equal-other-warning":
    message("only LeanForth warns")
    report(0)
elif kind == "differ":
    report(7, same=False, checked=hows(different=group(1, "Foo.bar"), onlyHere=group(2, "x", "y")))
elif kind.startswith("published"):         # differs from the published module file, not from a fresh one
    if "/fresh/" not in olean:
        report(7, same=False, checked=hows(different=group(1, "Foo.bar")))
    if kind == "published-warns":
        message("only LeanForth warns")
    if kind == "published-stops":
        stops(5, "internal fault", "INTERNAL PANIC: unreachable code has been reached")
    report(0)
elif kind == "binders":
    report(7, same=False, checked=hows(equal=group(1, "a"), otherBinders=group(1, "Foo.imp")))
elif kind == "groups-but-same":            # an inconsistent report is not equal
    report(0, same=True, checked=hows(different=group(3, "Foo.z")))
elif kind == "unsafe-differs":             # only the unsafe or partial constants differ
    report(0, unsafe=hows(different=group(1, "Foo.u")))
elif kind == "noisy":                      # a full report counts, whatever standard error says
    print("gforth: Cannot allocate memory\nleanforth: internal fault: Gforth ended with status 137",
          file=sys.stderr)
    report(0)
elif kind == "not-exec":                   # the launcher's own line
    print("leanforth: internal fault: could not start Gforth: exec failed (status 126); the user has 40 "
          "threads, process limit 1200", file=sys.stderr)
    sys.exit(5)
elif kind == "says-exec-failed":
    stops(5, "uncaught exception: exec failed; nothing of the file counts")
elif kind == "panic-no-space":
    stops(5, "internal fault", "INTERNAL PANIC: No space left on device")
elif kind == "ended-137":
    sys.exit(137)
elif kind == "moves-mathlib":              # Mathlib's commit changes while the survey runs
    open(".git/HEAD", "w").write("e" * 40 + "\n")
    report(0)
elif kind == "moves-imports":              # the same from a library's folder, beside Mathlib's
    open("../mathlib/.git/HEAD", "w").write("e" * 40 + "\n")
    report(0)
elif kind == "not-same":
    report(0, same=False)
elif kind == "other-imports":
    report(7, comparison={"same": False, "imports": {"onlyHere": ["import X"], "onlyInLean": []},
                          "checked": hows(equal=group(1, "a")), "unsafeOrPartial": hows()})
elif kind == "no-groups":
    report(0, comparison={"same": True})
elif kind == "odd-group":                  # the script itself fails on this one
    report(0, checked={"equal": group(1), "different": 3})
elif kind == "refused-unnamed":
    report(0, count=1)
elif kind == "status-said-0":
    report(3, said=0)
elif kind == "status-said-3":
    report(0, said=3)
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
elif kind == "another-constant":           # a cause of its own, not a consequence
    report(2, refused=[("t", "not checked", "it uses 'x', which was another constant when it was elaborated"),
                       ("u", "rejected", "later")])
elif kind == "hidden":
    report(2, refused=[("t", "not supported yet by LeanForth", "it uses the imported 'B.c', which LeanForth "
                        "cannot check without the hidden parts of the imports")])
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
elif kind == "may-differ":
    report(2, operations=[UNSURE, BARE])
elif kind == "may-differ-constants":       # the difference may come from the operation
    report(2, same=False, checked=hows(different=group(1, "Foo.bar")), operations=[UNSURE])
elif kind == "bare-binders":               # right by Lean's ==: no cause
    report(0, operations=[BARE])
elif kind == "refused-before-operation":
    report(1, refused=[("u", "rejected", "application type mismatch in declaration 'u'")], operations=[BARE])
elif kind == "status-2-bare":
    report(2, operations=[BARE])
elif kind == "kernel-fuel":
    report(2, refused=[("t", "not checked", "LeanForth's kernel refused it over the real constants of its "
                        "imports (fuel exhausted)")])
elif kind == "uncompiled":
    stops(2, "not supported yet by LeanForth: the file runs Lean code that LeanForth cannot compile; "
             "nothing of it is reported",
          "leanforth: refused: the IR of Lean.Foo.bar\nleanforth: the reason: no such word")
elif kind == "panic":
    stops(5, "internal fault; nothing of the file counts", "INTERNAL PANIC: unreachable code has been reached")
elif kind == "deadlock":
    stops(2, "not supported yet by LeanForth: tasks wait and no task is left to run that could end a wait (a deadlock")
elif kind == "uncaught":
    stops(5, "uncaught exception: unknown constant 'x'; nothing of the file counts")
elif kind == "crash":
    print("leanforth: internal fault: Gforth ended with status 139", file=sys.stderr)
    sys.exit(5)
elif kind == "signal":
    os.kill(os.getpid(), signal.SIGSEGV)
elif kind == "killed":
    os.kill(os.getpid(), signal.SIGKILL)
elif kind == "oom-killed":
    print("leanforth: internal fault: Gforth ended with status 137", file=sys.stderr)
    sys.exit(5)
elif kind == "no-memory":
    print("gforth: Cannot allocate memory", file=sys.stderr)
    sys.exit(1)
elif kind == "no-space":
    stops(5, "write failed: No space left on device")
elif kind == "not-started":
    sys.exit(127)
elif kind == "slow":                       # only waits, with a child of its own
    leave("import time; time.sleep(60)")
    time.sleep(60)
elif kind == "busy":                       # the processor time is the child's
    child("import time\nend = time.monotonic() + 60\nwhile time.monotonic() < end: pass").wait()
elif kind == "memory":                     # the memory is the child's
    child("import time; hold = bytearray(400 * 10 ** 6); time.sleep(60)").wait()
elif kind == "leftover":                   # ends well and leaves a child
    leave("import time; time.sleep(60)")
    report(0)
elif kind == "refused-start":
    print("fork: Resource temporarily unavailable", file=sys.stderr)
    sys.exit(5)
elif kind == "forged":                     # the file prints a whole report of success, then dies
    try:
        report(0)
    except SystemExit:
        pass
    stops(5, "internal fault; nothing of the file counts")
elif kind == "no-report":
    sys.exit(0)
elif kind == "edits-the-code":             # LeanForth's code changes while the survey runs
    open(sys.argv[0], "a").write("# changed\n")
    report(0)
elif kind == "edits-the-module":
    open(olean, "a").write("rebuilt")
    report(0)
sys.exit("unknown fake " + kind)
'''

# The fake pinned Lean: `-- lean: SEVERITY TEXT` lines of the file are its messages, and
# `-- lean-run: kill|enomem` a run of it that gives no answer.
FAKE_LEAN = r'''
import json, os, signal, sys
if "--version" in sys.argv:
    print("Lean (version 4.35.0, x86_64, commit 0, Release)")
    sys.exit(0)
assert "--json" in sys.argv and "-D" in sys.argv and os.environ["LEAN_PATH"], sys.argv
kind = "fresh" if "-o" in sys.argv else "lean"
with open(os.environ["FAKE_LOG"] + "." + kind, "a") as log:
    log.write(sys.argv[-1] + "\n")
with open(os.environ["FAKE_LOG"] + ".args", "a") as log:
    log.write(json.dumps({"program": kind, "cwd": os.getcwd(), "args": sys.argv[1:],
                          "path": os.environ["LEAN_PATH"]}) + "\n")
status = 0
for line in open(sys.argv[-1]):
    if line.startswith("-- fresh: fails"):           # no module file from a run with -o
        if kind == "fresh":
            sys.exit(1)
        continue
    if line.startswith("-- lean-run:"):
        if "kill" in line:
            os.kill(os.getpid(), signal.SIGKILL)
        print("Cannot allocate memory", file=sys.stderr)
        sys.exit(1)
    if line.startswith("-- lean: exit "):          # a status without a message
        status = int(line.split()[-1])
        continue
    if line.startswith("-- lean:"):
        severity, text = line[len("-- lean:"):].split(None, 1)
        status = 1 if severity == "error" else status
        print(json.dumps({"severity": severity, "data": text.strip(), "pos": {"line": 3, "column": 0},
                          "endPos": None, "fileName": sys.argv[-1]}))
if kind == "fresh" and status == 0:
    open(sys.argv[sys.argv.index("-o") + 1], "w").write("fresh\n")
sys.exit(status)
'''

# name: (fake's kind, Lean's messages, the verdict, the cause's kind and name)
CASES = {
    "Equal": ("equal", [], "equal", None),
    "NotProved": ("not-proved", [], "equal", None),
    "Warning": ("warning", ["warning unused variable 'x'"], "equal", None),
    "OtherWarning": ("equal-other-warning", [], "lean-differs",
                     ("message-differs", "ours only: warning: only LeanForth warns")),
    "LeanRefuses": ("equal", ["error no such field"], "lean-differs",
                    ("lean-errors", "pinned Lean reports an error, LeanForth none")),
    "Noisy": ("noisy", [], "equal", None),
    "LeanStatusAlone": ("equal", ["exit 1"], "lean-differs",
                        ("lean-errors", "pinned Lean reports an error, LeanForth none")),
    "UnsafeDiffers": ("unsafe-differs", [], "differs", ("constants-differ", "different")),
    "Differ": ("differ", [], "differs", ("constants-differ", "different+onlyHere")),
    "Binders": ("binders", [], "differs", ("constants-differ", "otherBinders")),
    "GroupsButSame": ("groups-but-same", [], "differs", ("constants-differ", "different")),
    "NotSame": ("not-same", [], "differs", ("constants-differ", "(no group named)")),
    "OtherImports": ("other-imports", [], "differs", ("constants-differ", "imports")),
    "NoGroups": ("no-groups", [], "stopped", ("not-compared", "the comparison has no groups")),
    "RefusedUnnamed": ("refused-unnamed", [], "stopped", ("died", "a declaration refused and none named")),
    "StatusSaid0": ("status-said-0", [], "stopped", ("died", "status 3 beside a report of status 0")),
    "StatusSaid3": ("status-said-3", [], "stopped", ("died", "status 0 beside a report of status 3")),
    "Message": ("message", [], "stopped", ("message-differs", "ours only: error: unknown identifier _")),
    "LeanToo": ("lean-too", ["error boom"], "stopped", ("lean-refuses", "boom")),
    "Unsupported": ("unsupported", [], "stopped",
                    ("not-supported", "unsafe inductive types are not supported yet")),
    "Rejected": ("rejected", [], "stopped", ("rejected", "application type mismatch in declaration _")),
    "AnotherConstant": ("another-constant", [], "stopped",
                        ("not-checked", "it uses _, which was another constant when it was elaborated")),
    "Hidden": ("hidden", [], "stopped",
               ("not-supported", "LeanForth cannot check without the hidden parts of the imports: B.c")),
    "Import": ("import", [], "stopped", ("import-refused", "Nat.bad: which LeanForth's kernel rejected")),
    "Fuel": ("fuel", [], "stopped", ("limit", "kernel fuel")),
    "ImportMemory": ("import-memory", [], "stopped",
                     ("limit", "kernel memory, checking the imported Big.one")),
    "PartsDiffer": ("parts-differ", [], "stopped",
                    ("malformed", "the exported and private part of A.mk'_surjective (module M.Defs) differ")),
    "ImportReason": ("import-reason", [], "stopped", ("import-refused", "A.mk': application type mismatch in _")),
    "MayDiffer": ("may-differ", [], "stopped", ("may differ", "Lean.Environment.addDeclCore")),
    "MayDifferConstants": ("may-differ-constants", [], "stopped", ("may differ", "Lean.Environment.addDeclCore")),
    "BareBinders": ("bare-binders", [], "equal", None),
    "RefusedBeforeOperation": ("refused-before-operation", [], "stopped",
                               ("rejected", "application type mismatch in declaration _")),
    "Status2Bare": ("status-2-bare", [], "stopped", ("died", "status 2 without a named cause")),
    "KernelFuel": ("kernel-fuel", [], "stopped", ("limit", "kernel fuel")),
    "Uncompiled": ("uncompiled", [], "stopped", ("no-code", "Lean.Foo.bar")),
    "Panic": ("panic", [], "stopped", ("panic", "unreachable code has been reached")),
    "Deadlock": ("deadlock", [], "stopped", ("deadlock", "no task is left to run")),
    "Uncaught": ("uncaught", [], "stopped", ("exception", "unknown constant _")),
    "Crash": ("crash", [], "stopped", ("died", "Gforth ended with status 139")),
    "Signal": ("signal", [], "stopped", ("died", "signal 11")),
    "Forged": ("forged", [], "stopped", ("died", "status N: internal fault; nothing of the file counts")),
    "NoReport": ("no-report", [], "stopped", ("died", "status 0 without a report")),
    "Killed": ("killed", [], "machine", ("machine", "signal 9, not sent by the survey")),
    "OomKilled": ("oom-killed", [], "machine", ("machine", "Gforth ended with status 137")),
    "NoMemory": ("no-memory", [], "stopped", ("unclear", "gforth: Cannot allocate memory")),
    "NoSpace": ("no-space", [], "stopped", ("unclear", "error: write failed: No space left on device")),
    "SaysExecFailed": ("says-exec-failed", [], "stopped",
                       ("unclear", "error: uncaught exception: exec failed; nothing of the file counts")),
    "PanicNoSpace": ("panic-no-space", [], "stopped",
                     ("unclear", "INTERNAL PANIC: No space left on device")),
    "NotStarted": ("not-started", [], "machine",
                   ("machine", "status 127: not started, or ended from outside")),
    "Ended137": ("ended-137", [], "machine", ("machine", "status 137: not started, or ended from outside")),
    "NotExec": ("not-exec", [], "machine", ("machine", "could not start Gforth: exec failed (status 126)")),
}
COUNT = {v: sum(c[2] == v for c in CASES.values()) for v in (*ms.COUNTED, "machine")}
LAKEFILE = """abbrev mathlibOnlyLinters : Array LeanOption := #[⟨`linter.x, true⟩]
abbrev mathlibLeanOptions := #[
    ⟨`pp.unicode.fun, true⟩, -- pretty
    ⟨`autoImplicit, false⟩,
    ⟨`maxSynthPendingDepth, .ofNat 3⟩,
    ⟨`weak.linter.unreachableTactic, false⟩,
  ] ++ mathlibOnlyLinters
"""


PIN = (ROOT / "lean-toolchain").read_text(encoding="utf-8")
# A made-up library that imports Mathlib, as Physlib does: two roots with options of their own.
TOY_LAKEFILE = """name = "Toy"
defaultTargets = ["Toy"]

[[require]]
name = "mathlib"
rev = "v4.35.0"

[[lean_lib]]
name = "Toy"
moreLeanArgs = ["-Dwarn.sorry=false", "-Dweak.says.verify=true"]

[[lean_lib]]
name = "ToyAlpha"
moreLeanArgs = ["-Dwarn.sorry=true", "-Dweak.linter.x=true", "-Dlinter.y=false"]

[[lean_exe]]
name = "tool"
srcDir = "scripts"
"""
TOY_OPTIONS = {"Toy": ["warn.sorry=false", "weak.says.verify=true"], "ToyAlpha": ["warn.sorry=true"]}


def script(path, text):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(f"#!{sys.executable}\n{text}", encoding="utf-8")
    path.chmod(0o755)
    return path


class World:
    """A made-up Mathlib, pinned Lean, Gforth, seeds and elab in a temporary folder."""
    def __init__(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.folder = pathlib.Path(self.tmp.name)
        self.mathlib = self.folder / "mathlib"
        (self.mathlib / "Mathlib").mkdir(parents=True)
        (self.mathlib / "lakefile.lean").write_text(LAKEFILE, encoding="utf-8")
        (self.mathlib / ".git").mkdir()
        (self.mathlib / ".git/HEAD").write_text("a" * 40 + "\n")
        self.lean = script(self.folder / "toolchains/pinned/bin/lean", FAKE_LEAN)
        (self.folder / "toolchains/pinned/lib/lean").mkdir(parents=True)
        self.elab = script(self.folder / "fake/bin/leanforth", FAKE_ELAB)
        self.gforth = script(self.folder / "gforth-fast", "print('gforth 1.0.2')\n")
        (self.folder / "seeds").mkdir()
        (self.folder / "seeds/init.seed").write_bytes(b"seed")
        self.sample = self.folder / "sample.txt"
        self.out = self.folder / "out"
        self.log = self.folder / "log"

    def library(self):
        """Makes the made-up library Toy beside Mathlib; argv names it from here on."""
        self.toy = self.folder / "toy"
        for root in TOY_OPTIONS:
            (self.toy / root).mkdir(parents=True)
        (self.toy / ".lake/build/lib/lean").mkdir(parents=True)
        (self.toy / ".git").mkdir()
        (self.toy / ".git/HEAD").write_text("b" * 40 + "\n")
        (self.toy / "lakefile.toml").write_text(TOY_LAKEFILE, encoding="utf-8")
        (self.toy / "lean-toolchain").write_text(PIN, encoding="utf-8")
        (self.mathlib / "lean-toolchain").write_text(PIN, encoding="utf-8")
        for built in (".lake/build/lib/lean", ".lake/packages/aux/.lake/build/lib/lean"):
            (self.mathlib / built).mkdir(parents=True)
        return self

    def file(self, name, kind, lean=(), olean=True, lean_run=None, root="Mathlib"):
        path = f"{root}/{name}.lean"
        tree = self.mathlib if root == "Mathlib" else self.toy
        lines = [f"-- fake: {kind}", *[f"-- lean: {m}" for m in lean]]
        lines += [f"-- lean-run: {lean_run}"] if lean_run else []
        (tree / path).parent.mkdir(parents=True, exist_ok=True)
        (tree / path).write_text("\n".join([*lines, "theorem t : True := trivial"]) + "\n",
                                 encoding="utf-8")
        if olean:
            self.build(name, root=root)
        return path

    def build(self, name, text=b"olean", root="Mathlib"):
        tree = self.mathlib if root == "Mathlib" else self.toy
        built = tree / f".lake/build/lib/lean/{root}/{name}.olean"
        built.parent.mkdir(parents=True, exist_ok=True)
        built.write_bytes(text)

    def argv(self, *more):
        library = ["--library", str(self.toy)] if hasattr(self, "toy") else []
        return [*library, "--mathlib", str(self.mathlib), "--sample", str(self.sample), "--out", str(self.out),
                "--seeds", str(self.folder / "seeds"), "--lean", str(self.lean), "--gforth", str(self.gforth),
                "--leanforth", str(self.elab), "--poll", "0.02", "--free", "1", *more]

    def listed(self, paths, total=10, folder=()):
        self.sample.write_text(f"# files {total} without-declarations 2 with-declarations {total - 2}\n"
                               + "".join(f"size\t{p}\n" for p in paths)
                               + "".join(f"folder\t{p}\n" for p in folder), encoding="utf-8")

    def run(self, *more, wait="0"):
        said = io.StringIO()
        with mock.patch.dict(os.environ, FAKE_LOG=str(self.log), LF_START_WAIT=wait), \
                contextlib.redirect_stdout(said), contextlib.redirect_stderr(said):
            status = ms.main(self.argv(*more))
        return status, said.getvalue()

    def runs(self, suffix=""):
        file = pathlib.Path(str(self.log) + suffix)
        return file.read_text().split() if file.exists() else []

    def commands(self, program):
        """{file: how the fake program was run on it}."""
        lines = pathlib.Path(str(self.log) + ".args").read_text().splitlines()
        return {c["args"][-1]: c for c in map(json.loads, lines) if c["program"] == program}

    def data(self):
        newest = max(self.out.glob("*/report.json"), key=lambda f: f.stat().st_mtime_ns)
        return json.loads(newest.read_text())

    def text(self):
        return max(self.out.glob("*/report.txt"), key=lambda f: f.stat().st_mtime_ns).read_text()

    def record(self, path):
        found = list(self.out.glob(f"*/files/{ms.slug(path)}.json"))
        return json.loads(found[0].read_text()) if found else None

    def child_is_gone(self):
        pid = int(pathlib.Path(str(self.log) + ".child").read_text())
        for _ in range(100):
            try:
                if pathlib.Path(f"/proc/{pid}/stat").read_bytes().rsplit(b")", 1)[1].split()[0] == b"Z":
                    return True
            except OSError:
                return True
            time.sleep(0.05)
        return False


class Surveyed(unittest.TestCase):
    def setUp(self):
        self.world = World()
        self.addCleanup(self.world.tmp.cleanup)

    def one(self, name, kind, **more):
        path = self.world.file(name, kind, **more)
        self.world.listed([path])
        return path

    def judged(self, path):
        """(verdict, cause kind, cause name) of the one file of a report-only call."""
        data = self.world.data()
        if data["machine"]:
            return "machine", "machine", data["machine"][0]["name"]
        if not data["counted"]:
            return "not run", next(iter(data["notRun"])), ""
        verdict = next(v for v, s in data["verdicts"].items() if s["files"])
        why = data["causes"][0] if data["causes"] else {"kind": None, "name": None}
        return verdict, why["kind"], why["name"]


class WriteModules(Surveyed):
    """--write-modules: elab is asked for the files, and their bytes are counted, in no verdict."""
    way = ()

    def one_of_each(self):
        paths = [self.world.file(name, kind) for name, kind in
                 (("A/B", "equal"), ("C", "other-bytes"), ("D", "rejected"))]
        self.world.listed(paths)
        return paths

    def test_the_bytes_are_compared_and_no_verdict_rests_on_them(self):
        paths = self.one_of_each()
        status, said = self.world.run("--write-modules", *self.way)
        self.assertEqual(status, 0, said)
        data = self.world.data()
        self.assertEqual(data["verdicts"]["equal"]["files"], 2, said)
        found = data["modules"]
        self.assertEqual((found["written"], found["same"], found["bytes"]), (2, 1, 10), found)
        self.assertEqual([(o["file"], o["parts"]) for o in found["other"]], [(paths[1], [".olean"])])
        self.assertEqual([n["file"] for n in found["notWritten"]], [paths[2]])
        text = self.world.text()
        self.assertIn("module files written: 2 (0.0 MB); every byte as in the library's own build: 1; not written: 1", text)
        self.assertIn("other bytes: Mathlib/C.lean (.olean): ", text)
        made = next(self.world.out.glob("*/modules/Mathlib/A/B.olean"))
        self.assertEqual(made.read_bytes(), b"olean")

    def test_without_it_nothing_is_written_and_no_result_is_shared(self):
        self.one_of_each()
        self.world.run(*self.way)
        self.assertNotIn("modules", self.world.data())
        self.assertEqual(list(self.world.out.glob("*/modules")), [])
        ran = len(self.world.runs())
        self.world.run("--resume", "--write-modules", *self.way)
        self.assertGreaterEqual(len(self.world.runs()), ran + 3)
        ran = len(self.world.runs())
        self.world.run("--resume", "--write-modules", *self.way)
        self.assertEqual((len(self.world.runs()), self.world.data()["modules"]["written"]), (ran, 2))

    def test_a_part_that_only_one_side_has_is_a_difference(self):
        path = self.one("A", "equal")
        (self.world.mathlib / ".lake/build/lib/lean/Mathlib/A.ir").write_bytes(b"olean")
        self.world.run("--write-modules", *self.way)
        self.assertEqual([(o["file"], o["parts"]) for o in self.world.data()["modules"]["other"]], [(path, [".ir"])])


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

    def test_every_beginning_of_the_running_order_is_spread(self):
        order = ms.spread_order(list(range(100)))
        self.assertEqual(sorted(order), list(range(100)))
        for length in (3, 7, 10, 15, 40):
            begun = sorted(order[:length])
            gaps = [b - a for a, b in zip([-1, *begun], [*begun, 100])]
            self.assertLessEqual(max(gaps), 2 * 100 // length + 2, (length, begun))
            self.assertLess(abs(sum(begun) / length - 49.5), 15, (length, begun))
        self.assertEqual(ms.spread_order([]), [])

    def test_the_sample_is_made_again_the_same_and_read_back(self):
        files = [(f"Mathlib/{top}/F{i:02}.lean", 100 + 7 * i, i % 5 != 0)
                 for top in ("A", "B") for i in range(20)] + [("Mathlib/Tactic.lean", 900, False)]
        text = ms.sample_text(files, 4, 6)
        self.assertEqual(ms.sample_text(list(reversed(files)), 4, 6), text)
        sets, totals = ms.read_sample(text)
        self.assertEqual(totals, {"files": 41, "without-declarations": 9, "with-declarations": 32})
        self.assertEqual((len(sets["size"]), len(sets["folder"])), (4, 6))
        self.assertEqual({ms.top_folder(p) for p in sets["folder"]}, {"Mathlib/A", "Mathlib/B"})
        empty = {p for p, _, one in files if not one}
        self.assertFalse(empty & set(sets["size"] + sets["folder"]))
        size = sets["size"]
        self.assertEqual(ms.chosen(sets, "size"), ms.spread_order(size))
        self.assertNotEqual(ms.chosen(sets, "size"), size)
        both = ms.chosen(sets, "all")
        self.assertEqual(sorted(both), sorted(set(size + sets["folder"])))
        self.assertEqual(sorted(ms.chosen(sets, "size", spread=2)), sorted([size[1], size[3]]))
        self.assertEqual(ms.chosen(sets, "folder", limit=2), ms.spread_order(sets["folder"])[:2])

    def test_the_committed_sample(self):
        sets, totals = ms.read_sample(ms.SAMPLE.read_text(encoding="utf-8"))
        self.assertEqual((len(sets["size"]), len(sets["folder"])), (100, 300))
        self.assertEqual(totals["files"], totals["with-declarations"] + totals["without-declarations"])
        self.assertEqual(len(set(sets["size"])), 100)

    def test_the_committed_sample_of_physlib(self):
        text = (ms.SAMPLES / "physlib-sample.txt").read_text(encoding="utf-8")
        sets, totals = ms.read_sample(text)
        self.assertEqual((len(sets["size"]), len(sets["folder"])), (100, 100))
        self.assertEqual(totals["files"], totals["with-declarations"] + totals["without-declarations"])
        self.assertEqual({p.split("/")[0] for p in sets["size"] + sets["folder"]},
                         {"Physlib", "PhyslibAlpha", "QuantumInfo"})
        for name in ms.SETS:
            self.assertEqual(len(set(sets[name])), 100, name)

    def test_make_sample_from_the_command_line(self):
        world = World()
        self.addCleanup(world.tmp.cleanup)
        world.file("A/One", "equal")
        (world.mathlib / "Mathlib/All.lean").write_text("import Mathlib.A.One\n")
        with contextlib.redirect_stdout(io.StringIO()):
            self.assertEqual(ms.main(["--mathlib", str(world.mathlib), "--sample", str(world.sample),
                                      "--make-sample"]), 0)
        sets, totals = ms.read_sample(world.sample.read_text())
        self.assertEqual((sets["size"], totals["without-declarations"]), (["Mathlib/A/One.lean"], 1))


class Settings(unittest.TestCase):
    def setUp(self):
        self.world = World()
        self.addCleanup(self.world.tmp.cleanup)

    def test_the_lakefile_without_its_linters(self):
        self.assertEqual(ms.mathlib_options(self.world.mathlib),
                         ["pp.unicode.fun=true", "autoImplicit=false", "maxSynthPendingDepth=3"])
        self.assertEqual(ms.mathlib_options(self.world.folder), list(ms.OPTIONS))

    def test_the_commit_told_is_that_of_the_code(self):
        """The checkout's own, never that of one around an unpacked copy."""
        launcher = self.world.elab
        self.assertEqual(ms.commit_of(launcher), "unknown")
        git = ["git", "-c", "user.name=t", "-c", "user.email=t@t", "-C"]
        around, own = self.world.folder, launcher.parent.parent
        for folder, expected in ((around, "unknown"), (own, None)):
            subprocess.run([*git, folder, "init", "-q"], check=True)
            subprocess.run([*git, folder, "commit", "-q", "--allow-empty", "-m", "x"], check=True)
            head = subprocess.run([*git, folder, "rev-parse", "HEAD"], check=True, capture_output=True, text=True).stdout
            told = ms.commit_of(launcher)
            self.assertTrue(told == expected or not expected and head.startswith(told), (told, head))

    def test_mathlibs_commit_is_read_from_its_files(self):
        self.assertEqual(ms.checkout_commit(self.world.mathlib), "a" * 40)
        git = self.world.mathlib / ".git"
        (git / "HEAD").write_text("ref: refs/heads/main\n")
        (git / "packed-refs").write_text(f"{'b' * 40} refs/heads/main\n")
        self.assertEqual(ms.checkout_commit(self.world.mathlib), "b" * 40)
        (git / "refs/heads").mkdir(parents=True)
        (git / "refs/heads/main").write_text("c" * 40 + "\n")
        self.assertEqual(ms.checkout_commit(self.world.mathlib), "c" * 40)
        self.assertEqual(ms.checkout_commit(self.world.folder), "unknown")

    def test_the_code_version_holds_the_seeds_and_gforth(self):
        world, seeds = self.world, self.world.folder / "seeds"
        first = ms.code_version(world.elab, str(world.gforth), seeds)
        (seeds / "init.seed").write_bytes(b"other seed")
        second = ms.code_version(world.elab, str(world.gforth), seeds)
        script(world.gforth, "print('gforth 1.0.1')\n")
        third = ms.code_version(world.elab, str(world.gforth), seeds)
        self.assertEqual(len({first, second, third}), 3)

    def test_a_program_that_was_rebuilt_has_another_identity(self):
        first = ms.identity(self.world.gforth)
        os.utime(self.world.gforth, ns=(1, 1))
        self.assertNotEqual(ms.identity(self.world.gforth), first)

    def test_nothing_is_written_below_the_tools_folder(self):
        self.world.listed([self.world.file("A", "equal")])
        status, said = self.world.run("--out", str(self.world.folder / ".tools/results"))
        self.assertEqual(status, 3, said)
        self.assertFalse((self.world.folder / ".tools").exists())

    def test_a_folder_without_mathlib_and_a_missing_sample(self):
        with contextlib.redirect_stderr(io.StringIO()):
            self.assertEqual(self.world.run()[0], 3)
            self.assertEqual(ms.main(["--mathlib", str(self.world.folder), "--make-sample"]), 3)
            with self.assertRaises(SystemExit) as stop:
                ms.main(["--mathlib", str(self.world.mathlib)])
        self.assertEqual(stop.exception.code, 2)


def given(args, option):
    """The values of each `option` in an argument list."""
    return [args[i + 1] for i, word in enumerate(args[:-1]) if word == option]


class Library(Surveyed):
    """--library: another library beside Mathlib, which it imports; one code path."""
    def setUp(self):
        super().setUp()
        self.world.library()

    def two_files(self, kind="equal"):
        paths = [self.world.file("A/One", kind, root="Toy"),
                 self.world.file("B/Two", "equal", root="ToyAlpha")]
        self.world.listed(paths)
        return paths

    def test_it_runs_from_the_library_with_each_roots_options_and_both_on_the_path(self):
        paths = self.two_files()
        status, said = self.world.run()
        self.assertEqual((status, self.world.data()["verdicts"]["equal"]["files"]), (0, 2), said)
        lean_lib = str(self.world.folder / "toolchains/pinned/lib/lean")
        imports = [str(self.world.toy / ".lake/build/lib/lean"), str(self.world.mathlib / ".lake/build/lib/lean"),
                   str(self.world.mathlib / ".lake/packages/aux/.lake/build/lib/lean")]
        lean_path = os.pathsep.join([lean_lib, *imports])
        for program in ("elab", "lean"):
            for path, root in zip(paths, TOY_OPTIONS):
                ran = self.world.commands(program)[path]
                self.assertEqual((ran["cwd"], given(ran["args"], "-D")), (str(self.world.toy), TOY_OPTIONS[root]))
        ran = self.world.commands("elab")[paths[0]]
        self.assertEqual(given(ran["args"], "--lean-path"), [lean_path])
        self.assertEqual(given(ran["args"], "--compare"),
                         [str(self.world.toy / ".lake/build/lib/lean/Toy/A/One.olean")])
        self.assertEqual(self.world.commands("lean")[paths[0]]["path"], lean_path)

    def test_every_file_takes_a_root_file_with_the_options_of_its_library(self):
        inside = self.two_files()
        roots = []
        for root, path in zip(TOY_OPTIONS, inside):
            (self.world.toy / f"{root}.lean").write_text(
                f"-- fake: equal\nimport {path[:-len('.lean')].replace('/', '.')}\n", encoding="utf-8")
            (self.world.toy / f".lake/build/lib/lean/{root}.olean").write_bytes(b"olean")
            roots.append(f"{root}.lean")
        for way in ((), ("--resume",)):
            status, said = self.world.run("--every", *way)
            self.assertEqual((status, self.world.data()["verdicts"]["equal"]["files"]), (0, 4), said)
        for program in ("elab", "lean"):
            ran = self.world.commands(program)
            self.assertEqual([given(ran[path]["args"], "-D") for path in roots], list(TOY_OPTIONS.values()))

    def test_the_record_and_the_report_name_both_libraries(self):
        paths = self.two_files()
        said = self.world.run()[1]
        depends = self.world.record(paths[1])["depends"]
        library = {"name": "Toy", "commit": "b" * 40, "toolchain": PIN.strip(), "mathlibToolchain": PIN.strip()}
        self.assertEqual((depends["mathlib"], depends["library"], depends["options"]),
                         ("a" * 40, library, TOY_OPTIONS["ToyAlpha"]))
        data = self.world.data()
        self.assertEqual((data["library"], data["mathlibCommit"], data["options"]),
                         (library, "a" * 40, TOY_OPTIONS))
        text = self.world.text()
        self.assertIn(f"Toy bbbbbbbbbbbb, Mathlib aaaaaaaaaaaa, options Toy: warn.sorry=false "
                      f"weak.says.verify=true; ToyAlpha: warn.sorry=true\n", text)
        self.assertTrue(text.startswith("Toy survey: LeanForth "), text)
        self.assertIn("\nToy's files: 10; without any declaration", text)
        self.assertIn("\nnot run: the rest of the sample and of Toy; Toy's linter options\n", text)
        self.assertNotIn("Mathlib's", said)

    def test_options_that_all_roots_share_are_said_once(self):
        self.two_files()
        same = TOY_LAKEFILE.replace('["-Dwarn.sorry=true", "-Dweak.linter.x=true", "-Dlinter.y=false"]',
                                    '["-Dwarn.sorry=false", "-Dweak.says.verify=true"]')
        (self.world.toy / "lakefile.toml").write_text(same)
        self.world.run()
        self.assertEqual(self.world.data()["options"], TOY_OPTIONS["Toy"])
        self.assertIn(", options warn.sorry=false weak.says.verify=true\n", self.world.text())

    def test_the_packages_options_come_before_each_roots(self):
        paths = self.two_files()
        lakefile = TOY_LAKEFILE.replace('name = "Toy"\n', 'name = "Toy"\nmoreLeanArgs = ["-Dp.q=1"]\n', 1)
        (self.world.toy / "lakefile.toml").write_text(lakefile)
        self.world.run()
        self.assertEqual(given(self.world.commands("elab")[paths[1]]["args"], "-D"), ["p.q=1", "warn.sorry=true"])

    def test_a_changed_import_or_library_is_never_resumed_over(self):
        paths = self.two_files()
        self.world.run()
        changes = ((self.world.mathlib / ".git/HEAD", "d" * 40), (self.world.toy / ".git/HEAD", "c" * 40))
        for n, (head, commit) in enumerate(changes):
            head.write_text(commit + "\n")
            self.world.run("--report-only")
            self.assertEqual(sorted(self.world.data()["notRun"][ms.OUT_OF_DATE]), paths, head)
            self.world.run("--resume")
            for suffix in ("", ".lean"):
                self.assertEqual(len(self.world.runs(suffix)), 2 * (n + 2), (head, suffix))

    def test_an_option_of_one_root_outdates_that_roots_results(self):
        paths = self.two_files()
        self.world.run()
        (self.world.toy / "lakefile.toml").write_text(TOY_LAKEFILE.replace("-Dwarn.sorry=true", "-Dwarn.sorry=1"))
        self.world.run("--report-only")
        self.assertEqual(self.world.data()["notRun"], {ms.OUT_OF_DATE: [paths[1]]})

    def test_a_commit_that_moves_during_the_survey_stops_it(self):
        for kind, name in (("moves-mathlib", "Toy"), ("moves-imports", "Mathlib")):
            path = self.world.file(f"A/{name}", kind, root="Toy")
            self.world.listed([path])
            status, said = self.world.run("--jobs", "1")
            self.assertEqual((status, self.world.record(path)), (3, None), said)
            self.assertIn(f"the survey stopped: {name}'s commit changed during it", said)

    def test_what_is_not_a_built_library_of_the_pinned_lean_is_refused(self):
        toy, mathlib = self.world.toy, self.world.mathlib
        self.two_files()
        def lakefile(old, new):
            return "lakefile.toml", TOY_LAKEFILE.replace(old, new, 1)
        wrong = {
            "no lakefile.toml in": [("lakefile.toml", None)],
            "(a lakefile.lean is not read)": [("lakefile.toml", None), ("lakefile.lean", "package toy")],
            "lakefile.toml: ": [("lakefile.toml", "name = \n")],
            "has no name of letters": [lakefile('name = "Toy"', 'name = "../Toy"')],
            "has no lean_lib": [("lakefile.toml", 'name = "Toy"\n')],
            "a lean_lib has no name of letters": [lakefile('name = "ToyAlpha"', 'x = 1')],
            "is Mathlib itself": [lakefile('name = "Toy"', 'name = "Mathlib"')],
            "not read by the survey: leanOptions": [lakefile('name = "Toy"', 'name = "Toy"\nleanOptions = []')],
            "not read by the survey: srcDir": [lakefile('name = "ToyAlpha"', 'name = "ToyAlpha"\nsrcDir = "x"')],
            "not read by the survey: -j4": [lakefile("-Dwarn.sorry=true", "-j4")],
            "not read by the survey: -D": [lakefile("-Dwarn.sorry=true", "-D")],
            "no source folder for ToyBeta": [lakefile('name = "ToyAlpha"', 'name = "ToyBeta"')],
            "toy is of leanprover/lean4:v4.34.0, not the pinned": [("lean-toolchain", "leanprover/lean4:v4.34.0\n")],
            "toy is of no stated Lean": [("lean-toolchain", None)],
        }
        kept = {name: (toy / name).read_text() for name in ("lakefile.toml", "lean-toolchain")}
        for text, edits in wrong.items():
            for name, content in edits:
                (toy / name).unlink() if content is None else (toy / name).write_text(content)
            for more in ((), ("--make-sample",)):
                status, said = self.world.run(*more)
                self.assertEqual(status, 3, (text, said))
                self.assertIn(text, said)
            (toy / "lakefile.lean").unlink(missing_ok=True)
            for name, content in kept.items():
                (toy / name).write_text(content)
        (mathlib / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n")
        status, said = self.world.run()
        self.assertEqual(status, 3, said)
        self.assertIn("mathlib is of leanprover/lean4:v4.36.0, not the pinned", said)
        (mathlib / "lean-toolchain").write_text(PIN)
        for tree in (toy, mathlib):
            (tree / ".lake/build/lib/lean").rename(tree / ".lake/build/lib/unbuilt")
            status, said = self.world.run()
            self.assertEqual(status, 3, said)
            self.assertIn(f"{tree.name} is not built (no .lake/build/lib/lean)", said)
            (tree / ".lake/build/lib/unbuilt").rename(tree / ".lake/build/lib/lean")
        self.assertEqual(self.world.runs(), [])
        self.assertFalse(self.world.out.exists())

    def test_the_librarys_sample_is_of_all_its_roots_beside_mathlibs(self):
        world = self.world
        for root in TOY_OPTIONS:
            for n in range(3):
                world.file(f"A/F{n}", "equal", root=root, olean=False)
        (world.toy / "Toy/All.lean").write_text("import Toy.A.F0\n")
        (world.toy / "scripts").mkdir()
        (world.toy / "scripts/Tool.lean").write_text("def main : IO Unit := pure ()\n")
        argv = ["--library", str(world.toy), "--mathlib", str(world.mathlib), "--make-sample"]
        with mock.patch.object(ms, "SAMPLES", world.folder), contextlib.redirect_stdout(io.StringIO()):
            self.assertEqual(ms.main(argv), 0)
        text = (world.folder / "toy-sample.txt").read_text()
        sets, totals = ms.read_sample(text)
        self.assertEqual(totals, {"files": 7, "without-declarations": 1, "with-declarations": 6})
        self.assertEqual((len(sets["size"]), len(sets["folder"])), (6, 6))
        self.assertEqual({ms.top_folder(p) for p in sets["folder"]}, {"Toy/A", "ToyAlpha/A"})
        self.assertIn("shared between Toy's top folders", text)

    def test_the_folder_set_of_a_librarys_sample_has_a_hundred_files(self):
        world = self.world
        for n in range(130):
            world.file(f"A/F{n:03}", "equal", root="Toy", olean=False)
        with contextlib.redirect_stdout(io.StringIO()):
            self.assertEqual(ms.main(world.argv("--make-sample")), 0)
        sets, _ = ms.read_sample(world.sample.read_text())
        self.assertEqual((len(sets["size"]), len(sets["folder"])), (100, 100))


class Published(Surveyed):
    """A file that differs from the published module file is run again beside a fresh run's."""
    PATH = "Mathlib/A.lean"

    def one(self, kind, *more, text=""):
        path = self.world.file("A", kind)
        with open(self.world.mathlib / path, "a", encoding="utf-8") as file:
            file.write(text)
        self.world.listed([path])
        status, said = self.world.run(*more)
        self.assertEqual(status, 0, said)
        data = self.world.data()
        return {v: s["files"] for v, s in data["verdicts"].items() if s["files"]}, data

    def test_equal_to_the_fresh_run_is_a_class_of_its_own(self):
        verdicts, data = self.one("published")
        self.assertEqual(verdicts, {"published-differs": 1})
        self.assertEqual(data["perSet"]["size"]["equal"]["files"], 0)
        self.assertEqual([(c["kind"], c["name"]) for c in data["causes"]], [("published build differs", "different")])
        self.assertEqual(data["freshRuns"], {self.PATH: "equal to it; the published build differs (different)"})
        text = self.world.text()
        self.assertIn("equal to Lean's: 0 (", text)
        self.assertIn("equal to a fresh run of pinned Lean, the published build differs: 1 (", text)
        self.assertIn(f"run again beside a fresh run of pinned Lean: 1\n    {self.PATH}: equal to it", text)
        fresh = self.world.commands("fresh")[self.PATH]
        made = given(fresh["args"], "-o")[0]
        self.assertTrue(made.startswith(str(self.world.out)) and "/fresh/" in made and made.endswith("/A.olean"))
        self.assertEqual(given(fresh["args"], "-D"), given(self.world.commands("lean")[self.PATH]["args"], "-D"))
        self.assertEqual(given(self.world.commands("elab")[self.PATH]["args"], "--compare"), [made])
        self.assertEqual(self.world.record(self.PATH)["status"], 7, "the first run's record stays")

    def test_a_difference_from_the_fresh_run_too_stays(self):
        verdicts, data = self.one("differ")
        self.assertEqual(verdicts, {"differs": 1})
        self.assertEqual(data["freshRuns"][self.PATH],
                         "not equal to it either (differs: constants-differ: different+onlyHere)")

    def test_other_messages_beside_the_fresh_run_are_leans_difference(self):
        verdicts, data = self.one("published-warns")
        self.assertEqual(verdicts, {"lean-differs": 1})
        self.assertIn("its constants, other messages", data["freshRuns"][self.PATH])

    def test_a_fresh_run_that_stops_or_that_lean_cannot_make_leaves_it_differing(self):
        verdicts, data = self.one("published-stops")
        self.assertEqual(verdicts, {"differs": 1})
        self.assertIn("not equal to it either (stopped: panic:", data["freshRuns"][self.PATH])
        verdicts, data = self.one("published", text="-- fresh: fails\n")
        self.assertEqual(verdicts, {"differs": 1})
        self.assertIn("no fresh run of pinned Lean: it ended with status 1 and wrote no module file",
                      data["freshRuns"][self.PATH])
        self.assertEqual(len(self.world.runs()), 3, "no run of elab without a fresh module file")

    def test_resume_keeps_the_fresh_run_and_report_only_runs_nothing(self):
        self.one("published")
        runs = lambda: (len(self.world.runs()), len(self.world.runs(".fresh")))
        self.assertEqual(runs(), (2, 1))
        for more in (("--resume",), ("--report-only",)):
            status, said = self.world.run(*more)
            self.assertEqual((status, runs(), self.world.data()["verdicts"]["published-differs"]["files"]),
                             (0, (2, 1), 1), (more, said))
        self.world.run()
        self.assertEqual(runs(), (4, 2))

    def test_resume_makes_a_fresh_run_that_is_missing(self):
        self.one("published")
        for record in self.world.out.glob("*/fresh/*.json"):
            record.unlink()
        self.assertEqual(self.world.run("--report-only")[0], 0)
        self.assertEqual(self.world.data()["freshRuns"][self.PATH], "not compared with a fresh run of pinned Lean")
        self.assertEqual(self.world.run("--resume")[0], 0)
        self.assertEqual((len(self.world.runs()), self.world.data()["verdicts"]["published-differs"]["files"]),
                         (3, 1))


class Unchanged(Surveyed):
    """Without --library, Mathlib's records, keys and report text are those of before it."""
    def test_mathlib_alone_keeps_its_record_its_keys_and_its_report(self):
        path = self.one("A", "equal")
        self.world.run()
        depends = self.world.record(path)["depends"]
        self.assertNotIn("library", depends)
        stored = json.loads((self.world.out / "lean" / f"{ms.slug(path)}.json").read_text())
        key = [depends[k] for k in ("options", "source", "mathlib", "olean", "lean")]
        self.assertEqual(stored["key"], ms.digest([json.dumps(key)]))
        self.assertNotIn("library", self.world.data())
        text = self.world.text()
        self.assertTrue(text.startswith("Mathlib survey: LeanForth "), text)
        self.assertIn("), Mathlib aaaaaaaaaaaa, options pp.unicode.fun=true autoImplicit=false "
                      "maxSynthPendingDepth=3\nMathlib's files: 10;", text)
        self.assertIn("\nnot run: the rest of the sample and of Mathlib; Mathlib's linter options\n", text)


class Verdicts(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.world = World()
        cls.paths = [cls.world.file(f"Cases/{n}", kind, lean) for n, (kind, lean, _, _) in CASES.items()]
        cls.paths.append(cls.world.file("Cases/Unbuilt", "equal", olean=False))
        cls.world.listed(cls.paths, total=102)
        cls.status, cls.said = cls.world.run("--jobs", "4")

    @classmethod
    def tearDownClass(cls):
        cls.world.tmp.cleanup()

    def test_every_ending_has_its_verdict_and_cause(self):
        self.assertEqual(self.status, 0, self.said)
        survey = ms.Survey(self.arguments())
        for name, (_, _, verdict, why) in CASES.items():
            found = survey.judge(self.world.record(f"Mathlib/Cases/{name}.lean"))
            said = found["cause"] and (found["cause"]["kind"], found["cause"]["name"])
            self.assertEqual((found["verdict"], said), (verdict, why), (name, found))

    def arguments(self):
        args = ms.arguments(self.world.argv())
        args.lean_checked = str(self.world.lean)
        return args

    def test_a_record_holds_what_was_run_not_the_verdict(self):
        record = self.world.record("Mathlib/Cases/Equal.lean")
        self.assertEqual(sorted(record), sorted(["file", "depends", "commit", "limits", "status", "limit",
                                                 "cpu", "wall", "peakMB", "lean"]))
        self.assertEqual(sorted(record["depends"]),
                         sorted(["code", "options", "source", "mathlib", "olean", "lean", "gforth"]))

    def test_the_shares_leave_out_the_machine_and_what_was_not_run(self):
        data = self.world.data()
        counted = len(CASES) - COUNT["machine"]
        self.assertEqual((data["format"], data["version"]), (ms.FORMAT, ms.FORMAT_VERSION))
        self.assertEqual({v: s["files"] for v, s in data["verdicts"].items()}, {v: COUNT[v] for v in ms.COUNTED})
        self.assertEqual({s["of"] for s in data["verdicts"].values()}, {counted})
        self.assertEqual((data["counted"], len(data["machine"])), (counted, COUNT["machine"]))
        self.assertEqual(data["notRun"], {ms.NO_MODULE: ["Mathlib/Cases/Unbuilt.lean"]})
        self.assertNotIn("Mathlib/Cases/Unbuilt.lean", self.world.runs())
        self.assertEqual(data["perSet"]["size"]["counted"], counted)
        self.assertEqual(data["perSet"]["size"]["equal"]["of"], counted)
        equal = data["verdicts"]["equal"]["files"]
        low = data["equalWithMachineAsNot"]
        self.assertEqual((low["files"], low["of"]), (equal, counted + COUNT["machine"]))
        self.assertIn(f"left out of these shares as machine: {COUNT['machine']}; with those counted as not equal, "
                      f"equal: {equal} of {low['of']} = {round(100 * equal / low['of'])} %", self.said)
        self.assertIn("  Mathlib/Cases/Killed.lean: signal 9, not sent by the survey", self.said)
        self.assertNotIn("machine", {c["kind"] for c in data["causes"]})
        self.assertIn(f"failed by the machine or without pinned Lean, in no share: {COUNT['machine']}", self.said)
        self.assertIn("not run: no built module file: 1", self.said)
        self.assertEqual(data["equalNotProved"], ["Mathlib/Cases/NotProved.lean"])

    def test_leans_answer_is_taken_with_the_options_and_kept(self):
        self.assertEqual(sorted(self.world.runs(".lean")), sorted(self.paths[:-1]))
        record = self.world.record("Mathlib/Cases/Warning.lean")
        self.assertEqual((record["lean"]["status"], record["lean"]["messages"][0][5]), (0, "unused variable 'x'"))

    def test_the_times_and_an_estimate_withheld_for_the_failures(self):
        data = self.world.data()
        self.assertEqual(data["parts"]["seeds"]["cpu"]["median"], 1.0)
        self.assertEqual(data["parts"]["all"]["wall"]["median"], 6.0)
        self.assertLessEqual(len(data["slowest"]), 10)
        self.assertIn("an interval of about 95 %", self.world.text())
        self.assertIn("withheld", data["estimate"][0])   # the machine's failures leave the set incomplete
        self.assertIn("no-code: Lean.Foo.bar", self.world.text())
        self.assertIn("set size: no estimate", self.world.text())


class Numbers(unittest.TestCase):
    def record(self, name, cpu, verdict="equal", kind=None):
        return {"file": name, "cpu": cpu, "wall": 10 * cpu, "verdict": verdict,
                "cause": ms.cause(kind, "x", name) if kind else None}

    def test_the_intervals(self):
        self.assertEqual(ms.share(7, 10), {"files": 7, "of": 10, "low": 40, "high": 89})
        self.assertEqual(ms.share(70, 100), {"files": 70, "of": 100, "low": 60, "high": 78})
        self.assertEqual(ms.share(0, 0)["low"], None)
        mean, low, high = ms.mean_interval([1.0, 2.0, 3.0])
        self.assertEqual((mean, round(low, 2), round(high, 2)), (2.0, 0.0, 4.48))
        self.assertEqual(ms.mean_interval([5.0]), (5.0, None, None))
        # 100 values, 99 degrees of freedom: Student's t is 1.984, not the normal 1.96
        self.assertEqual(round(ms.mean_interval([0.0, 2.0] * 50)[2], 4), 1.1994)

    def test_the_estimate_is_of_processor_time_over_a_complete_set_only(self):
        records = [self.record("a", 36.0), self.record("b", 108.0, "stopped")]
        totals = {"with-declarations": 100}
        [found] = ms.estimate(records, {"size": ["a", "b"]}, totals)
        self.assertEqual((found["meanCpuSeconds"][0], found["cpuHours"][0], found["meanOfTheEqual"]),
                         (72.0, 2.0, 36.0))
        self.assertEqual(found["cpuHours"][1], 0.0)
        self.assertGreater(found["cpuHours"][2], 2.0)
        [cut] = ms.estimate(records, {"size": ["a", "b", "c"]}, totals)
        self.assertEqual(cut, {"set": "size", "withheld": "2 of its 3 files have a result"})
        [whole] = ms.estimate(records, {"size": ["a", "b", "c"]}, totals, no_module=["c"])
        self.assertEqual(whole["files"], 2)

    def test_the_most_frequent_cause_first_with_the_cheapest_example(self):
        records = [self.record("a", 1, kind="died"), self.record("b", 5, kind="rejected"),
                   self.record("c", 2, kind="rejected")]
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

    def test_a_run_cut_short_has_the_cause_that_its_summary_names(self):
        def cause_of(status, why, stderr=""):
            lines = [{"declaration": "w", "verdict": "rejected", "reason": "wrong"},
                     {"comparedWith": "A.olean", "notCompared": "the run stopped early"},
                     {"format": ms.REPORT_FORMAT, "status": status, "refused": 1, "stopped": why}]
            found = ms.classify(status, None, "\n" + "\n".join(map(json.dumps, lines)), stderr,
                                {"status": 0, "messages": []})
            self.assertEqual(found["verdict"], "stopped")
            return found["cause"]["kind"], found["cause"]["name"]
        self.assertEqual(cause_of(2, "the file ended the process itself"),
                         ("not-supported", "the file ended the process itself"))
        self.assertEqual(cause_of(2, "... needs the runtime word 'fma', which ...",
                                  "runtime word not yet written: fma"), ("no-code", "fma"))
        self.assertEqual(cause_of(2, "... tasks wait and no task is left to run that could end a wait ...")[0], "deadlock")
        self.assertEqual(cause_of(5, "uncaught exception: bad; nothing of ...."), ("exception", "bad"))

    def test_lean_without_an_answer(self):
        summary = {"format": ms.REPORT_FORMAT, "status": 1, "refused": 0, "leanErrors": True}
        out = json.dumps(summary)
        found = ms.classify(1, None, out, "", {"missing": "why"})
        self.assertEqual((found["verdict"], found["cause"]["name"]),
                         ("machine", "no answer of pinned Lean's: why"))


class Stale(Surveyed):
    """A stored result counts only while all it depends on is the same."""
    def stored(self, *more):
        path = self.one("A", "equal")
        self.world.run(*more)
        self.assertEqual(self.judged(path)[0], "equal")
        return path

    def test_an_output_that_trusted_its_imports_is_never_equal(self):
        path = self.stored()
        output = next(self.world.out.glob(f"*/logs/{ms.slug(path)}.out"))
        full = output.read_text()
        for said, judged, counted in (("true", "trusted", 0), ("false", "equal", 1)):
            output.write_text(full.replace('"version": "0.1",', f'"version": "0.1", "importsTrusted": {said},'))
            self.assertNotEqual(output.read_text(), full)
            self.world.run("--report-only")
            data = self.world.data()
            self.assertEqual((data["counted"], data["verdicts"]["equal"]["files"]), (counted, counted), judged)
            self.assertEqual(data["equalWithMachineAsNot"]["of"], counted)
            self.assertEqual(data["notRun"], {} if counted else {ms.TRUSTED: [path]})
        output.write_text(full.replace('"version": "0.1",', '"version": "0.1", "importsTrusted": true,'))
        self.world.run("--resume")
        self.assertEqual((self.world.runs().count(path), self.judged(path)[0]), (2, "equal"))

    def out_of_date(self):
        self.world.run("--report-only")
        data = self.world.data()
        self.assertEqual(data["counted"], 0, data)
        self.assertEqual(list(data["notRun"]), [ms.OUT_OF_DATE])

    def test_a_changed_source(self):
        path = self.stored()
        self.world.file("A", "differ", olean=False)   # the source alone: the module file stays
        self.out_of_date()
        self.world.run("--resume")
        # (the third run: the new source differs, so it runs beside a fresh module file too)
        self.assertEqual((self.world.runs().count(path), self.judged(path)[0]), (3, "differs"))
        self.assertEqual(self.world.runs(".lean").count(path), 2, "Lean's answer for the old source")

    def test_changed_options(self):
        path = self.stored()
        (self.world.mathlib / "lakefile.lean").write_text(LAKEFILE.replace(".ofNat 3", ".ofNat 4"))
        self.out_of_date()
        self.world.run("--resume")
        self.assertEqual((self.world.runs().count(path), self.world.runs(".lean").count(path)), (2, 2))

    def test_another_mathlib_commit(self):
        path = self.stored()
        (self.world.mathlib / ".git/HEAD").write_text("d" * 40 + "\n")
        self.out_of_date()
        self.world.run("--resume")
        self.assertEqual(self.world.runs(".lean").count(path), 2, "Lean's answer of the old commit")

    def test_a_mathlib_commit_that_moves_during_the_survey_stops_it(self):
        paths = [self.world.file("A", "equal"), self.world.file("B", "moves-mathlib"),
                 self.world.file("C", "equal")]
        self.world.listed(paths)
        status, said = self.world.run("--jobs", "1")
        self.assertEqual(status, 3, said)
        self.assertIn("the survey stopped: Mathlib's commit changed during it", said)
        self.assertEqual((self.world.runs(), self.world.record(paths[1])), ([paths[1]], None))

    def test_a_rebuilt_module_file(self):
        path = self.stored()
        self.world.build("A", b"other olean")
        self.out_of_date()
        self.world.run("--resume")
        self.assertEqual(self.world.runs().count(path), 2)

    def test_another_gforth_or_lean_with_the_same_version_text(self):
        self.stored()
        os.utime(self.world.gforth, ns=(1, 1))
        self.out_of_date()
        os.utime(self.world.lean, ns=(1, 1))
        self.out_of_date()

    def test_other_seeds_and_other_code(self):
        self.stored()
        (self.world.folder / "seeds/init.seed").write_bytes(b"other")
        self.out_of_date()
        with self.world.elab.open("a") as out:
            out.write("# changed\n")
        self.out_of_date()

    def test_a_refused_rerun_is_not_filled_from_the_older_result(self):
        for more in ((), ("--resume", "--time", "1801")):
            path = self.stored()
            self.world.file("A", "refused-start")
            status, said = self.world.run(*more)
            data = self.world.data()
            self.assertEqual((status, data["counted"]), (0, 0), said)
            self.assertEqual(data["notRun"], {ms.NO_RESULT: [path]})

    def test_without_resume_a_survey_that_is_cut_counts_no_older_result(self):
        self.stored()
        with mock.patch.object(ms.Survey, "run_file", lambda self, path: None):
            self.world.run()
        self.assertEqual(self.world.data()["counted"], 0)

    def test_code_that_changes_during_the_survey_stops_it(self):
        paths = [self.world.file("A", "equal"), self.world.file("B", "edits-the-code"),
                 self.world.file("C", "equal")]
        self.world.listed(paths)
        self.assertEqual(ms.spread_order(paths)[0], paths[1])
        status, said = self.world.run("--jobs", "1")
        self.assertEqual(status, 3, said)
        self.assertIn("LeanForth's code changed during the survey", said)
        self.assertEqual(self.world.runs(), [paths[1]])
        self.assertIsNone(self.world.record(paths[1]))

    def test_a_module_file_that_changes_during_its_run_is_no_result(self):
        path = self.one("A", "edits-the-module")
        status, said = self.world.run()
        self.assertEqual((status, self.world.record(path)), (0, None), said)

    def test_resume_keeps_what_still_holds_and_report_only_runs_nothing(self):
        self.stored()
        self.world.run("--resume")
        self.assertEqual((len(self.world.runs()), len(self.world.runs(".lean"))), (1, 1))
        self.world.run()
        self.assertEqual((len(self.world.runs()), len(self.world.runs(".lean"))), (2, 1), "Lean's answer is kept")
        status, said = self.world.run("--report-only")
        self.assertEqual((status, len(self.world.runs())), (0, 2))
        self.assertIn("results: 1 of the 1 files chosen", said)

    def test_no_module_file_is_not_run_and_runs_once_built(self):
        path = self.one("A", "equal", olean=False)
        self.world.run()
        self.assertEqual((self.judged(path)[:2], self.world.runs()), (("not run", ms.NO_MODULE), []))
        self.world.build("A")
        self.world.run("--resume")
        self.assertEqual(self.judged(path)[0], "equal")


class Failures(Surveyed):
    def test_a_machine_or_unclear_failure_is_run_again_by_resume(self):
        for n, (kind, verdict) in enumerate((("oom-killed", "machine"), ("killed", "machine"),
                                             ("no-memory", "stopped"), ("no-space", "stopped"))):
            path = self.one(f"M{n}", kind)
            self.world.run()
            self.assertEqual(self.judged(path)[0], verdict, kind)
            self.world.run("--resume")
            self.assertEqual(self.world.runs().count(path), 2, kind)

    def test_a_lean_run_that_gave_no_answer_is_said_and_tried_again(self):
        for n, lean_run in enumerate(("kill", "enomem")):
            path = self.one(f"L{n}", "equal", lean_run=lean_run)
            status, said = self.world.run()
            self.assertEqual(status, 0)
            self.assertEqual(self.judged(path)[0], "machine", said)
            self.assertIn("no answer for 1", said)
            self.assertFalse((self.world.out / "lean" / f"{ms.slug(path)}.json").exists())
            self.world.run("--resume")
            self.assertEqual(self.world.runs(".lean").count(path), 2)

    def test_a_ulimit_that_fails_is_the_machines_for_both_runs(self):
        path = self.one("A", "equal")
        soft = resource.getrlimit(resource.RLIMIT_NPROC)[0]
        limit = 100000 if soft == resource.RLIM_INFINITY else soft
        done = subprocess.run(      # a hard limit below the one the survey asks for
            [sys.executable, str(ROOT / "scripts/mathlib-survey.py"), *self.world.argv("--nproc", str(limit))],
            env=dict(os.environ, FAKE_LOG=str(self.world.log)), capture_output=True, text=True, timeout=60,
            preexec_fn=lambda: resource.setrlimit(resource.RLIMIT_NPROC, (limit - 1, limit - 1)))
        self.assertEqual(done.returncode, 0, done.stdout + done.stderr)
        verdict, kind, name = self.judged(path)
        self.assertEqual((verdict, kind), ("machine", "machine"), done.stdout)
        self.assertIn("ulimit", name)
        self.assertEqual(self.world.runs(), [])
        self.assertFalse((self.world.out / "lean" / f"{ms.slug(path)}.json").exists())

    def test_an_own_cause_is_kept_without_leans_answer_but_run_again(self):
        path = self.one("A", "fuel", lean_run="kill")
        self.world.run()
        self.assertEqual(self.judged(path), ("stopped", "limit", "kernel fuel"))
        self.world.run("--resume")
        self.assertEqual(self.world.runs().count(path), 2)

    def test_a_failure_of_the_script_on_one_file_ends_no_survey(self):
        paths = [self.world.file("A", "odd-group"), self.world.file("B", "equal"), "Mathlib/Gone.lean"]
        self.world.listed(paths)
        status, said = self.world.run("--jobs", "1")
        self.assertEqual(status, 1, said)
        data = self.world.data()
        self.assertEqual((data["counted"], sorted(data["scriptFailures"])), (1, ["Mathlib/A.lean", "Mathlib/Gone.lean"]))
        self.assertIn("the survey itself failed on Mathlib/Gone.lean", said)

    def test_a_process_name_that_is_no_text(self):
        stat = self.world.folder / "proc/12/stat"
        stat.parent.mkdir(parents=True)
        fields = ["S", "1", "77"] + ["0"] * 8 + ["100", "0", "0", "0"] + ["0"] * 6 + ["5"]
        stat.write_bytes(b"12 (bad \xc3) " + " ".join(fields).encode())
        (self.world.folder / "proc/13").mkdir()
        (self.world.folder / "proc/13/stat").write_bytes(b"13 garbled")
        mb, seconds = br.usage_of(77, self.world.folder / "proc")
        self.assertAlmostEqual(mb, 5 * os.sysconf("SC_PAGE_SIZE") / 1e6)
        self.assertAlmostEqual(seconds, 100 / os.sysconf("SC_CLK_TCK"))


class Limits(Surveyed):
    def cause(self, path, *more):
        self.world.run(*more)
        return self.judged(path)

    def test_the_processor_time_limit_counts_the_runs_children(self):
        path = self.one("Busy", "busy")
        self.assertEqual(self.cause(path, "--time", "1", "--wall", "60"), ("stopped", "limit", "cpu"))
        self.assertGreater(self.world.record(path)["cpu"], 1)

    def test_waiting_is_not_processor_time_and_a_run_that_only_waited_is_unclear(self):
        path = self.one("Slow", "slow")
        self.assertEqual(self.cause(path, "--time", "1", "--wall", "2"),
                         ("stopped", "unclear", "the wall-time guard ended a run that used little processor time"))
        self.assertTrue(self.world.child_is_gone())
        self.world.run("--time", "1", "--wall", "2", "--resume")
        self.assertEqual(self.world.runs().count(path), 2)
        self.assertEqual(ms.arguments(self.world.argv("--time", "7")).wall, 35)
        # the same record with processor time used: the guard ended a working run, the machine's
        args = ms.arguments(self.world.argv())
        args.lean_checked = str(self.world.lean)
        survey, record = ms.Survey(args), self.world.record(path)
        for cpu, kind in ((0.09, "unclear"), (0.11, "machine")):
            found = survey.judge({**record, "cpu": cpu * record["wall"]})
            self.assertEqual(found["cause"]["kind"], kind, cpu)

    def test_the_memory_limit_counts_the_runs_children(self):
        path = self.one("Big", "memory")
        self.assertEqual(self.cause(path, "--memory", "200"), ("stopped", "limit", "memory"))
        self.assertGreater(self.world.record(path)["peakMB"], 200)
        self.assertEqual(self.world.data()["limits"], [{"cpu": 1800, "memory": 200, "wall": 9000}])
        self.world.run("--report-only", "--memory", "9999")
        self.assertIn("limits of these runs: 1800 CPU s, 200 MB, 9000 s wall", self.world.text())
        self.world.run("--resume", "--memory", "200", "--time", "999999", "--wall", "600")
        self.assertEqual(self.world.runs().count(path), 1, "no larger memory limit, no new run")
        self.world.run("--resume", "--memory", "10000", "--wall", "3")
        self.assertEqual(self.world.runs().count(path), 2)

    def test_what_a_run_leaves_behind_is_ended(self):
        path = self.one("Left", "leftover")
        self.assertEqual(self.cause(path)[0], "equal")
        self.assertTrue(self.world.child_is_gone())

    def test_an_interrupted_survey_leaves_nothing_running_and_stores_no_result(self):
        path = self.one("Slow", "slow")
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
        self.assertTrue(self.world.child_is_gone())

    def test_a_refused_start_is_no_result_and_is_tried_again(self):
        path = self.one("Refused", "refused-start")
        status, said = self.world.run()
        self.assertEqual((status, self.world.record(path)), (0, None))
        self.assertIn(ms.NEVER, said)
        with mock.patch.object(ms.parallel_runs, "START_PAUSE", 0.05):
            self.world.run(wait="1")
        self.assertGreater(len(self.world.runs()), 2)

    def test_every_refusal_of_a_start_is_known(self):
        for text in ("fork: retry: Resource temporarily unavailable",
                     "leanforth: internal fault: could not start Gforth: resource limit (a process could "
                     "not be started); the user has 1200 threads, process limit 1200",
                     "leanforth: internal fault: could not start a process: resource limit"):
            self.assertTrue(br.refused(5, text), text)
            self.assertFalse(br.refused(0, text), text)
        self.assertFalse(br.refused(5, "something else"))

    def test_room_for_another(self):
        self.assertTrue(br.room_for_one_more(3500, [], 10))
        self.assertFalse(br.room_for_one_more(3500, [500.0], 6000))
        self.assertTrue(br.room_for_one_more(3500, [500.0], 6600))
        self.assertTrue(br.room_for_one_more(3500, [4000.0], 3600))

    def test_a_run_waits_for_free_memory(self):
        free = iter([10.0, 10.0, 10.0])
        asked = []

        def available():
            asked.append(1)
            return next(free, 1e9)

        with mock.patch.object(br, "available", available), mock.patch.dict(br.RUNNING, {-5: 0.0}):
            run = br.bounded(["true"], free_mb=100, poll=0.01)
        self.assertEqual((run.returncode, len(asked)), (0, 4))

    def test_the_run_is_under_ulimit_nice_and_a_guard(self):
        # one below this process's own limit: a lower one could be below what the account runs already
        soft = resource.getrlimit(resource.RLIMIT_NPROC)[0]
        limit = 100000 if soft == resource.RLIM_INFINITY else soft - 1
        command = ms.limited(["bash", "-c", "ulimit -u; nice; ps -o args= -p $PPID"], limit, 7, 100)
        run = ms.parallel_runs.patient_run(command, start=br.bounded, poll=0.02)
        said = run.stdout.split("\n")
        self.assertEqual(said[:2], [str(limit), str(min(19, os.nice(0) + 7))], run.stderr)
        self.assertIn("timeout -k 10 160", said[2])

    def test_the_other_runner_measures_through_the_shared_one(self):
        cases = module("mathlib_cases", "tests/il/mathlib-cases.py")
        code, out, err, seconds, peak = cases.measured(["bash", "-c", "echo a; echo b >&2; exit 3"], None)
        self.assertEqual((code, out, err), (3, "a\n", "b\n"))
        self.assertTrue(0 < seconds < 30 and 0 < peak < 1)


if __name__ == "__main__":
    unittest.main()
