#!/usr/bin/env python3
"""Fail when a layer entry of src/load/ loads a layer above its own (make check-layers, part of
make test; src/README.md, "Layer entries").

Usage (from the repository root):
  python3 scripts/check-layers.py [--gforth GFORTH] [--root DIR]

A test loads the smallest entry that serves it, and scripts/tested-tree.py reuses a target's
recorded pass while the files it loads are unchanged: an entry that loaded a higher layer would
make every test of the lower one re-run for a change up there. Fails (exit 1, each reason on
stderr) when:
  1. an entry's closure (require, include and needs, comments too, as scripts/test-tier.py
     follows them) holds a file of a folder its layer may not use (ENTRIES); the checker
     entry may load only CHECKER_PRESENT of present/, the name text of run records, and the
     run entry the same and of cli/ only RUN_CLI, the checker's run;
  2. a file of src/lib loads anything outside src/lib, a file of src/core anything but lib
     and core, of src/rt anything but lib and rt, or of src/il anything but lib, rt and il
     (FOLDER_RULES; src/README.md's rules); or src/main.fs loads a module that no entry and no
     file of src/cli loads (every module comes in through a layer);
  3. an entry but those of NATIVE_ENTRIES loads the generator of machine code (NATIVE; ADR 0034);
  4. a test file under tests/ requires src/main.fs and is not in WHOLE_LOADS, the tests of the
     whole load itself: any other test requires the entries it needs (the command line's are
     src/load/cli-checker.fs for exports and src/load/cli.fs with a LeanForth text);
  5. with --gforth: Gforth loading an entry alone fails, writes to standard error, or loads a
     file of src/ the closure of check 1 lacks (Gforth's .included), so the closure is what
     Gforth really loads and scripts/tested-tree.py's inputs miss nothing. (make smoke loads
     each entry alone too and fails if it prints anything.)
Exit 0 when all hold, 2 on a usage error. --root runs on another tree (the tests' fixtures).
"""
import argparse
import glob
import os
import re
import subprocess
import sys

ENTRIES = {
    "src/load/kernel.fs": {"lib", "core", "kernel"},
    "src/load/import.fs": {"lib", "core", "import"},
    "src/load/checker.fs": {"lib", "core", "kernel", "import", "present"},
    "src/load/program.fs": {"lib", "program"},
    "src/load/rt.fs": {"lib", "rt"},
    "src/load/bridge.fs": {"lib", "rt", "bridge"},
    "src/load/run.fs": {"lib", "rt", "bridge", "il", "core", "kernel", "import", "present", "cli"},
    "src/load/present.fs": {"lib", "core", "present"},
    "src/load/front.fs": {"lib", "core", "present", "author", "import", "front"},
    "src/load/cli-checker.fs": {"lib", "core", "kernel", "import", "present", "cli"},
    # check --olean (slice 6d): the checker's command line, the runtime and the bridge's writer
    "src/load/olean.fs": {"lib", "core", "kernel", "import", "present", "cli", "rt", "bridge"},
    "src/load/syntax.fs": {"lib", "core", "import", "front", "syntax"},
    "src/load/convert.fs": {"lib", "core", "import", "present", "front", "syntax", "convert"},
    "src/load/cli.fs": {"lib", "core", "kernel", "import", "present", "author", "front", "syntax",
                        "convert", "cli"},
}
# The import pass names its run records' declarations with the presentation's name text
# (import/run-record.fs): the only modules of present/ the checker loads.
CHECKER_PRESENT = {"src/present/binder-table.fs", "src/present/name-text.fs", "src/present/print-job.fs",
                   "src/present/print-names.fs"}
# The run entry loads of cli/ only the checker's run; no other file.
RUN_CLI = {"src/cli/check-run.fs"}
# The generator of machine code and its caller (ADR 0034): of the files of src/load/ only
# these may load them, each beside the entry of the same name without it, which --final,
# --no-machine-code and bin/leanforth-checker load; never the kernel's or the checker's entry.
NATIVE = ("src/lib/native/", "src/il/native/", "src/cli/machine-code.fs")
NATIVE_ENTRIES = ("src/load/elab-native.fs", "src/load/check-native.fs", "src/load/olean-native.fs")
# What a folder's files may load: the translation route's intermediate language uses the
# libraries and the runtime, never the checker's layers (the S1 fix-round review, L1); the
# kernel bridge (part P4a) uses them and the intermediate language, no kernel, core or import yet.
FOLDER_RULES = {"lib": {"lib"}, "core": {"lib", "core"}, "rt": {"lib", "rt"},
                "il": {"lib", "rt", "il"}, "bridge": {"lib", "rt", "il", "bridge"}}
# The files of the kernel bridge's add path (docs/development/BRIDGE.md) and the files of the
# checker each may load besides: the export record layer, the kernel's session with the check of
# one declaration (slice 6a2) and of a mutual group, the inference whose terms are read back (ADR 0012 Amendment 4),
# the names of a tier, and the exit codes.
BRIDGE_CHECKER = {"src/bridge/export.fs": {"src/import/lean-records.fs",
                                           "src/import/pieces.fs"},   # without text (ADR 0030)
                  "src/bridge/session.fs": {"src/kernel/env-session.fs",
                                            "src/kernel/check-declaration.fs",
                                            "src/kernel/check-mutual.fs"},   # a group, assumed
                  # ADR 0025, D15: declarations without objects compare by the numbers of a stage.
                  "src/bridge/staged.fs": {"src/import/stage.fs"},
                  # tier-name, a name of a tier as Lean's: session.fs and staged.fs ask it, and both load compare.fs.
                  "src/bridge/compare.fs": {"src/core/compact-names.fs"},
                  "src/bridge/read-back.fs": {"src/kernel/mixed-infer.fs"},
                  # ADR 0031: what a copy of the process found is told and published by the kernel's own words.
                  "src/bridge/ahead.fs": {"src/kernel/env-told.fs"}}
# Tests that require src/main.fs because the whole load is what they test; every other test
# requires the entries it needs (the command line's: src/load/cli-checker.fs for exports,
# src/load/cli.fs with a LeanForth text).
WHOLE_LOADS = {
    "tests/smoke/smoke.fs": "the whole load is what it tests",
    "tests/core/contexts-main.fs": "the dictionary of everything src/main.fs loads",
    "tests/core/words-in-place.fs": "every word in place that src/main.fs loads",
}
FORTH_LOAD = re.compile(r"\b(?:require|include|needs)\s+(\S+\.fs)\b", re.IGNORECASE)
MAIN_LOAD = re.compile(r"^\s*require\s+(?:\.\./)+src/main\.fs\b", re.IGNORECASE | re.MULTILINE)


def read(path):
    try:
        with open(path, encoding="utf-8", errors="replace") as stream:
            return stream.read()
    except OSError:
        return None


def loads(path):
    """The files of the tree PATH loads (beside it, or from the root, as test-tier.py resolves)."""
    found = []
    for name in FORTH_LOAD.findall(read(path) or ""):
        for base in (os.path.dirname(path), "."):
            candidate = os.path.normpath(os.path.join(base, name))
            if os.path.isfile(candidate):
                found.append(candidate)
                break
    return found


def closure(start):
    seen, todo = set(), [start]
    while todo:
        path = todo.pop()
        if path not in seen:
            seen.add(path)
            todo += loads(path)
    return seen


def folder(path):
    parts = path.split("/")
    return parts[1] if len(parts) > 2 and parts[0] == "src" else None


def entry_problems():
    problems = []
    for entry, allowed in ENTRIES.items():
        if not os.path.isfile(entry):
            problems.append(f"{entry} is missing")
            continue
        for path in sorted(closure(entry) - {entry}):
            where = folder(path)
            if where == "load":
                if path not in ENTRIES:
                    problems.append(f"{entry} loads {path}, which is no entry")
            elif where not in allowed:
                problems.append(f"{entry} loads {path}: its layer uses only {', '.join(sorted(allowed))}")
            elif entry in ("src/load/checker.fs", "src/load/run.fs") and where == "present" \
                    and path not in CHECKER_PRESENT:
                problems.append(f"{entry} loads {path}: the checker loads of present/ only the name text "
                                "of run records (CHECKER_PRESENT)")
            elif entry == "src/load/run.fs" and where == "cli" and path not in RUN_CLI:
                problems.append(f"{entry} loads {path}: the run entry loads of cli/ only RUN_CLI")
    return problems


def native_problems():
    return [f"{entry} loads {path}: only {', '.join(NATIVE_ENTRIES)} make machine code"
            for entry in sorted(glob.glob("src/load/*.fs") + ["src/main.fs"]) if entry not in NATIVE_ENTRIES
            for path in sorted(closure(entry)) if path.startswith(NATIVE)]


def folder_problems():
    problems = []
    for name, allowed in FOLDER_RULES.items():
        for path in sorted(glob.glob(f"src/{name}/**/*.fs", recursive=True)):
            for used in loads(path):
                if folder(used) not in allowed and used not in BRIDGE_CHECKER.get(path, ()):
                    problems.append(f"{path} loads {used}: src/{name} uses only {', '.join(sorted(allowed))}")
    if os.path.isfile("src/main.fs"):
        layered = set().union(*(closure(e) for e in ENTRIES if os.path.isfile(e)))
        for path in sorted(glob.glob("src/cli/*.fs")):
            layered |= closure(path)
        for path in sorted(closure("src/main.fs") - layered - {"src/main.fs"}):
            problems.append(f"src/main.fs loads {path} through no entry of src/load and no file of src/cli")
    return problems


def test_files():
    """Every Forth file under tests/: walked, not globbed, so that the finder (changed-tests.py)
    does not take this check for a run of every test (test-classes.py would call the hand-run
    benchmarks' rows stale). Named without their folder: a path in a docstring is followed."""
    for top, folders, names in os.walk("tests"):
        folders.sort()
        yield from (os.path.join(top, name) for name in sorted(names) if name.endswith(".fs"))


def test_problems():
    problems = []
    for path in test_files():
        if MAIN_LOAD.search(read(path) or "") and path not in WHOLE_LOADS:
            problems.append(f"{path} requires src/main.fs: require the entries of src/load it needs "
                            "(src/README.md, Layer entries); WHOLE_LOADS lists only the tests of the whole load")
    for path in sorted(WHOLE_LOADS):
        if not MAIN_LOAD.search(read(path) or ""):
            problems.append(f"{path} is listed in WHOLE_LOADS but is missing or does not require src/main.fs: "
                            "remove it from the list")
    return problems


def gforth_problems(gforth):
    """Each entry, and each other file of src/load but the native ones, loaded alone by GFORTH: silent, exit 0, and no file of src/ beyond its closure."""
    problems = []
    for entry in sorted({*ENTRIES, *glob.glob("src/load/*.fs")} - {*NATIVE_ENTRIES}):
        if not os.path.isfile(entry):
            continue
        run = subprocess.run([gforth, entry, "-e", ".included bye"], stdin=subprocess.DEVNULL,
                             capture_output=True, text=True, timeout=300)
        loaded = {os.path.normpath(line.strip()) for line in run.stdout.splitlines()
                  if line.strip().startswith("src/")}
        if run.returncode != 0 or run.stderr.strip():
            problems.append(f"{entry}: Gforth exited {run.returncode} loading it alone: "
                            f"{(run.stderr or run.stdout).strip()[-300:]}")
            continue
        if not loaded:
            problems.append(f"{entry}: Gforth's .included listed no file of src/")
        for path in sorted(loaded - closure(entry)):
            problems.append(f"{entry}: Gforth loads {path}, which its closure lacks")
    return problems


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--gforth", help="also load each entry alone with this Gforth")
    parser.add_argument("--root", default=".", help="the tree to check (default: the working folder)")
    args = parser.parse_args(argv)
    gforth = os.path.abspath(args.gforth) if args.gforth and "/" in args.gforth else args.gforth
    os.chdir(args.root)
    problems = entry_problems() + native_problems() + folder_problems() + test_problems()
    if gforth:
        problems += gforth_problems(gforth)
    for problem in problems:
        print(f"check-layers: {problem}", file=sys.stderr)
    if problems:
        return 1
    print(f"check-layers: {len(ENTRIES)} layer entries keep to their layers"
          + (", and Gforth loads each alone within its closure" if gforth else ""))
    return 0


if __name__ == "__main__":
    sys.exit(main())
