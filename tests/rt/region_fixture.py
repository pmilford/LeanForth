#!/usr/bin/env python3
"""Pinned Lean's module files and its answers to malformed ones, for tests/rt/region.fs.

Compiles tests/rt/fixtures/RegionFixture.lean with pinned Lean 4.35.0 (`lean -o`) into its three
parts (RegionFixture.olean, .olean.server, .olean.private), then makes variants of the main part
that Lean answers without undefined behaviour -- an empty file, the header cut at each field, a
wrong marker, version, flags, githash or Lean version text, a file that is not there, a folder --
reads each with pinned Lean (tests/rt/region_read.lean, readModuleDataParts) and writes
tests/rt/region-lean.fs: one line per variant, the Forth recipe that makes it again and Lean's
answer ("ok" or its error, the file's path written F), which tests/rt/region.fs replays on
src/rt/region.fs. A variant past the header (a cut object, a pointer out of place) is no line
here: Lean's reader meets it with lean_unreachable or reads past its buffer (compact.cpp), and
tests/rt/region.fs checks LeanForth's own refusal of it. Python and Lean make the fixture only.

Version 3 (closures as code addresses) is no variant here either: pinned Lean ends with a
segmentation fault on a version 2 file marked 3 (2026-12-19), and LeanForth refuses version 3
(docs/development/MODULE_FILES.md, "Differences from Lean").

Usage: python3 tests/rt/region_fixture.py [--check] LEAN   (--check: make reference-rt)
"""
import os
import pathlib
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent
FIXTURES = ROOT / "fixtures"
NAME = "RegionFixture"
PARTS = [f"{NAME}.olean", f"{NAME}.olean.server", f"{NAME}.olean.private"]
OUT = ROOT / "region-lean.fs"

# The header's fields (module.cpp's olean_header): marker 0-4, version 5, flags 6, Lean's version
# text 7-39, githash 40-79, base address 80-87. A cut at each field's start, inside it and at its
# end.
CUTS = [1, 4, 5, 6, 7, 20, 39, 40, 60, 79, 80, 84, 87]
# (offset, byte) patches of one byte, with what each changes.
PATCHES = [(0, ord("x")),   # the marker
           (4, ord("N")),   # the marker's last byte
           (5, 0), (5, 1), (5, 4), (5, 0xFF),   # version
           (6, 0), (6, 3),   # flags
           (40, ord("0")), (79, ord("0")),   # the githash's first and last digit
           (7, ord("x"))]   # Lean's version text, which Lean does not check


def variants(main: bytes):
    """(Forth recipe, file bytes or None for a path made by the recipe)."""
    yield "0 truncated", b""
    for n in CUTS:
        yield f"{n} truncated", main[:n]
    for off, byte in PATCHES:
        yield f"{off} {byte} patched", main[:off] + bytes([byte]) + main[off + 1:]


def lean_answers(lean, paths):
    run = subprocess.run([lean, "-DwarningAsError=true", "--run", str(ROOT / "region_read.lean"), *paths],
                         capture_output=True, text=True)
    if run.returncode != 0:
        sys.exit(f"lean failed:\n{run.stderr}{run.stdout}")
    return run.stdout.splitlines()


def forth_text(text):
    if '"' in text or "\\" in text:
        sys.exit(f"an answer Forth's S\\\" cannot hold as is: {text}")
    return text


def compile_fixture(lean):
    """The three parts, made in a scratch folder (lean -o writes the IR files beside them too).

    Run by the real Lean (LEANFORTH_LEAN, which make exports), never the Lean cache: the cache
    replays only the file named by -o, not the .server and .private parts written beside it.
    """
    lean = os.environ.get("LEANFORTH_LEAN") or lean
    with tempfile.TemporaryDirectory() as tmp:
        src = pathlib.Path(tmp) / f"{NAME}.lean"
        src.write_bytes((FIXTURES / f"{NAME}.lean").read_bytes())
        run = subprocess.run([lean, "-DwarningAsError=true", "-o", PARTS[0], src.name], cwd=tmp,
                             capture_output=True, text=True)
        if run.returncode != 0:
            sys.exit(f"lean -o failed:\n{run.stderr}{run.stdout}")
        return [(pathlib.Path(tmp) / p).read_bytes() for p in PARTS]


def main():
    args = sys.argv[1:]
    check = args[:1] == ["--check"]
    args = args[1:] if check else args
    if not args:
        sys.exit("usage: region_fixture.py [--check] LEAN")
    lean = args[0]
    before = [(FIXTURES / p).read_bytes() if (FIXTURES / p).exists() else None for p in PARTS]
    after = compile_fixture(lean)
    if not check:
        for p, data in zip(PARTS, after):
            (FIXTURES / p).write_bytes(data)
    main_part = after[0]
    lines = []
    with tempfile.TemporaryDirectory() as tmp:
        recipes, paths = [], []
        for k, (recipe, data) in enumerate(variants(main_part)):
            path = pathlib.Path(tmp) / f"v{k}.olean"
            path.write_bytes(data)
            recipes.append(recipe)
            paths.append(str(path))
        recipes += ["missing", "folder", "whole"]
        paths += [str(pathlib.Path(tmp) / "none.olean"), tmp,
                  ",".join(str(FIXTURES / p) for p in PARTS)]
        answers = lean_answers(lean, paths)
        if len(answers) != len(paths):
            sys.exit(f"lean gave {len(answers)} answers for {len(paths)} files")
        for recipe, path, answer in zip(recipes, paths, answers):
            text = forth_text(answer.replace(f"'{path}'", "'F'"))
            lines.append(f'{recipe} s" {text}" lean-says')
    header = ("\\ Pinned Lean 4.35.0's answers to module files, written by tests/rt/region_fixture.py\n"
              "\\ (make reference-rt); replayed by tests/rt/region.fs. Do not edit by hand.\n")
    body = header + "\n".join(lines) + "\n"
    if check:
        same_parts = before == after
        if not same_parts or OUT.read_text() != body:
            sys.exit(f"{OUT} or the fixture's parts differ from pinned Lean's made again")
        print(f"{OUT}: the same as pinned Lean's {len(lines)} answers made again; parts the same")
        return
    OUT.write_text(body)
    print(f"{OUT}: {len(lines)} answers; parts {[len(b) for b in after]} bytes")


if __name__ == "__main__":
    main()
