#!/usr/bin/env python3
"""A change to the checker says what it does to saved results (ADR 0020 D3). Part of scripts/pre-tier.sh and push.sh.

Usage: python3 scripts/check-verdict-version.py [--base main]

A snapshot is loaded by its verdict version (src/kernel/verdict-version.fs) alone. So every commit of BASE..HEAD
that changes the code (not only comments) of a file the checker loads must be covered by one of:
- the number raised: HEAD's is larger than BASE's own (not the merge base's: two branches may raise it to the same);
- a line in the commit's message, or, for one already made, in a later commit of the branch (one line for each):
      Verdict version kept: REASON
      Verdict version kept for COMMIT: REASON
  REASON begins with "cannot change a verdict, " and why (a name, a report, a word nobody calls), or with
  "compared, " and what was run with which result (ADR 0020 D3's both-ways comparison), or with
  "older files refused, " and what refuses them. Whether it is true is the Forth review's to judge.
Watched: every file src/load/checker.fs loads, at BASE or at HEAD, under src/ (kernel, core, import and the library
files below them). Not seen: what a merge commit itself changes, and src/cli/check-run.fs and src/bridge, which hand
the checker its input."""
import argparse
import importlib.util
import os
import pathlib
import re
import subprocess
import sys

_spec = importlib.util.spec_from_file_location("check_duplicates",
                                               pathlib.Path(__file__).resolve().parent / "check-duplicates.py")
duplicates = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(duplicates)

ENTRY, NUMBER = "src/load/checker.fs", "src/kernel/verdict-version.fs"
LOAD = re.compile(r"\b(?:require|include|needs)\s+(\S+\.fs)\b", re.I)
KEPT = "Verdict version kept"
# The reason runs on over the lines below it, to an empty line, a trailer (Name: ...) or the next such line.
LINE = re.compile(rf"^{KEPT}(?: for ([0-9a-f]{{7,40}}))?: (.+(?:\n(?!\n|{KEPT}|[A-Z][\w-]*: ).+)*)", re.M)
REASON = re.compile(r"(?:cannot change a verdict|compared|older files refused),\s\S.{14,}", re.S)


def git(*args, ok=False):
    done = subprocess.run(["git", *args], capture_output=True, text=True, errors="replace")
    if done.returncode and not ok:
        sys.exit(f"verdict version: git {' '.join(args)}: {done.stderr.strip()}")
    return done.stdout if done.returncode == 0 else ""


def watched(rev):
    seen, todo = set(), [ENTRY]
    while todo:
        path = todo.pop()
        text = "" if path in seen else git("show", f"{rev}:{path}", ok=True)
        seen.add(path)
        todo += [os.path.normpath(os.path.join(os.path.dirname(path), name)) for name in LOAD.findall(text)]
    return seen


def number(rev):
    found = re.search(r"^(\d+) constant lf-verdict-version$", git("show", f"{rev}:{NUMBER}"), re.M)
    if not found:
        sys.exit(f"verdict version: no number in {rev}:{NUMBER}")
    return int(found[1])


def code(rev, path):
    """A file's words without its comments, each string and character literal whole."""
    return [word for word, _ in duplicates.tokens(git("show", f"{rev}:{path}", ok=True))]


def explained(commits):
    """The commits, by their full names, that a line of one of them gives a reason for."""
    kept = set()
    for commit in commits:
        for other, reason in LINE.findall(git("log", "-1", "--format=%B", commit)):
            if REASON.match(reason):
                kept.add(git("rev-parse", "--verify", f"{other}^{{commit}}", ok=True).strip() if other else commit)
    return kept


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--base", default="main")
    base = parser.parse_args().base
    old, new = number(base), number("HEAD")
    if new < old:
        sys.exit(f"verdict version: {new} is below {base}'s {old}")
    if new > old:
        print(f"verdict version: raised, {old} to {new}")
        return 0
    files = watched(base) | watched("HEAD")
    commits = git("rev-list", "--reverse", "--no-merges", f"{base}..HEAD").split()
    kept, bad = explained(commits), 0
    for commit in commits:
        names = git("diff-tree", "--no-commit-id", "--name-only", "--no-renames", "-r", commit).split("\n")
        moved = [p for p in names if p in files and code(f"{commit}^", p) != code(commit, p)]
        if moved and commit not in kept:
            bad += 1
            print(git("log", "-1", "--format=%h %s", commit).strip() + ": " + ", ".join(moved))
    if bad:
        print(f"verdict version: {bad} commit(s) change the checker's code; raise the number in {NUMBER}, or commit\n"
              "'Verdict version kept for COMMIT: REASON' (scripts/check-verdict-version.py says which reasons)")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
