#!/usr/bin/env python3
"""No line says "accepted" or "relaxed" over an import taken unchecked (ADR 0024; make test-elab-assumed).

  python3 tests/elab/elab_assumed.py --seeds DIR --lean LEAN --gforth GFORTH [--only PLANT]... [--jobs N]

The first check of a `module` file takes its imports unchecked, as Lean does. Two locks stand before every told line: the
session's count and the mark on a slot. Here the rule is planted where a verdict is given, in copies of the tree (bin, scripts,
src): in the second check, in the pass of --trust-imports, in the library's process of a list and in the copy that goes on over
it; and the session is left judging by the audit alone. Each plant is run with both locks, with each one alone and with none,
over two files of modules.txt that Lean takes and that prove False: a theorem's file and an unsafe definition's. With a lock
the status is the one of WANTED and nothing false is told; with none the plant must show, or it proves nothing. (The count does
not see the last plant: that is what the mark is for.) The question whether a constant is of another Environment (strays-noted in
session.fs) is out of every planted copy: it is no lock, but over a planted rule it can refuse a declaration before a lock is asked.
"""
import argparse, concurrent.futures, json, os, pathlib, shutil, subprocess, sys, tempfile

from elab_corpus import HERE, ROOT, toolchain
from elab_modules import report_lines, sections

MODULES = ("Raw", "Needs", "Blocks")
FILES = {"blocks-wrong": "Blocked.lean", "relaxed-over-wrong": "Loose.lean"}
#           what the plant tells when no lock is left, by file
SHOWS = {"Blocked.lean": "byRecursor: accepted", "Loose.lean": "viaBad: relaxed"}
BY = {"count": "an import was taken unchecked (the session)", "slot": "an import was taken unchecked (a slot)"}
ELAB = "src/cli/elab.fs"
#        a lock: the text that it is, and what is left without it
LOCKS = {"count": [("  ?none-assumed  dup stand-in?", "  dup stand-in?")], "slot": [("  dup ?judged\n", "\n")]}
NO_LOCK = ("src/bridge/session.fs", ": strays-noted ( -- )\n", ": strays-noted ( -- )\n  exit\n")
LEFT = {"both": ("count", "slot"), "count": ("count",), "slot": ("slot",), "none": ()}

#         the plant: its file, the text after which the rule is turned on, and that
PLANTS = {
    "second-check": ("src/bridge/recheck.fs", "['] visible-now?  0 source-mine source @  ks-over!", "  true ks-assumes!"),
    "trusted": ("src/bridge/recheck.fs", ": lone-pass ( -- ) true exported-view!  ['] shown-finds 0 ['] met-mine? ks-over!",
                "  true ks-assumes!"),
    "library": ("src/bridge/library-plan.fs", "['] plan-finds ['] ks-library? ['] mp-lacks? ks-over!  ['] kept-proof? ks-stated!",
                "  true ks-assumes!"),
    "copy": ("src/bridge/units-check.fs", ": library-entered ( -- outcome )\n", "  true ks-assumes!"),
    "left-on": ("src/bridge/session.fs", "ks ks-kenv ! opened-once", "  true ks ks-assuming !"),
}


def edits(plant, left):
    """What a copy with the plant and with only the locks of LEFT has otherwise."""
    path, after, text = PLANTS[plant]
    return [NO_LOCK, (path, after, after + text)] + [(ELAB, *edit) for lock in LOCKS if lock not in left for edit in LOCKS[lock]]


def stale():
    """The texts that the sources do not have once, asked of all plants before the first run (one costs minutes)."""
    asked = dict.fromkeys((path, old) for plant in PLANTS for path, old, _ in edits(plant, ()))
    return [f"elab assumed: {path} has not once: {old}" for path, old in asked if (ROOT / path).read_text().count(old) != 1]


def planted(folder, plant, left):
    """A copy of the tree with the plant and with only the locks of LEFT."""
    for part in ("bin", "scripts", "src"):
        shutil.copytree(ROOT / part, folder / part)
    for path, old, new in edits(plant, left):
        (folder / path).write_text((folder / path).read_text().replace(old, new))
    return folder


def elab(tree, folder, *arguments):
    """(status, all that is printed) of bin/leanforth elab of a tree."""
    run = subprocess.run([tree / "bin" / "leanforth", "elab", "--no-kept", *arguments], cwd=folder, text=True, timeout=900,
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    return run.returncode, run.stdout


def alone(tree, folder, file, *options):
    """[(what, status, what is told)] of a file in a run of its own."""
    status, output = elab(tree, folder, *options, file)
    return [(" ".join((file, *options)), file, status, "\n".join(report_lines(output, options)))]


def listed(tree, folder, *options):
    """The same of each file of a list, from its JSON record."""
    _, output = elab(tree, folder, "--all", "list", "--json", *options)
    records = [json.loads(line) for line in output.splitlines() if line.startswith('{"format"')]
    return [(" ".join((record["file"], "--all", *options)), record["file"], record["status"], json.dumps(record))
            for record in records if "file" in record]


WAYS = {
    "second-check": lambda tree, folder: [run for file in SHOWS for run in alone(tree, folder, file)]
    + alone(tree, folder, "Blocked.lean", "--json") + listed(tree, folder) + listed(tree, folder, "--separate"),
    "trusted": lambda tree, folder: [run for file in SHOWS for run in alone(tree, folder, file, "--trust-imports")],
    "library": listed, "copy": listed,
    "left-on": lambda tree, folder: [run for file in SHOWS for run in alone(tree, folder, file)],
}
# A list checks a file whose status is not 0 once more without the library, where the plants "library" and "copy" are not: 1.
WANTED = {"second-check": 5, "trusted": 5, "library": 1, "copy": 1, "left-on": 5}


def tells(file, text):
    """Whether the report has the false line, as text or as JSON."""
    name, verdict = SHOWS[file].split(": ")
    return f"{name}: {verdict}" in text or any(f'"declaration":{gap}"{name}",{gap}"verdict":{gap}"{verdict}' in text
                                              for gap in ("", " "))


def wrong(plant, left, runs):
    """What is not as it must be."""
    if not runs:
        return ["nothing was run"]
    told = [what for what, file, _, text in runs if tells(file, text)]
    if left == "none" or (plant, left) == ("left-on", "count"):   # the count does not see a flag that is left on
        return [] if told else ["the plant does not show"]
    bad = [f"{what}: the false line is told" for what in told]
    bad += [f"{what}: status {status}, not {WANTED[plant]}" for what, _, status, _ in runs if status != WANTED[plant]]
    if left in BY and WANTED[plant] == 5 and not all(BY[left] in text for *_, text in runs):
        bad.append(f"not every run was stopped by the lock that is left, {left}")
    return bad


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for option in ("--seeds", "--lean", "--gforth"):
        parser.add_argument(option, required=True)
    parser.add_argument("--only", action="append", choices=PLANTS)
    parser.add_argument("--jobs", type=int, default=2)
    options = parser.parse_args()
    if stale():
        raise SystemExit("\n".join(stale()))
    parts = sections(HERE / "modules.txt")
    with tempfile.TemporaryDirectory() as name:
        folder = pathlib.Path(name) / "files"
        folder.mkdir()
        os.environ.update(LEANFORTH_SEEDS=options.seeds, GFORTH=options.gforth,
                          LEAN_PATH=f"{folder}:{toolchain(options.lean) / 'lib' / 'lean'}")
        for kind, title, _, text in parts:
            file = f"{title}.lean" if kind == "module" and title in MODULES else FILES.get(title)
            if file:
                (folder / file).write_text(text)
                subprocess.run([options.lean, "-R", ".", "-o", pathlib.Path(file).with_suffix(".olean"), file],
                               check=True, cwd=folder, stdout=subprocess.DEVNULL)
        (folder / "list").write_text("".join(f"{file}\n" for file in SHOWS))

        def tried(case):
            plant, left = case
            tree = planted(pathlib.Path(name) / f"{plant}-{left}", plant, LEFT[left])
            runs = WAYS[plant](tree, folder)
            return case, runs, wrong(plant, left, runs)

        failures = 0
        cases = [(plant, left) for plant in options.only or PLANTS for left in LEFT]
        with concurrent.futures.ThreadPoolExecutor(options.jobs) as pool:
            for (plant, left), runs, bad in pool.map(tried, cases):
                print(f"{plant}, locks {left}: status {', '.join(str(status) for _, _, status, _ in runs)}"
                      + (": FAILED" if bad else ""), flush=True)
                if bad:
                    failures += 1
                    print("\n".join(bad) + "\n" + "\n".join(f"-- {what}\n{text}" for what, _, _, text in runs))
    print(f"elab assumed: {len(cases)} cases, {failures} failures")
    return 1 if failures or not cases else 0


if __name__ == "__main__":
    sys.exit(main())
