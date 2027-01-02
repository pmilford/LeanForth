#!/usr/bin/env python3
"""Mathlib by sections, each file three ways (docs/design/LEANFORTH_TEXT.md, section 9; a developer's tool).

  python3 scripts/mathlib-sections.py --mathlib DIR --out DIR --seeds DIR --gforth GFORTH --lean LEAN Mathlib/Order
      [--minutes 10] [--blocks N] [--jobs 4] [--day FILE --day-jobs 2] [--quiet FILE] [--again TEXT]... [--later FILE] [--summary]

For each source file below the folder, in the order of the imports:

  1 lean     the Lean file through `elab`, its constants compared with those of Mathlib's own module file
  2 text     the LeanForth text that `elab` wrote of it in run 1 (-o), through `elab`, compared in the same way
  3 module   the module file that run 1 wrote (-o), compared with Mathlib's own, byte for byte

The files go in blocks of about --minutes: 1 and 3 are one run of `elab --all`, 2 is another. Both take the
proofs that earlier blocks checked from OUT/kept.bin (--kept), a store that only this script uses. No file of
Mathlib is changed, and no run imports what another wrote.

OUT/lines.ndjson has a line for each file, written when its block is done; the last line of a file counts. Started
again, the script goes on with the files that have none, and with those that have changed since. A run that dies
(of memory, say) has no result for some files, and a file whose own process passes its limit or dies has none
either: they are run once more, one by one, and when they have none then either, the summary names them with the
reason, and the exit status is 1. Three blocks in a row without any result end the script.
--again TEXT runs once more those whose line holds TEXT: a path, a cause, a commit; after a repair, that is the way
to run what it touches. --later FILE names files that are left out and counted as such (the dear ones, say), one at
the start of each line. OUT/blocks.ndjson says what each block took, and for which folders. Several sections can
share one OUT, and so its store of proofs; the summary is that of the folders named. The texts stay in
OUT/texts.lf; a module file stays in OUT/modules only when it is not
Mathlib's. OUT/summary.txt is made anew after each block (--summary: only that).

Before each run it waits while the file --quiet exists (another measures times), and looks whether the file
--day holds the word `day`: then --day-jobs files are checked at once, else --jobs. Ctrl-C or TERM ends the run
under way; its block is run again next time.

Words: a file is `translated` when all its commands stand in Forth words; whether its constants are accepted
and Lean's is told apart from that. Exit status: 0 done, 1 files without a result, 2 usage, 130 interrupted.
"""
import argparse
import collections
import hashlib
import importlib.util
import json
import math
import os
import pathlib
import re
import sys
import time

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path[:0] = [str(ROOT / "tests/support"), str(ROOT / "scripts")]
import bounded_run  # noqa: E402  (bounded, STOP, ended_by_signals)
import import_order  # noqa: E402
import survey_modules  # noqa: E402  (which bytes of a module file differ)
import survey_one_run  # noqa: E402  (the lines of elab --all)

SPEC = importlib.util.spec_from_file_location("mathlib_survey", ROOT / "scripts/mathlib-survey.py")
survey = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(survey)

FIRST, MOST = 8, 80             # files in the first block, and in the largest
KEPT = "leanforth-elab-kept"
WAYS = ("lean", "text", "module")
NONE = "no result: "
NO_RESULT = NONE + "the run ended before this file"
ENDED = (3, 5)                  # a limit, a fault: a file whose check stopped so has no result
TRIES = 2                       # of a file whose run ends before its result
EMPTY = 3                       # blocks in a row without any result: something else is wrong
COUNTS = ("commands", "translated", "withPicture", "mixed", "stillLean")


# ---- What a run said of a file.

def kind_of(name):
    """What sort of constant a name is of, so that equal causes group (or an import: `public import X`)."""
    if " " in name and re.match(r"(public )?(meta )?import ", name):
        return "not those of Lean's file"
    helper = re.search(r"_aux_.*___(macroRules|unexpand|elabRules|delab\w*)_", name)
    if helper:
        return f"Lean's helper {helper[1]} of a sign" + (" of this file only" if "_private_" in name else "")
    made = re.search(r"\.(_\w+?|match|proof|eq|brecOn|casesOn|rec)(_\d+)*(\._\w+)*$", name)
    return f"a made-up constant {made[1]}" if made else "a constant of the file"


def comparison(report):
    """(how many constants are equal, {group: [how many, the first names]} of the others)."""
    said, equal, others = report["comparison"] or {}, 0, {}
    for part in ("checked", "unsafeOrPartial"):
        for group, held in said.get(part, {}).items():
            if group == "equal":
                equal += held["constants"]
            elif held["constants"]:
                known = others.setdefault(group, [0, []])
                known[0] += held["constants"]
                known[1] += held["first"]
    if "imports" in said:
        names = [*said["imports"]["onlyHere"], *said["imports"]["onlyInLean"]]
        others["imports"] = [len(names), names]
    return equal, others


PASSING = ("renumbered", "noted", "quoted", "placed")   # what leaves a text's status 0 (docs/user/ELAB.md)


def cause_of(status, report, others, printed):
    """Why a run's status is not 0, in words that are the same for the same cause."""
    if status == 0:
        return None if report["comparison"] else "not compared"
    if status == 7:
        faults = [group for group in others if group not in PASSING] or list(others)   # (in a Lean file all count)
        return "; ".join(sorted(f"{group}: {kind}" for group in faults
                                for kind in {kind_of(n) for n in others[group][1]})) or "not compared"
    refused = survey.first_refusal(report["declarations"])
    errors = [m[5] for m in report["messages"] if m[0] == "error"]
    if errors:
        return f"error of Lean's: {survey.mask(errors[0])}"
    if refused:
        why = survey.refusal_cause(refused)
    else:
        why = survey.stopped_cause(status, printed, "")
    operations = [o for o in report["operations"] if o.get("operation")]
    if operations and not refused:
        return f"may differ: {operations[0]['operation']}: {survey.mask(operations[0].get('reason', ''))}"
    return f"{why['kind']}: {why['name']}"


def judged(told):
    """What a line of `elab --all --json` says of a file: status, constants, cause, processor seconds."""
    printed = survey_one_run.as_printed(told)
    # (Behind the summary there can be the line of the module file.)
    body = "".join(line for line in printed.splitlines(True) if not line.startswith('{"moduleFile"'))
    report = survey.report_of(body)
    equal, others = comparison(report)
    found = {"status": told["status"], "equal": equal, "others": others,
             "cause": cause_of(told["status"], report, others, printed), "cpu": told.get("cpuMs", 0) / 1e3,
             "ownMB": told.get("ownMB", 0)}
    stopped = (report["summary"] or {}).get("stopped")
    if stopped and told["status"] in ENDED:
        found["cause"] = NONE + survey.mask(stopped)
    if told["status"] not in (0, 7):
        lines = [d for d in survey.refusals(report["declarations"])] + report["operations"]
        found["detail"] = ([f"line {m[1]}: {m[5]}" for m in report["messages"] if m[0] == "error"] +
                           [json.dumps(d, ensure_ascii=False) for d in lines] or [printed[-600:]])[:3]
        found["detail"] = [d[:600] for d in found["detail"]]
    return found


def lines_of(out, status, results, files):
    """{file: its line}: from the end of a whole run's output, else those that --results has."""
    lines = out.splitlines()
    while lines and (survey_one_run.parsed(lines[-1]) or {}).get("format") == KEPT:
        lines.pop()
    told, end = survey_one_run.last_words("\n".join(lines), status, files)
    if end:
        return told, end
    try:
        text = results.read_text(encoding="utf-8", errors="replace")
    except OSError:
        text = ""
    found = [t for t in map(survey_one_run.parsed, text.splitlines()) if survey_one_run.of_file(t) and t["file"] in files]
    return {t["file"]: t for t in found}, None


# ---- The lines kept.

def stored(file):
    """{path: its last line}."""
    if not file.is_file():
        return {}
    lines = (survey_one_run.parsed(line) for line in file.read_text(encoding="utf-8").splitlines())
    return {line["file"]: line for line in lines if line and "file" in line}


def add(file, value):
    """One more line, whole or not at all after a crash (the next begins on a line of its own)."""
    with open(file, "ab+") as out:
        size = out.seek(0, os.SEEK_END)
        if size:
            out.seek(size - 1)
            if out.read(1) != b"\n":
                out.write(b"\n")
        out.write((json.dumps(value, ensure_ascii=False) + "\n").encode())
        out.flush()
        os.fsync(out.fileno())


# ---- The section.

class Section:
    def __init__(self, args):
        self.args, self.out = args, args.out.resolve()
        self.tree = survey.tree_of(args)
        self.gforth = str(pathlib.Path(args.gforth).resolve())
        self.leanforth, self.seeds = args.leanforth.resolve(), args.seeds.resolve()
        self.texts, self.lines, self.blocks = self.out / "texts.lf", self.out / "lines.ndjson", self.out / "blocks.ndjson"
        built = self.tree.folder / survey.BUILT
        self.modules = survey_modules.Modules(self.out / "modules", built, "mathlib")
        lean = pathlib.Path(args.lean).resolve().parent.parent / "lib/lean"
        self.path = os.pathsep.join([str(lean), *dict.fromkeys([str(built), *survey.library_path(self.tree.folder)])])
        self.commit = survey.commit_of(self.leanforth)

    def chosen(self):
        """The section's source files in the order of their imports, those for later too."""
        folder = self.tree.folder
        found = {f.relative_to(folder).as_posix(): survey.code_only(f.read_text(encoding="utf-8"))
                 for part in self.args.folder for f in (folder / part).rglob("*.lean")}
        return import_order.in_order(found)

    def later(self):
        """The files that --later names."""
        file = self.args.later
        return {line.split()[0] for line in file.read_text(encoding="utf-8").splitlines() if line.strip()} if file else set()

    def files(self):
        """The files to run, in the order of their imports."""
        later = self.later()
        return [f for f in self.chosen() if f not in later]

    def source(self, path):
        return hashlib.sha256((self.tree.folder / path).read_bytes()).hexdigest()[:16]

    def tried(self, path):
        """How often a run has ended before the file, since it last had a result."""
        line = stored(self.lines).get(path)
        return line.get("tries", 1) if line and without_result(line) else 0

    def waiting(self):
        """The files still to run."""
        done = stored(self.lines)
        again = [t for t in self.args.again if t]
        started = self.args.started
        def due(path):
            line = done.get(path)
            if not line or line["source"] != self.source(path) or without_result(line) and line.get("tries", 1) < TRIES:
                return True
            text = json.dumps(line, ensure_ascii=False)
            return line.get("at", 0) < started and any(a in text for a in again)
        return [path for path in self.files() if due(path)]

    def jobs(self):
        a = self.args
        try:
            day = a.day and "day" in a.day.read_text(encoding="utf-8").split()
        except OSError:
            day = False
        return a.day_jobs if day else a.jobs

    def quiet(self):
        """Waits while another measures; false when the script is to end."""
        said = False
        while self.args.quiet and self.args.quiet.exists() and not bounded_run.STOP.is_set():
            if not said:
                print(f"waiting: {self.args.quiet} is there", flush=True)
            said = True
            time.sleep(self.args.poll)
        return not bounded_run.STOP.is_set()

    def run(self, name, files, folder, *more):
        """(the files' lines, what was measured) of one `elab --all` over files, from folder."""
        a, listed, results = self.args, self.out / f"{name}.list", self.out / f"{name}.results"
        listed.write_text("".join(f"{f}\n" for f in files), encoding="utf-8")
        results.write_bytes(b"")
        jobs = self.jobs()
        options = [w for o in self.tree.options["Mathlib"] for w in ("-D", o)]
        command = [str(self.leanforth), "elab", "--kept", *options, "--seeds", str(self.seeds), "--lean-path", self.path,
                   "--package", "mathlib", "--json", "--all", str(listed), "--compare-all", "--jobs", str(jobs),
                   "--max-seconds", str(a.time), "--max-memory", str(a.memory), "--free", str(a.free),
                   "--results", str(results), *more]
        env = dict(os.environ, GFORTH=self.gforth, LEANFORTH_KEPT=str(self.out / "kept.bin"))
        env.pop("LEAN_PATH", None)
        ran = bounded_run.bounded(survey.limited(command, a.nproc, a.nice, math.inf), cwd=folder, env=env,
                                  poll=min(a.poll, 2))
        (self.out / f"{name}.err").write_text(ran.stderr[-20000:], encoding="utf-8")
        told, end = lines_of(ran.stdout, ran.returncode, results, set(files))
        results.unlink(missing_ok=True)       # (large: every statement; what counts goes into lines.ndjson)
        own = sum(t.get("cpuMs", 0) for t in told.values()) / 1e3
        return told, {"files": len(files), "jobs": jobs, "status": ran.returncode, "whole": bool(end), "wall": round(ran.wall, 1),
                      "cpu": round(ran.cpu, 1), "filesCpu": round(own, 1), "peakMB": round(ran.peak),
                      **{k: end.get(k) for k in ("libraryConstants", "libraryKept", "libraryFault") if end}}

    def module(self, path, told):
        """What became of the module file; its parts are deleted when they are Mathlib's."""
        found = self.modules.became(path, told["report"])
        if found["written"] and not found["other"]:
            for end in survey_modules.ENDS:
                self.modules.file(path).with_suffix(end).unlink(missing_ok=True)
        return found

    def block(self, files):
        """Runs files all three ways and writes their lines; the seconds of its two runs, or None when they gave no result."""
        self.texts.mkdir(parents=True, exist_ok=True)
        self.modules.folder.mkdir(parents=True, exist_ok=True)
        start = time.time()
        first, took = self.run("lean", files, self.tree.folder, "-o", str(self.texts), "-o", str(self.modules.folder), "--write-over")
        if bounded_run.STOP.is_set() or not self.quiet():
            return None
        written = {f: f[:-len(".lean")] + ".lf" for f in files if text_of(first.get(f)).get("written")}
        second, took_2 = self.run("text", list(written.values()), self.texts) if written else ({}, None)
        if bounded_run.STOP.is_set():
            return None
        for path in files:
            self.keep(path, first.get(path), second.get(written.get(path)))
        add(self.blocks, {"at": round(start), "commit": self.commit, "folders": self.args.folder, "lean": took, "text": took_2})
        return took["wall"] + (took_2["wall"] if took_2 else 0) if first else None

    def keep(self, path, one, two):
        no_line = {"status": None, "cause": NO_RESULT}
        text = text_of(one)
        without = dict(no_line, cause=f"no text: {text.get('reason') or 'the Lean file gave none'}") if one else no_line
        line = {"file": path, "at": time.time(), "commit": self.commit, "source": self.source(path),
                "lean": judged(one) if one else no_line,
                "text": judged(two) if two else no_line if text.get("written") else without,
                "module": self.module(path, one) if one else {"written": False, "reason": no_line["cause"]},
                "translatedInFull": text.get("translatedInFull", False),
                **{k: text.get(k, 0) for k in (*COUNTS, "otherSigns")}}
        if without_result(line):
            line["tries"] = 1 + self.tried(path)
        add(self.lines, line)
        print(short(line), flush=True)

    def go(self):
        """All blocks; the exit status."""
        size, done, empty = self.args.first, 0, 0
        while (files := self.waiting()) and (not self.args.blocks or done < self.args.blocks):
            if not self.quiet():
                return 130
            once_more = self.tried(files[0])
            now = 1 if once_more else size      # (alone: another may have ended its run)
            took = self.block(files[:now])
            if bounded_run.STOP.is_set():
                return 130
            empty = 0 if took else empty + 1
            if empty == EMPTY:
                break
            done += 1
            self.summary()
            print(f"block of {len(files[:now])}: {took or 0:.0f} s; {len(files[now:])} files left", flush=True)
            if took and not once_more:
                size = next_size(size, took, self.args.minutes * 60)
        self.summary()
        done = stored(self.lines)
        return int(any(f in done and without_result(done[f]) for f in self.files()))

    def summary(self):
        done = stored(self.lines)
        files, whole = self.files(), len(self.chosen())
        lines = [done[f] for f in files if f in done]
        blocks = [survey_one_run.parsed(t) for t in self.blocks.read_text().splitlines()] if self.blocks.is_file() else []
        own = [b for b in blocks if b and set(b.get("folders", self.args.folder)) <= set(self.args.folder)]
        text = f"{' '.join(self.args.folder)}: {whole} files, {whole - len(files)} left for later\n" + summary(lines, own, len(files))
        (self.out / "summary.txt").write_text(text, encoding="utf-8")
        return text


def without_result(line):
    """Whether the check of the file, as the Lean file or as the text, ended before it had a result."""
    return any((line[way].get("cause") or "").startswith(NONE) for way in ("lean", "text"))


def text_of(told):
    """What a line of `elab --all -o` says of the text; {} when it says nothing (null: the file's process was lost)."""
    return (told or {}).get("text") or {}


def next_size(size, took, wish):
    """How many files the next block has, so that it takes about wish seconds; at most twice as many."""
    return max(1, min(MOST, 2 * size, round(size * wish / max(took, 1))))


# ---- What is told.

def short(line):
    """A file's line for people."""
    def way(found):
        return "none" if found["status"] is None else str(found["status"])
    module = line["module"]
    bytes_ = "not written" if not module["written"] else "other" if module["other"] else "same"
    words = "translated" if line["translatedInFull"] else "/".join(str(line.get(k, 0)) for k in COUNTS[1:])
    causes = "; ".join(f"{w}: {line[w]['cause']}" for w in ("lean", "text") if line[w].get("cause"))
    seconds = sum(line[w].get("cpu", 0) for w in ("lean", "text"))
    return f"{line['file']}: lean {way(line['lean'])}, text {way(line['text'])}, module {bytes_}; {words}; {seconds:.0f} s" + (
        f"; {causes}" if causes else "")


def reasons(line):
    """Why a file has no result, the way named."""
    return "; ".join(f"{way}: {line[way]['cause'][len(NONE):]}" for way in ("lean", "text")
                     if (line[way].get("cause") or "").startswith(NONE))


def percent(part, whole):
    return f"{part:,} of {whole:,}" + (f" ({100 * part / whole:.1f}%)" if whole else "")


def way_said(lines, way):
    """The statuses, constants and causes of one way."""
    found = [line[way] for line in lines]
    status = collections.Counter("none" if f["status"] is None else str(f["status"]) for f in found)
    groups = collections.Counter()
    for f in found:
        groups["equal"] += f.get("equal", 0)
        for group, (count, _) in f.get("others", {}).items():
            groups[group] += count
    said = [f"  {way}: status " + ", ".join(f"{k}: {n}" for k, n in sorted(status.items())),
            "    constants: " + ", ".join(f"{k} {n:,}" for k, n in groups.items() if n)]
    causes = collections.defaultdict(list)
    for line in lines:
        if line[way].get("cause"):
            causes[line[way]["cause"]].append(line["file"])
    for cause, files in sorted(causes.items(), key=lambda c: (-len(c[1]), c[0])):
        said.append(f"    {len(files)} x {cause}: {', '.join(files[:4])}{', ...' if len(files) > 4 else ''}")
    return said


def modules_said(lines):
    data = survey_modules.figures(lines)
    said = [f"  module: written {data['written']}, every byte Mathlib's own: {data['same']}"]
    said += [f"    other bytes: {o['file']} ({', '.join(o['parts'])}): {o['first'][:300]}" for o in data["other"]]
    return said + [f"    not written: {n['file']}: {n['reason']}" for n in data["notWritten"]]


def time_said(blocks):
    runs = [b[way] for b in blocks for way in ("lean", "text") if b.get(way)]
    hours = sum(r["cpu"] for r in runs) / 3600
    own = sum(r["filesCpu"] for r in runs) / 3600
    return [f"time: {len(blocks)} blocks, {sum(r['wall'] for r in runs) / 3600:.2f} h by the clock, {hours:.2f} h of the processors, of it "
            f"{own:.2f} h the files' own work; at most {max((r['peakMB'] for r in runs), default=0)} MB counted by process"]


def summary(lines, blocks, total):
    """The text of OUT/summary.txt."""
    sums = {k: sum(line.get(k, 0) for line in lines) for k in COUNTS}
    full = sum(line["translatedInFull"] for line in lines)
    good = sum(all(line[w]["status"] == 0 and not line[w]["cause"] for w in ("lean", "text")) and line["module"]["written"]
               and not line["module"]["other"] for line in lines)
    commits = collections.Counter(line["commit"] for line in lines)
    none = [line for line in lines if without_result(line)]
    without = f", {len(none)} without a result" if none else ""
    said = [f"files done: {len(lines) - len(none)} of {total}{without}; all three ways as Lean's: {good}",
            f"translated: {percent(sums['translated'], sums['commands'])} commands; with a picture {sums['withPicture']:,}, mixed {sums['mixed']:,}, still Lean {sums['stillLean']:,}",
            f"translated in full: {percent(full, len(lines))} files",
            "LeanForth: " + ", ".join(f"{c} ({n} files)" for c, n in commits.items()),
            *(f"without a result: {line['file']}: {reasons(line)}" for line in none), ""]
    said += way_said(lines, "lean") + way_said(lines, "text") + modules_said(lines) + [""] + time_said(blocks)
    return "\n".join(said) + "\n"


# ---- The command line.

def arguments(argv):
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument("folder", nargs="+", help="Mathlib/Order")
    p.add_argument("--mathlib", type=pathlib.Path, required=True)
    p.add_argument("--out", type=pathlib.Path, required=True)
    p.add_argument("--seeds", type=pathlib.Path, required=True)
    p.add_argument("--gforth", required=True)
    p.add_argument("--lean", required=True, help="pinned Lean's binary: its own library is read, it is not started")
    p.add_argument("--leanforth", type=pathlib.Path, default=ROOT / "bin/leanforth")
    p.add_argument("--minutes", type=float, default=10)
    p.add_argument("--blocks", type=int, default=0, help="end after so many (0: when all is done)")
    p.add_argument("--first", type=int, default=FIRST, help="files in the first block")
    p.add_argument("--jobs", type=int, default=4)
    p.add_argument("--day", type=pathlib.Path)
    p.add_argument("--day-jobs", type=int, default=2)
    p.add_argument("--quiet", type=pathlib.Path)
    p.add_argument("--again", action="append", default=[], metavar="TEXT")
    p.add_argument("--later", type=pathlib.Path, metavar="FILE", help="files left out, the first word of each line")
    p.add_argument("--time", type=int, default=1800, help="seconds for each copy of a file")
    p.add_argument("--memory", type=int, default=11000, help="MB of address space for each copy")
    p.add_argument("--free", type=int, default=6000, help="MB the machine keeps before another file starts")
    p.add_argument("--nproc", type=int, default=1200)
    p.add_argument("--nice", type=int, default=10)
    p.add_argument("--poll", type=float, default=20)
    p.add_argument("--summary", action="store_true")
    args = p.parse_args(argv)
    args.library, args.started = None, time.time()
    if args.later and not args.later.is_file():
        p.error(f"no file {args.later}")
    for folder in args.folder:
        if not (args.mathlib / folder).is_dir() or folder.split("/")[0] != "Mathlib":
            p.error(f"no folder {folder} in {args.mathlib}")
    return args


def main(argv=None):
    args = arguments(argv)
    args.out.mkdir(parents=True, exist_ok=True)
    section = Section(args)
    if args.summary:
        print(section.summary(), end="")
        return 0
    with bounded_run.ended_by_signals():
        return section.go()


if __name__ == "__main__":
    sys.exit(main())
