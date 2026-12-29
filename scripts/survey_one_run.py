"""The way --one-run of scripts/mathlib-survey.py: the files without a kept result go through one run of
`bin/leanforth elab --all`, which checks each constant of the imported library once for all of them
(docs/adr/0025-library-checked-once.md), in place of a run of `elab` for each.

    import survey_one_run
    survey_one_run.run(survey, paths)     # survey: mathlib-survey.py's Survey, set_aside done

A file's record is the one of the other way, so that the verdicts, --resume and the report are the same; its
output is what the run says of the file, put together as `elab FILE --json` prints it: what the file printed,
then the lines of its report. It is stored as soon as --results has it, so that a run that is cut loses only
the files under way (and the check of the library, which every run does anew: no check is kept for a later
one). When the run ends well, each record is replaced by what the run says at its end; until then it is marked
`cut`, and the report counts those.

What a file's own code can do to that. It can write into the run's output too, but not behind the end that the
run writes: the output is a file without a name, so no other can take its place, and every process writes at its
end. The end is taken only when it is of all the files of the list and its status is the one with which the run's
process ended. A process that a file's code left running, outside the run's group, could still write behind it.
And the code of a file runs as the user who surveys it, here and in pinned Lean's own run: one that means to can
change any file of theirs, the records in OUT as well. So the survey measures files that are trusted not to; it
is no judge of a file that wants to deceive. That is `elab` alone, read as docs/user/ELAB.md says.

Files with other options of Lean's need runs of their own: one follows the other. Of each, VERSION/runs/NN
keeps the list, all it printed, and NN.json what was measured: processor seconds of the library (its process:
the seeds and module files read, the constants checked) and of the files (the copies made for them), the wall
time, and the most memory, an estimate: the library's process whole, and of each copy the pages that it made or
changed itself, as many as its minor faults at most. (`elab --all` closes its memory to other processes, so the
system tells nobody how its pages are shared.)
"""
import fcntl
import json
import os
import pathlib
import subprocess
import tempfile
import time

import bounded_run
import parallel_runs

PAGE = os.sysconf("SC_PAGE_SIZE")
LINE, END = "leanforth-elab-file", "leanforth-elab-all"


def parsed(line):
    """The JSON object of a line, or None: a line that is none, or not wholly written yet."""
    try:
        value = json.loads(line) if line.startswith("{") else None
    except ValueError:
        value = None
    return value if isinstance(value, dict) else None


def output_file(folder):
    """A file for the output of a run: without a name, and each write goes to its end, whoever writes."""
    file = tempfile.TemporaryFile(dir=folder)
    fcntl.fcntl(file, fcntl.F_SETFL, fcntl.fcntl(file, fcntl.F_GETFL) | os.O_APPEND)
    return file


FIELDS = {"file": str, "status": int, "way": str, "wallMs": int, "report": list, "printed": str}


def of_file(line):
    """Whether that is a file's line with all that is read of it (a file's code can write anything there)."""
    return bool(line) and line.get("format") == LINE and all(isinstance(line.get(k), t) for k, t in FIELDS.items()) \
        and all(isinstance(line.get(k, 0), int) for k in ("cpuMs", "ownMB"))


def last_words(stdout, status, files):
    """(the lines of the files by path, the line of the whole run) at the end of the output of a run over files
    that ended by itself with that status; ({}, None) of any other. What a file's code wrote comes before them,
    whatever it looks like (the text above)."""
    lines = stdout.splitlines()
    end = parsed(lines[-1]) if lines else None
    if not end or end.get("format") != END or not isinstance(end.get("files"), int):
        return {}, None
    told = [parsed(line) for line in lines[:-1][-end["files"]:]]
    if len(told) != end["files"] or any(not of_file(t) or t.get("run") != end.get("run") for t in told):
        return {}, None
    if end.get("status") != status or sorted(t["file"] for t in told) != sorted(files):
        return {}, None
    return {t["file"]: t for t in told}, end


def as_printed(told):
    """What `elab FILE --json` would have printed, from a file's line."""
    return told["printed"] + "\n" + "".join(json.dumps(line) + "\n" for line in told["report"])


def memory(group, main, proc="/proc"):
    """MB of a process group's own (the module's text); main is counted whole."""
    total = 0
    for stat in pathlib.Path(proc).glob("[0-9]*/stat"):
        try:
            fields = stat.read_bytes().rsplit(b")", 1)[1].split()
            if int(fields[2]) == group:
                resident = int(fields[21])
                total += resident if int(stat.parent.name) == main else min(resident, int(fields[7]))
        except (OSError, IndexError, ValueError):
            continue
    return total * PAGE / 1e6


def largest(group, proc="/proc"):
    """The oldest process of a group with the most memory: the library's, which the copies follow."""
    found = []
    for stat in pathlib.Path(proc).glob("[0-9]*/stat"):
        try:
            fields = stat.read_bytes().rsplit(b")", 1)[1].split()
            if int(fields[2]) == group:
                found.append((int(fields[19]), -int(fields[21]), int(stat.parent.name)))
        except (OSError, IndexError, ValueError):
            continue
    # (bash's, timeout's and the launcher's are small)
    big = [f for f in found if -f[1] * PAGE > 20e6]
    return min(big)[2] if big else None


class Run:
    """One run of `elab --all` over files that have the same options."""
    def __init__(self, survey, files):
        self.survey, self.files = survey, files
        self.folder = survey.folder / "runs"
        self.folder.mkdir(parents=True, exist_ok=True)
        self.name = self.folder / f"{len(list(self.folder.glob('*.list'))):03}"
        self.depends = {path: survey.depends(path) for path in files}
        self.told = {}          # path -> its line, as --results had it
        self.at = 0             # bytes of --results read
        self.peak, self.least = 0.0, bounded_run.available()

    def file(self, end):
        return self.name.with_suffix(end)

    def command(self):
        s, a = self.survey, self.survey.args
        return [str(s.leanforth), "elab", "--no-kept", *s.defines(self.files[0]), "--seeds", str(s.seeds), "--lean-path", s.path,
                "--json", "--all", str(self.file(".list")), "--compare-all", "--jobs", str(a.jobs),
                "--max-seconds", str(int(a.time)), "--max-memory", str(int(a.memory)),
                "--free", str(max(1, int(a.free))), "--results", str(self.file(".results")),
                *(s.modules.options(s.modules.folder) if s.modules else [])]

    def new_lines(self):
        """The lines that --results has more, whole ones only."""
        try:
            with open(self.file(".results"), "rb") as file:
                file.seek(self.at)
                text = file.read()
        except FileNotFoundError:
            return []
        whole = text[:text.rfind(b"\n") + 1]
        self.at += len(whole)
        return [t for t in map(parsed, whole.decode("utf-8", "replace").splitlines())
                if of_file(t) and t["file"] in self.depends]

    def store(self, told, cut):
        """A file's record, unless the file or its module changed since the run began."""
        s, path = self.survey, told["file"]
        if s.depends(path) != self.depends[path]:
            s.record_file(path).unlink(missing_ok=True)
            print(f"{path}: not stored: the file or its module file changed during the run", flush=True)
            return
        self.told[path] = told
        wall = told["wallMs"] / 1e3
        s.keep(path, self.depends[path], as_printed(told), "", {
            "status": told["status"], "limit": None, "cpu": told.get("cpuMs", told["wallMs"]) / 1e3, "wall": wall,
            "peakMB": told.get("ownMB", 0), "lean": s.answers[path], "run": self.name.name, "cut": cut,
            "way": told["way"], "checkedAgain": told.get("checkedAgain")})

    def look(self, group):
        """What came since the last look; false when the run must end: what is surveyed changed."""
        main = largest(group)
        self.peak = max(self.peak, memory(group, main))
        self.least = min(self.least, bounded_run.available())
        lines = self.new_lines()
        if lines and self.survey.has_changed():
            return False
        for told in lines:
            self.store(told, True)
        return True

    def watched(self, process):
        """Until the run ends, or is ended: its status and the processor seconds of all its processes."""
        try:
            while not os.waitid(os.P_PID, process.pid, os.WEXITED | os.WNOHANG | os.WNOWAIT):
                if bounded_run.STOP.is_set() or not self.look(process.pid):
                    break
                time.sleep(self.survey.args.poll)
        finally:
            bounded_run.kill_group(process.pid)
            with bounded_run.LOCK:
                bounded_run.RUNNING.pop(process.pid, None)
            _, status, usage = os.wait4(process.pid, 0)
            process.returncode = os.waitstatus_to_exitcode(status)
        return process.returncode, usage.ru_utime + usage.ru_stime

    def confirm(self, said, status):
        """The records replaced by the run's last words; its last line, or None when it has none to be taken."""
        told, end = last_words(said, status, self.files)
        if not end or bounded_run.STOP.is_set() or self.survey.has_changed():
            return None
        for path, line in told.items():
            if path in self.told and self.told[path] != line:
                print(f"{path}: --results said something else than the run at its end", flush=True)
            self.store(line, False)
        return end

    def run(self):
        s = self.survey
        self.file(".list").write_text("".join(f"{path}\n" for path in self.files), encoding="utf-8")
        env = dict(os.environ, GFORTH=s.gforth, LEANFORTH_SEEDS=str(s.seeds))
        env.pop("LEAN_PATH", None)
        start = time.monotonic()
        with output_file(self.folder) as out, open(self.file(".err"), "ab") as err:
            with bounded_run.LOCK:
                process = subprocess.Popen(s.bounds(self.command()), cwd=s.tree.folder, env=env, stdin=subprocess.DEVNULL,
                                           stdout=out, stderr=err, start_new_session=True)
                bounded_run.RUNNING[process.pid] = 0.0
            status, cpu = self.watched(process)
            out.seek(0)
            said = out.read()
        self.file(".out").write_bytes(said)
        self.look(process.pid)
        end = self.confirm(said.decode("utf-8", "replace"), status) or {}
        files = sum(told.get("cpuMs", 0) for told in self.told.values()) / 1e3
        s.save(self.file(".json"), {
            "files": len(self.files), "done": len(self.told), "status": status, "whole": bool(end),
            "wall": round(time.monotonic() - start, 1), "cpu": round(cpu, 1), "filesCpu": round(files, 1),
            "libraryCpu": round(max(0.0, cpu - files), 1) if end else None, "peakMB": round(self.peak),
            "largestCopyMB": max((told.get("ownMB", 0) for told in self.told.values()), default=0), "leastAvailableMB": round(self.least),
            **{key: end.get(key) for key in ("libraryConstants", "libraryNotTaken", "libraryFault")}})
        return status


def lists(survey, paths):
    """The files to run, a list for each set of options, each in the order of paths."""
    found = {}
    for path in paths:
        if survey.record_file(path).is_file():
            continue                    # kept: set_aside left it
        if survey.has_module(path):
            found.setdefault(tuple(survey.defines(path)), []).append(path)
    return list(found.values())


def run(survey, paths):
    todo = lists(survey, paths)
    files = [path for part in todo for path in part]
    survey.ask_lean(files)
    for part in todo:
        if bounded_run.STOP.is_set():
            return
        part = [path for path in part if path in survey.answers]
        if part:
            one = Run(survey, part)
            print(f"{len(part)} files in one run; {one.file('.results')} grows as they are done", flush=True)
            one.run()


# ---- The report.

def measured(folder):
    """What NN.json has of each run, in order."""
    return [json.loads(file.read_text(encoding="utf-8")) for file in sorted((folder / "runs").glob("*.json"))]


def said(runs, records):
    """The lines of the report about them."""
    if not runs:
        return []
    def library(run):
        """A run that was ended did not say what its files' copies took, so the library's share is not known."""
        return f"{run['libraryCpu']:.0f}" if run["whole"] else "not measured"

    lines = ["", "runs of elab --all, each with the library checked anew (processor s of the library's process, of the files' "
             "copies; wall s; peak MB, estimated; the most that one copy had to itself):"]
    for number, r in enumerate(runs):
        lines.append(f"  {number:03}: {r['done']} of {r['files']} files, status {r['status']}"
                     + ("" if r["whole"] else ", cut") + f"; {library(r)}, {r['filesCpu']:.0f}; {r['wall']:.0f}; {r['peakMB']}; {r.get('largestCopyMB', '?')}"
                     + (f"; library constants {r['libraryConstants']}, not taken {r['libraryNotTaken']}" if r["whole"] else "")
                     + ("; the library ended in a FAULT" if r["libraryFault"] else ""))
    done = sum(r["done"] for r in runs)
    whole = [r for r in runs if r["whole"]]
    total = f"{sum(r['libraryCpu'] for r in whole):.0f}" if whole else "not measured"
    left_out = f" (of {len(whole)} of the {len(runs)} runs; the others were cut)" if 0 < len(whole) < len(runs) else ""
    lines.append(f"  all: library {total}{left_out}, files {sum(r['filesCpu'] for r in runs):.0f}"
                 + (f" ({sum(r['filesCpu'] for r in runs) / done:.1f} a file)" if done else "") + f"; wall {sum(r['wall'] for r in runs):.0f}")
    again = [r for r in records if r.get("checkedAgain") or r.get("way") == "with-file"]
    lines.append(f"  files checked again, or by a process of their own: {len(again)}")
    lines += [f"    {r['file']}: {r.get('checkedAgain') or 'after a fault of the library'}" for r in again[:20]]
    cut = [r["file"] for r in records if r.get("cut")]
    if cut:
        lines.append(f"  results of a run that was cut, read from a file that a surveyed file's own code could have "
                     f"written to: {len(cut)} (first {cut[0]})")
    return lines
