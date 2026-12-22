#!/usr/bin/env python3
"""A survey of Mathlib's own source files through bin/leanforth elab (slice S1 of "Mathlib at
scale"; a developer's tool, not product code): each file of a fixed sample is elaborated and
checked by LeanForth, compared with Mathlib's built module file and with pinned Lean's own run,
and the report says what stops the files that are not equal to Lean's, most frequent first.

  python3 scripts/mathlib-survey.py --mathlib DIR --make-sample
  python3 scripts/mathlib-survey.py --mathlib DIR --out DIR --seeds DIR --lean LEAN --gforth GFORTH
      [--set size|folder|all] [--spread N] [--limit N] [--jobs 3] [--resume] [--report-only]
      [--time 1800] [--memory 8000] [--free 3500]

The sample (tests/elab/mathlib-sample.txt, made by --make-sample without randomness): the files
that make no constant (imports, attributes and the like
only) are left out and counted apart; set `size` is 100 files evenly spaced
over the list of the others by size, set `folder` 300 files shared between Mathlib's top folders
in proportion to their files (at least one each), evenly spaced by path within a folder.

Each file runs from the Mathlib folder as `elab` wants it, with the options of Mathlib's
lakefile (the linters left out), --times, --json and --compare against the built .olean, under
`ulimit -u`, `nice`, a time limit and a memory limit (both kill the run's process group). Another
file starts only while enough memory is free; a start the system refused is no result
(tests/support/parallel_runs.py's patient_run tries again, and nothing is stored if it stays
refused). Pinned Lean runs the same file with the same options once; its status and messages are
kept in OUT/lean and reused while the source, the options and Lean are the same.

The verdict of a file comes from the process's status and the report at the END of the JSON
output only (never from what the file prints): `equal` (status 0, everything accepted, the
constants Lean's), `differs` (accepted, other constants, or the same but for
binders or hints: the cause names the groups), or `stopped` with the first cause
(message-differs, lean-refuses, not-supported, no-code, panic, deadlock, limit, import-refused,
rejected, not-checked, not-compared, malformed, exception, died). A limit named `time` or
`memory` is this script's, of the whole run; one named `kernel ...` is LeanForth's own. The text lines of a stopped run
and its standard error only NAME a cause.

Results are kept in OUT/VERSION/ as they come (files/*.json, logs/), VERSION naming LeanForth's
source, the launchers, Gforth and the seeds. --resume skips the files that have a result for this
version and source (a file stopped by a smaller time or memory limit is run again). The report is
OUT/VERSION/report.txt and report.json (format leanforth-mathlib-survey 0.1). Exit status: 0
when the report was written, 2 usage, 3 refused (no sample, no Mathlib), 130 interrupted.
"""
import argparse
import hashlib
import importlib.util
import json
import os
import pathlib
import re
import signal
import statistics
import subprocess
import sys
import tempfile
import threading
import time

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tests/support"))
sys.path.insert(0, str(ROOT / "scripts"))
import lean_pin  # noqa: E402  (pinned_lean: never an elan proxy)
import parallel_runs  # noqa: E402  (run_all, patient_run)

SAMPLE = ROOT / "tests/elab/mathlib-sample.txt"
FORMAT, FORMAT_VERSION = "leanforth-mathlib-survey", "0.1"
SIZE_FILES, FOLDER_FILES = 100, 300
SETS = ("size", "folder")
# Mathlib's own options when its lakefile cannot be read (lakefile.lean, mathlibLeanOptions).
OPTIONS = ("autoImplicit=false", "maxSynthPendingDepth=3", "pp.unicode.fun=true")
PARTS = ("seeds", "imports", "leanCode", "importedConstants", "ownConstants",
         "importedConstantsAgain", "ownConstantsAgain", "rest")
REPORT_FORMAT = "leanforth-elab-report"
NEVER = "no result: the system refused to start the run"


def module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    loaded = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(loaded)
    return loaded


library_path = module("mathlib_cases", ROOT / "tests/il/mathlib-cases.py").library_path


# ---- The sample.

COMMENT_OR_STRING = re.compile(r'"(?:\\.|[^"\\])*"|/-|-/|--[^\n]*|(?<![\w\'])\'(?:\\.|[^\\\'\n])\'', re.S)
BLOCK = re.compile(r"/-|-/")
# A command that makes a constant: the named declarations, and those that make one by the way
# (parsers, macros, elaborators, initialisers, simprocs).
DECLARATION = re.compile(
    r"(?m)(?:^|\bin\b)[ \t]*(?:@\[(?:[^\[\]]|\[[^\[\]]*\])*\]\s*)*"
    r"(?:(?:private|protected|public|noncomputable|meta|partial|unsafe|nonrec|scoped(?:\[[^\]]*\])?|"
    r"local)\s+)*"
    r"(?:theorem|lemma|def|abbrev|instance|structure|class|inductive|example|axiom|opaque|alias|"
    r"deriving\s+instance|syntax|declare_syntax_cat|macro|macro_rules|elab|elab_rules|notation3?|"
    r"infix[lr]?|prefix|postfix|initialize|builtin_initialize|d?simproc(?:_decl)?|"
    r"register_simp_attr|register_label_attr)(?![\w'])")


def code_only(text):
    """text without comments (block comments nest) and without the insides of strings."""
    out, depth, at = [], 0, 0
    while at < len(text):
        found = (BLOCK if depth else COMMENT_OR_STRING).search(text, at)
        if not found:
            if not depth:
                out.append(text[at:])
            break
        if not depth:
            out.append(text[at:found.start()])
        token, at = found.group(), found.end()
        if token == "/-":
            depth += 1
        elif token == "-/":
            depth -= 1 if depth else 0
        elif not depth and not token.startswith("--"):
            out.append('""')
    return "".join(out)


def has_declaration(text):
    return bool(DECLARATION.search(code_only(text)))


def evenly(items, count):
    """count items evenly spaced over items (the middle of each of count stretches)."""
    if count >= len(items):
        return list(items)
    return [items[(2 * k + 1) * len(items) // (2 * count)] for k in range(count)]


def top_folder(path):
    parts = path.split("/")
    return parts[1] if len(parts) > 2 else "."


def quotas(sizes, total):
    """{folder: how many of total}: one each, the rest in proportion to the files (largest
    remainder; ties by name), never more than a folder holds."""
    names = sorted(sizes)
    files = sum(sizes.values())
    total = max(len(names), min(total, files))
    share = {n: (total * sizes[n]) / files for n in names}
    got = {n: max(1, min(sizes[n], int(share[n]))) for n in names}
    while sum(got.values()) < total:
        room = [n for n in names if got[n] < sizes[n]]
        got[max(room, key=lambda n: (share[n] - got[n], sizes[n]))] += 1
    while sum(got.values()) > total:
        over = [n for n in names if got[n] > 1]
        got[min(over, key=lambda n: (share[n] - got[n], sizes[n]))] -= 1
    return got


def make_sample(files, size_count=SIZE_FILES, folder_count=FOLDER_FILES):
    """files: [(path, size, has a declaration)]. (by size, by folder, how many without)."""
    with_one = [(path, size) for path, size, one in files if one]
    by_size = [p for p, _ in evenly(sorted(with_one, key=lambda f: (f[1], f[0])), size_count)]
    folders = {}
    for path, _ in sorted(with_one):
        folders.setdefault(top_folder(path), []).append(path)
    share = quotas({n: len(v) for n, v in folders.items()}, folder_count)
    by_folder = [p for n in sorted(folders) for p in evenly(folders[n], share[n])]
    return by_size, by_folder, len(files) - len(with_one)


def mathlib_files(mathlib):
    found = []
    for file in sorted((mathlib / "Mathlib").rglob("*.lean")):
        text = file.read_text(encoding="utf-8")
        found.append((file.relative_to(mathlib).as_posix(), file.stat().st_size, has_declaration(text)))
    return found


def sample_text(files, size_count=SIZE_FILES, folder_count=FOLDER_FILES):
    by_size, by_folder, without = make_sample(files, size_count, folder_count)
    listed = "".join(f"{p} {s}\n" for p, s, _ in sorted(files))
    lines = [
        "# The fixed sample of scripts/mathlib-survey.py, made by --make-sample; do not edit.",
        "# set `size`: evenly spaced over the files with a declaration, by size; set `folder`:",
        "# shared between Mathlib's top folders in proportion to their files, at least one each.",
        f"# files {len(files)} without-declarations {without} with-declarations {len(files) - without}",
        f"# files-digest {hashlib.sha256(listed.encode()).hexdigest()}",
    ]
    lines += [f"size\t{p}" for p in by_size] + [f"folder\t{p}" for p in by_folder]
    return "\n".join(lines) + "\n"


def read_sample(text):
    """({set: [paths]}, {"files": n, "without-declarations": n, "with-declarations": n})."""
    sets, totals = {name: [] for name in SETS}, {}
    for line in text.splitlines():
        words = line.split()
        if line.startswith("# files "):
            totals = {words[i]: int(words[i + 1]) for i in range(1, len(words) - 1, 2)}
        elif words and not line.startswith("#"):
            sets[words[0]].append(words[1])
    return sets, totals


def chosen(sets, which, spread=0, limit=0):
    """The files of one set (all: size then folder, each file once), spread and cut."""
    names = SETS if which == "all" else (which,)
    paths = list(dict.fromkeys(p for name in names for p in sets[name]))
    if spread:
        paths = evenly(paths, spread)
    return paths[:limit] if limit else paths


# ---- Mathlib's options and the code version.

def mathlib_options(mathlib):
    """NAME=VALUE of each option of mathlibLeanOptions, the weak ones (the linters) left out."""
    try:
        text = (mathlib / "lakefile.lean").read_text(encoding="utf-8")
    except OSError:
        return list(OPTIONS)
    block = re.search(r"abbrev mathlibLeanOptions\s*:=\s*#\[(.*?)\]\s*\+\+", text, re.S)
    found = re.findall(r"⟨`([\w.]+),\s*(?:\.ofNat\s+)?(\w+)⟩", block[1]) if block else []
    return [f"{n}={v}" for n, v in found if not n.startswith("weak.")] or list(OPTIONS)


def digest(parts):
    total = hashlib.sha256()
    for part in parts:
        total.update(part if isinstance(part, bytes) else str(part).encode())
        total.update(b"\0")
    return total.hexdigest()


def code_files(leanforth):
    """What a verdict of this LeanForth depends on: the command and, in a checkout, its source
    and the launchers."""
    root = leanforth.resolve().parent.parent
    files = [leanforth]
    if (root / "src").is_dir():
        files += sorted(p for p in (root / "src").rglob("*") if p.is_file())
        files += [p for p in (root / "scripts/leanforth-run.sh", root / "scripts/start-limit.sh")
                  if p.is_file()]
    return root, files


def code_version(leanforth, gforth, seeds):
    root, files = code_files(leanforth)
    said = subprocess.run([gforth, "--version"], capture_output=True, stdin=subprocess.DEVNULL)
    parts = [said.stdout + said.stderr, os.path.basename(gforth)]
    for file in files:
        parts += [os.path.relpath(file, root), file.read_bytes()]
    for seed in sorted(seeds.glob("*.seed")):
        parts += [seed.name, hashlib.sha256(seed.read_bytes()).hexdigest()]
    return digest(parts)[:12]


def commit_of(leanforth):
    done = subprocess.run(["git", "-C", str(leanforth.resolve().parent.parent), "describe", "--always",
                           "--dirty"], capture_output=True, text=True, stdin=subprocess.DEVNULL)
    return done.stdout.strip() or "unknown"


# ---- Running within limits.

STOP = threading.Event()
RUNNING = {}            # process group -> resident MB, of the runs under way
LOCK = threading.Lock()


def usage_of(group):
    """(resident MB, processor seconds) of the processes of a process group now; the seconds
    hold what their ended children took. A killed group's time is only seen this way: wait4
    does not count the children that no parent was left to wait for."""
    pages = ticks = 0
    for stat in pathlib.Path("/proc").glob("[0-9]*/stat"):
        try:
            fields = stat.read_text().rsplit(")", 1)[1].split()
        except (OSError, IndexError):
            continue
        if int(fields[2]) == group:
            pages += int(fields[21])
            ticks += sum(int(t) for t in fields[11:15])
    return pages * os.sysconf("SC_PAGE_SIZE") / 1e6, ticks / os.sysconf("SC_CLK_TCK")


def available():
    """MemAvailable of the machine, in MB."""
    for line in pathlib.Path("/proc/meminfo").read_text().splitlines():
        if line.startswith("MemAvailable:"):
            return int(line.split()[1]) / 1e3
    return 0.0


def room_for_one_more(free_mb, running, available_mb):
    """Whether another run may start: none is under way, or there is free_mb for it beside
    what the runs under way may still take."""
    pending = sum(max(0.0, free_mb - used) for used in running)
    return not running or available_mb - pending >= free_mb


def kill_group(group):
    try:
        os.killpg(group, signal.SIGKILL)
    except (ProcessLookupError, PermissionError):
        pass


def interrupted(*_):
    STOP.set()
    for group in list(RUNNING):
        kill_group(group)


def refused(status, stderr):
    """A run that never got going because the system refused a process or a thread: no result."""
    return status != 0 and any(text in stderr for text in (
        "Resource temporarily unavailable", "a process could not be started",
        "could not start a process"))


class Run(subprocess.CompletedProcess):
    """A bounded run: returncode (patient_run's REFUSED when it never got going), output, the
    limit that ended it, processor and wall seconds, peak resident MB."""
    def __init__(self, args, returncode, stdout, stderr, limit, cpu, wall, peak):
        super().__init__(args, returncode, stdout, stderr)
        self.limit, self.cpu, self.wall, self.peak = limit, cpu, wall, peak


def bounded(command, cwd=None, env=None, seconds=1800, memory_mb=8000, free_mb=0, poll=0.5):
    """command in a process group of its own, killed with all it started at the time or memory
    limit; it waits for free memory first."""
    while True:
        with LOCK:
            if STOP.is_set():
                return Run(command, -signal.SIGINT, "", "", "stopped", 0.0, 0.0, 0.0)
            if room_for_one_more(free_mb, RUNNING.values(), available()):
                break
        time.sleep(poll)
    with tempfile.TemporaryFile() as out, tempfile.TemporaryFile() as err:
        start = time.monotonic()
        with LOCK:
            process = subprocess.Popen(command, cwd=cwd, env=env, stdin=subprocess.DEVNULL,
                                       stdout=out, stderr=err, start_new_session=True)
            RUNNING[process.pid] = 0.0
        limit, peak, seen = None, 0.0, 0.0
        try:
            while True:
                ended, status, usage = os.wait4(process.pid, os.WNOHANG)
                if ended:
                    break
                used, spent = usage_of(process.pid)
                RUNNING[process.pid], peak, seen = used, max(peak, used), max(seen, spent)
                over = "time" if time.monotonic() - start > seconds else \
                    "memory" if used > memory_mb else None
                if over or STOP.is_set():
                    limit = over or "stopped"
                    kill_group(process.pid)
                    _, status, usage = os.wait4(process.pid, 0)
                    break
                time.sleep(poll)
        finally:
            kill_group(process.pid)   # nothing of the run is left behind
            with LOCK:
                RUNNING.pop(process.pid, None)
        process.returncode = os.waitstatus_to_exitcode(status)
        wall = time.monotonic() - start
        texts = []
        for stream in (out, err):
            stream.seek(0)
            texts.append(stream.read().decode("utf-8", "replace"))
    code = process.returncode
    if limit is None and refused(code, texts[1]):
        code = parallel_runs.REFUSED
    return Run(command, code, *texts, limit, max(seen, usage.ru_utime + usage.ru_stime), wall,
               max(peak, usage.ru_maxrss / 1e3))


def limited(command, nproc, niceness):
    """command under `ulimit -u` and nice, and the first the system kills when memory runs out."""
    return ["bash", "-c", "echo 500 2>/dev/null >/proc/self/oom_score_adj; "
            f'ulimit -S -u {int(nproc)} && exec nice -n {int(niceness)} "$@"', "survey", *command]


# ---- Reading what a run said.

def objects(text):
    """Each line of text: its JSON object, or None."""
    found = []
    for line in text.splitlines():
        try:
            value = json.loads(line) if line.startswith("{") else None
        except ValueError:
            value = None
        found.append(value if isinstance(value, dict) else None)
    return found


def message_key(message):
    pos, end = message.get("pos") or {}, message.get("endPos") or {}
    return (message.get("severity"), pos.get("line"), pos.get("column"), end.get("line"),
            end.get("column"), message.get("data"))


def messages(found):
    """Lean's messages among the lines' objects, as `lean --json` prints them."""
    return [list(message_key(o)) for o in found if o and "severity" in o and "data" in o]


def report_of(stdout):
    """The report at the end of elab's output: {"times", "summary", "comparison",
    "declarations", "messages"}; a part that is not where elab puts it is missing."""
    found = objects(stdout)
    report = {"times": None, "summary": None, "comparison": None, "declarations": []}
    if found and found[-1] and "times" in found[-1]:
        report["times"] = found.pop()["times"]
    if found and found[-1] and found[-1].get("format") == REPORT_FORMAT:
        report["summary"] = found.pop()
        if found and found[-1] and "comparedWith" in found[-1]:
            report["comparison"] = found.pop()
        while found and found[-1] and "declaration" in found[-1] and "verdict" in found[-1]:
            report["declarations"].insert(0, found.pop())
    report["messages"] = messages(found)
    return report


def mask(text, length=160):
    """text with what differs between files (names, numbers) replaced, so that equal causes group."""
    text = " ".join(text.split())
    # a quote after a letter or a quote is a prime of a name (mk'), not an opening one
    text = re.sub(r"(?<![\w'])'.+?'(?![\w'])|`[^`]*`|‘[^’]*’", "_", text)
    text = re.sub(r"(?<![\w.])\d+(?![\w])", "N", text)
    return text[:length]


def message_difference(ours, lean):
    """What the first difference between two lists of messages says, errors first; None when
    they are the same messages."""
    ours, lean = [tuple(m) for m in ours], [tuple(m) for m in lean]
    extra, missing = list(ours), []
    for m in lean:
        if m in extra:
            extra.remove(m)
        else:
            missing.append(m)
    if not extra and not missing:
        return None
    ranked = sorted([(m[0] != "error", 0, "ours only", m) for m in extra] +
                    [(m[0] != "error", 1, "Lean's only", m) for m in missing],
                    key=lambda r: r[:2])
    _, _, side, first = ranked[0]
    line = (first[5] or "").strip().splitlines()
    return (f"{side}: {first[0]}: {mask(line[0] if line else '')}",
            f"{side}, line {first[1]}: {(first[5] or '')[:400]}")


# "it uses the imported 'X', which ..." or "...'X': why"; a name may end in primes.
IMPORTED = re.compile(r"it uses the imported '(.*?)'(?:, (?=wh(?:ich|ose) )|: )(.*)", re.S)
PARTS_DIFFER = re.compile(r"the exported and the private part of '(.*?)' \(module (\S+)\) differ")
NO_CODE = (re.compile(r"leanforth: refused: the IR of (\S+)"),
           re.compile(r"leanforth: the image has no compiled (\S+)"),
           re.compile(r"leanforth: a function or constant does not compile: (\S+)"),
           re.compile(r"runtime word not yet written: (\S+)"),
           re.compile(r"leanforth: the seed cut the initialisers of (\S+)"))


def cause(kind, name="", detail=""):
    return {"kind": kind, "name": name, "detail": detail[:600]}


def refusal_cause(line):
    """The cause a refused declaration's report line names."""
    verdict, reason, who = line.get("verdict"), line.get("reason", ""), line.get("declaration", "")
    detail = f"{who}: {verdict}: {reason}"
    imported = IMPORTED.match(reason)
    for limit, words in (("fuel", "out of fuel"), ("memory", "out of memory"),
                         ("recursion", "too deep a recursion")):
        if words in reason:
            where = f", checking the imported {imported[1]}" if imported else ""
            return cause("limit", f"kernel {limit}{where}", detail)
    differ = PARTS_DIFFER.search(reason)
    if differ:
        return cause("malformed", f"the exported and private part of {differ[1]} (module {differ[2]}) differ",
                     detail)
    if imported:
        how = mask(imported[2].split(": ")[0])
        return cause("import-refused", f"{imported[1]}: {how}", detail)
    if verdict == "rejected":
        return cause("rejected", mask(reason), detail)
    if verdict == "not supported yet by LeanForth":
        return cause("not-supported", mask(reason), detail)
    return cause("not-checked", mask(reason), detail)


def refusals(declarations):
    return [d for d in declarations if d.get("verdict") in
            ("rejected", "not supported yet by LeanForth", "not checked")]


def first_refusal(declarations):
    """The first refused line that is not a consequence of an earlier one."""
    lines = refusals(declarations)
    own = [d for d in lines if not d.get("reason", "").startswith("it uses '")]
    return (own or lines or [None])[0]


def stopped_cause(status, stdout, stderr):
    """Why a run without a report stopped."""
    errors = [line[len("error: "):] for line in stdout.splitlines() if line.startswith("error: ")]
    last = errors[-1] if errors else ""
    panic = re.search(r"INTERNAL PANIC: (.*)", stderr)
    if panic:
        return cause("panic", mask(panic[1]), panic[0])
    if "a task waits for what only a task" in last:
        return cause("deadlock", "a task waits below what it needs", last)
    for pattern in NO_CODE:
        found = pattern.search(stderr)
        if found:
            reason = re.search(r"leanforth: the reason: (.*)", stderr)
            return cause("no-code", found[1], f"{found[0]} {reason[1] if reason else ''}".strip())
    if "Lean code that LeanForth cannot" in last:
        return cause("no-code", "(not named)", last)
    if "uncaught exception: " in last:
        return cause("exception", mask(last.split("uncaught exception: ")[1].split(";")[0]), last)
    ended = re.search(r"Gforth ended with status (\d+)", stdout + stderr)
    if ended:
        if ended[1] == "137":
            return cause("limit", "memory (killed by the system)", ended[0])
        return cause("died", ended[0], (stderr.strip().splitlines() or [""])[-1])
    if status == 3:
        return cause("limit", mask(last) or "resource", last)
    if status == 2:
        return cause("not-supported", mask(last) or "(not named)", last)
    if status == 4:
        return cause("malformed", mask(last) or "(not named)", last)
    said = last or (stderr.strip().splitlines() or [""])[-1]
    return cause("died", mask(f"status {status}: {said}" if said else f"status {status}"), said)


# The groups of --compare's report whose constants are not Lean's (elab-report-0.1.schema.json).
OTHER_WAYS = ("otherBinders", "otherProof", "different", "onlyHere", "onlyInLean")


def classify(status, limit, stdout, stderr, lean=None):
    """The verdict of one run of elab: status its exit status, limit the limit that ended it
    ("time", "memory" or None), lean pinned Lean's answer {"status", "messages"} or None."""
    report = report_of(stdout)
    summary, comparison = report["summary"], report["comparison"]
    differ = message_difference(report["messages"], lean["messages"]) if lean else None
    found = {"verdict": "stopped", "cause": None, "messagesDiffer": bool(differ),
             "leanStatus": lean["status"] if lean else None,
             "counts": {k: summary[k] for k in ("accepted", "acceptedAuxiliary", "notProved", "relaxed",
                                                "refused")} if summary else None,
             "times": report["times"]}

    def stopped(why):
        found["cause"] = why
        return found

    if limit:
        return stopped(cause("limit", limit, f"the run was ended at its {limit} limit"))
    if status < 0:
        return stopped(cause("died", f"signal {-status}", (stderr.strip().splitlines() or [""])[-1]))
    if summary and summary.get("status") != status:
        return stopped(cause("died", f"status {status} beside a report of status {summary.get('status')}"))
    if not summary:
        if status == 0:
            return stopped(cause("died", "status 0 without a report"))
        return stopped(stopped_cause(status, stdout, stderr))
    first = first_refusal(report["declarations"])
    if first:
        return stopped(refusal_cause(first))
    if differ and (summary.get("leanErrors") or status not in (0, 7)):
        return stopped(cause("message-differs", differ[0], differ[1]))
    if summary.get("leanErrors"):
        if lean:
            error = next((m for m in report["messages"] if m[0] == "error"), None)
            return stopped(cause("lean-refuses", mask((error[5] if error else "") or ""),
                                 (error[5] if error else "") or ""))
        return stopped(cause("message-differs", "Lean errors, and no answer of Lean's to compare with"))
    if not comparison or "notCompared" in comparison:
        why = comparison["notCompared"] if comparison else "no comparison in the report"
        if status in (0, 4, 7):
            return stopped(cause("not-compared", mask(why), why))
    if status == 0 and summary.get("refused") == 0 and comparison and comparison.get("same") is True:
        found["verdict"] = "equal"
        return found
    if status == 7 and comparison and comparison.get("same") is False:
        groups = [f"{group}" for group in OTHER_WAYS
                  if any(comparison[part][group]["constants"] for part in ("checked", "unsafeOrPartial"))]
        first_names = [n for part in ("checked", "unsafeOrPartial") for g in groups
                       for n in comparison[part][g]["first"]]
        found["verdict"] = "differs"
        found["cause"] = cause("constants-differ", "+".join(groups), ", ".join(first_names[:5]))
        return found
    return stopped(cause("died", f"status {status} without a named cause", stderr.strip()[-300:]))


# ---- One file.

def slug(path):
    return path.replace("/", "%")


def save(file, value):
    file.parent.mkdir(parents=True, exist_ok=True)
    partial = file.with_name(f"{file.name}.{os.getpid()}.{threading.get_ident()}.partial")
    partial.write_text(json.dumps(value, indent=1) + "\n", encoding="utf-8")
    os.replace(partial, file)


def load(file):
    try:
        return json.loads(file.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return None


def current(record, source, options, seconds, memory_mb):
    """Whether a stored record still stands for this file under these limits."""
    if not record or record["source"] != source or record["options"] != options:
        return False
    why = record["cause"]
    if why and why["kind"] == "limit" and why["name"] in ("time", "memory"):
        return record["limits"][why["name"]] >= (seconds if why["name"] == "time" else memory_mb)
    return True


class Survey:
    """One survey's settings: an argparse namespace's, the paths resolved."""
    def __init__(self, args):
        self.mathlib = args.mathlib.resolve()
        self.out = args.out.resolve()
        self.seeds = args.seeds.resolve()
        self.lean = str(pathlib.Path(args.lean_checked).resolve())
        self.gforth = str(pathlib.Path(args.gforth).resolve())
        self.leanforth = args.leanforth.resolve()
        self.args = args
        self.options = mathlib_options(self.mathlib)
        self.version = code_version(self.leanforth, self.gforth, self.seeds)
        self.commit = commit_of(self.leanforth)
        self.folder = self.out / self.version
        prefix = pathlib.Path(self.lean).parent.parent
        self.path = os.pathsep.join([str(prefix / "lib/lean"), *library_path(self.mathlib)])

    def olean(self, path):
        return self.mathlib / ".lake/build/lib/lean" / (path[:-len(".lean")] + ".olean")

    def record_file(self, path):
        return self.folder / "files" / f"{slug(path)}.json"

    def bounded(self, command, env):
        a = self.args
        return parallel_runs.patient_run(
            limited(command, a.nproc, a.nice), start=bounded, cwd=self.mathlib, env=env,
            seconds=a.time, memory_mb=a.memory, free_mb=a.free, poll=a.poll)

    def defines(self):
        return [word for option in self.options for word in ("-D", option)]

    def lean_answer(self, path, source):
        """Pinned Lean's status and messages for path, run once and kept; None when a limit ended
        it; BlockingIOError when the system refused to start it."""
        stored = self.out / "lean" / f"{slug(path)}.json"
        key = digest([source, *self.options, self.lean])
        answer = load(stored)
        if answer and answer["key"] == key:
            return answer
        env = dict(os.environ, LEAN_PATH=self.path, ELAN_HOME=lean_pin.elan_home(self.lean))
        run = self.bounded([self.lean, "--json", *self.defines(), path], env)
        if run.returncode == parallel_runs.REFUSED:
            raise BlockingIOError(NEVER)
        if run.limit or run.returncode < 0:
            return None
        answer = {"key": key, "file": path, "status": run.returncode,
                  "messages": messages(objects(run.stdout)), "stderr": run.stderr[-2000:],
                  "cpu": run.cpu, "wall": run.wall}
        save(stored, answer)
        return answer

    def one(self, path):
        """The record of path, made and stored; None when there is no result."""
        try:
            return None if STOP.is_set() else self.record_of(path)
        except BlockingIOError:
            print(f"{path}: {NEVER}", flush=True)
            return None

    def record_of(self, path):
        source = hashlib.sha256((self.mathlib / path).read_bytes()).hexdigest()
        stored = load(self.record_file(path))
        if self.args.resume and current(stored, source, self.options, self.args.time, self.args.memory):
            return stored
        record = {"file": path, "source": source, "version": self.version, "commit": self.commit,
                  "options": self.options, "limits": {"time": self.args.time, "memory": self.args.memory}}
        if not self.olean(path).is_file():
            record.update(verdict="stopped", cause=cause("not-compared", "Mathlib has no built module file"),
                          messagesDiffer=False, leanStatus=None, counts=None, times=None, status=None,
                          cpu=0.0, wall=0.0, peakMB=0.0)
        else:
            lean = self.lean_answer(path, source)
            env = dict(os.environ, GFORTH=self.gforth, LEANFORTH_SEEDS=str(self.seeds))
            env.pop("LEAN_PATH", None)
            run = self.bounded([str(self.leanforth), "elab", *self.defines(), "--seeds", str(self.seeds),
                                "--lean-path", self.path, "--times", "--json",
                                "--compare", str(self.olean(path)), path], env)
            if STOP.is_set():
                print(f"{path}: interrupted", flush=True)
                return None
            if run.returncode == parallel_runs.REFUSED:
                raise BlockingIOError(NEVER)
            logs = self.folder / "logs"
            logs.mkdir(parents=True, exist_ok=True)
            (logs / f"{slug(path)}.out").write_text(run.stdout, encoding="utf-8")
            (logs / f"{slug(path)}.err").write_text(run.stderr, encoding="utf-8")
            record.update(classify(run.returncode, run.limit, run.stdout, run.stderr, lean))
            record.update(status=run.returncode, cpu=run.cpu, wall=run.wall, peakMB=run.peak)
        save(self.record_file(path), record)
        why = record["cause"]
        print(f"{path}: {record['verdict']}" + (f": {why['kind']}: {why['name']}" if why else "") +
              f" ({record['wall']:.0f} s)", flush=True)
        return record


# ---- The report.

def seconds_of(record, part=None):
    """(processor, wall) seconds of --times's part, or of all of them; None without --times."""
    if not record.get("times"):
        return None
    lines = [t for t in record["times"] if part in (None, t["part"])]
    if not lines:
        return None
    return sum(t["cpuMs"] for t in lines) / 1e3, sum(t["wallMs"] for t in lines) / 1e3


def sum_median(values):
    return {"files": len(values), "sum": round(sum(values), 1),
            "median": round(statistics.median(values), 1) if values else 0.0}


def parts_of(records):
    table = {}
    for part in (*PARTS, None):
        times = [s for s in (seconds_of(r, part) for r in records) if s]
        table[part or "all"] = {"cpu": sum_median([c for c, _ in times]),
                                "wall": sum_median([w for _, w in times])}
    return table


def slowest(records, count=10):
    timed = [(r["cpu"], r["wall"], r["peakMB"], r["file"]) for r in records if r.get("status") is not None]
    return [{"file": f, "cpu": round(c, 1), "wall": round(w, 1), "peakMB": round(m)}
            for c, w, m, f in sorted(timed, reverse=True)[:count]]


def causes(records):
    """The causes by frequency, then kind and name; an example file for each."""
    groups = {}
    for r in records:
        if r["cause"]:
            groups.setdefault((r["cause"]["kind"], r["cause"]["name"]), []).append(r)
    return [{"kind": kind, "name": name, "files": len(found),
             "example": min(found, key=lambda r: r["cpu"])["file"],
             "detail": min(found, key=lambda r: r["cpu"])["cause"]["detail"]}
            for (kind, name), found in sorted(groups.items(), key=lambda g: (-len(g[1]), g[0]))]


def estimate(records, sets, totals, jobs):
    """Hours for all files of Mathlib with a declaration, from the records of each of sets: the
    mean processor seconds of a run (all runs, a stopped one costing what it cost) times the
    files."""
    by_file = {r["file"]: r for r in records}
    found = []
    for name in sets:
        ran = [by_file[p] for p in sets[name] if p in by_file and by_file[p].get("status") is not None]
        for basis, part in (("all runs", ran), ("runs equal to Lean's", [r for r in ran if r["verdict"] == "equal"])):
            if not part:
                continue
            cpu = statistics.mean(r["cpu"] for r in part) * totals.get("with-declarations", 0)
            found.append({"set": name, "basis": basis, "files": len(part), "of": len(sets[name]),
                          "meanCpuSeconds": round(statistics.mean(r["cpu"] for r in part), 1),
                          "cpuHours": round(cpu / 3600, 1), "wallHoursAtJobs": round(cpu / 3600 / jobs, 1),
                          "jobs": jobs})
    return found


def report(records, paths, sets, totals, meta):
    """The report's data; sets holds the sets that were chosen, no other."""
    ran = {r["file"] for r in records}
    verdicts = {v: sum(r["verdict"] == v for r in records) for v in ("equal", "differs", "stopped")}
    lean_known = [r for r in records if r.get("leanStatus") is not None]
    return {
        "format": FORMAT, "version": FORMAT_VERSION, **meta,
        "mathlib": totals, "chosen": len(paths), "ran": len(ran),
        "notRun": [p for p in paths if p not in ran],
        "verdicts": verdicts,
        "perSet": {name: {"of": len(sets[name]), "ran": sum(p in ran for p in sets[name]),
                          "equal": sum(r["verdict"] == "equal" and r["file"] in set(sets[name]) for r in records)}
                   for name in sets},
        "equalWithOtherMessages": [r["file"] for r in records if r["verdict"] == "equal" and r["messagesDiffer"]],
        "equalNotProved": [r["file"] for r in records
                           if r["verdict"] == "equal" and r["counts"]["notProved"]],
        "leanRuns": {"files": len(lean_known), "status0": sum(r["leanStatus"] == 0 for r in lean_known)},
        "causes": causes(records), "parts": parts_of(records), "slowest": slowest(records),
        "estimate": estimate(records, sets, totals, meta["jobs"]),
        "peakMB": round(max((r.get("peakMB", 0) for r in records), default=0)),
    }


def report_text(data):
    v = data["verdicts"]
    lines = [
        f"Mathlib survey: LeanForth {data['commit']} (version {data['codeVersion']}), options "
        f"{' '.join(data['options'])}",
        f"Mathlib's files: {data['mathlib'].get('files', '?')}; without any declaration (not in the sample): "
        f"{data['mathlib'].get('without-declarations', '?')}",
        f"run: {data['ran']} of the {data['chosen']} files chosen ({data['selection']}); "
        f"limits {data['limits']['time']} s and {data['limits']['memory']} MB a run, {data['jobs']} at a time",
        "not run: " + (f"{len(data['notRun'])} chosen files without a result; " if data["notRun"] else "") +
        "the rest of the sample and of Mathlib; Mathlib's linter options",
        "",
        f"equal to Lean's: {v['equal']}; accepted, constants differ: {v['differs']}; stopped: {v['stopped']}",
    ]
    for name, s in data["perSet"].items():
        lines.append(f"  set {name}: {s['ran']} of {s['of']} run, {s['equal']} equal")
    if data["equalWithOtherMessages"]:
        lines.append(f"  equal, but Lean's messages differ: {len(data['equalWithOtherMessages'])} "
                     f"(first {data['equalWithOtherMessages'][0]})")
    if data["equalNotProved"]:
        lines.append(f"  equal, with a declaration NOT PROVED: {len(data['equalNotProved'])} "
                     f"(first {data['equalNotProved'][0]})")
    lines.append(f"pinned Lean, same options: {data['leanRuns']['status0']} of {data['leanRuns']['files']} "
                 "files end with status 0")
    lines += ["", "what stops the others, most frequent first (files, cause, example):"]
    for c in data["causes"]:
        lines.append(f"  {c['files']:4}  {c['kind']}: {c['name']}")
        lines.append(f"        e.g. {c['example']}")
    if not data["causes"]:
        lines.append("  nothing")
    lines += ["", "seconds in the parts of --times, processor (wall), over the files that gave them:",
              f"  {'part':26}{'files':>6}{'sum':>18}{'median':>16}"]
    for part, t in data["parts"].items():
        if t["cpu"]["files"]:
            total = f"{t['cpu']['sum']} ({t['wall']['sum']})"
            median = f"{t['cpu']['median']} ({t['wall']['median']})"
            lines.append(f"  {part:26}{t['cpu']['files']:6}{total:>18}{median:>16}")
    lines += ["", "slowest runs (processor s, wall s, peak MB), the whole process:"]
    lines += [f"  {s['cpu']:8}{s['wall']:8}{s['peakMB']:7}  {s['file']}" for s in data["slowest"]]
    lines += ["", f"all {data['mathlib'].get('with-declarations', '?')} files with a declaration, estimated as "
              "(mean processor seconds of a set's runs) x (files); the load of this machine is in the wall times "
              "only; a run that stopped cost less than a full check will, so this is low while files stop:"]
    lines += [f"  set {e['set']}, {e['basis']} ({e['files']} of {e['of']}): {e['meanCpuSeconds']} s a file, "
              f"{e['cpuHours']} CPU h, {e['wallHoursAtJobs']} h at {e['jobs']} at a time"
              for e in data["estimate"]]
    return "\n".join(lines) + "\n"


def write_report(survey, paths, sets, totals, selection):
    records = [r for r in (load(survey.record_file(p)) for p in paths) if r]
    a = survey.args
    data = report(records, paths, sets, totals, {
        "commit": survey.commit, "codeVersion": survey.version, "options": survey.options,
        "selection": selection, "jobs": a.jobs, "limits": {"time": a.time, "memory": a.memory}})
    save(survey.folder / "report.json", data)
    text = report_text(data)
    (survey.folder / "report.txt").write_text(text, encoding="utf-8")
    return text


# ---- The command.

def arguments(argv):
    parser = argparse.ArgumentParser(description="A survey of Mathlib's source files through elab.")
    parser.add_argument("--mathlib", type=pathlib.Path, required=True, help="a built Mathlib checkout")
    parser.add_argument("--make-sample", action="store_true", help="write the sample and stop")
    parser.add_argument("--sample", type=pathlib.Path, default=SAMPLE)
    parser.add_argument("--out", type=pathlib.Path, help="the folder of the results")
    parser.add_argument("--set", choices=(*SETS, "all"), default="size")
    parser.add_argument("--spread", type=int, default=0, help="N files evenly spaced over those chosen")
    parser.add_argument("--limit", type=int, default=0, help="the first N of those chosen")
    parser.add_argument("--jobs", type=int, default=3)
    parser.add_argument("--resume", action="store_true")
    parser.add_argument("--report-only", action="store_true")
    parser.add_argument("--time", type=float, default=1800, help="seconds a run")
    parser.add_argument("--memory", type=float, default=8000, help="MB a run")
    parser.add_argument("--free", type=float, default=3500, help="MB free before another run starts")
    parser.add_argument("--nproc", type=int, default=1200, help="ulimit -u of a run")
    parser.add_argument("--nice", type=int, default=5)
    parser.add_argument("--poll", type=float, default=0.5, help=argparse.SUPPRESS)
    parser.add_argument("--seeds", type=pathlib.Path, default=os.environ.get("LEANFORTH_SEEDS"))
    parser.add_argument("--lean", help="pinned Lean (default $LEAN, else this checkout's)")
    parser.add_argument("--gforth", default=os.environ.get("GFORTH"), help="gforth-fast")
    parser.add_argument("--leanforth", type=pathlib.Path, default=ROOT / "bin/leanforth")
    args = parser.parse_args(argv)
    if not args.make_sample:
        for name in ("out", "seeds", "gforth"):
            if not getattr(args, name):
                parser.error(f"--{name} is needed")
    if args.jobs < 1:
        parser.error("--jobs is at least 1")
    return args


def main(argv=None):
    args = arguments(argv)
    if not (args.mathlib / "Mathlib").is_dir():
        print(f"mathlib-survey: no Mathlib folder in {args.mathlib}", file=sys.stderr)
        return 3
    if args.make_sample:
        text = sample_text(mathlib_files(args.mathlib))
        args.sample.write_text(text, encoding="utf-8")
        sets, totals = read_sample(text)
        print(f"{args.sample}: {totals['files']} files, {totals['without-declarations']} without a "
              f"declaration; {len(sets['size'])} by size, {len(sets['folder'])} by folder")
        return 0
    if not args.sample.is_file():
        print(f"mathlib-survey: no sample {args.sample} (--make-sample)", file=sys.stderr)
        return 3
    sets, totals = read_sample(args.sample.read_text(encoding="utf-8"))
    paths = chosen(sets, args.set, args.spread, args.limit)
    selection = f"set {args.set}" + (f", {args.spread} spread" if args.spread else "") + \
        (f", first {args.limit}" if args.limit else "")
    args.lean_checked = lean_pin.pinned_lean(args.lean)
    survey = Survey(args)
    if not args.report_only:
        before = {number: signal.signal(number, interrupted)
                  for number in (signal.SIGINT, signal.SIGTERM, signal.SIGHUP)}
        print(f"{len(paths)} files, {args.jobs} at a time; results in {survey.folder}", flush=True)
        try:
            for _ in parallel_runs.run_all(paths, jobs=args.jobs, run=survey.one):
                pass
        finally:
            for number, handler in before.items():
                signal.signal(number, handler)
    names = SETS if args.set == "all" else (args.set,)
    print(write_report(survey, paths, {n: sets[n] for n in names}, totals, selection), end="")
    print(f"report: {survey.folder}/report.txt and report.json")
    return 130 if STOP.is_set() else 0


if __name__ == "__main__":
    sys.exit(main())
