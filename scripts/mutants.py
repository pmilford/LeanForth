#!/usr/bin/env python3
"""Planted faults (mutation testing, plan task 1.4.2): make mutants.

Usage (from the repository root):
  python3 scripts/mutants.py [--list FILE] [--root DIR] [--gforth GFORTH]
                             [--only ID,...] [--quick] [--check] [--load [--base REF]]
                             [--timeout SECONDS] [--tmpdir DIR] [--jobs N]

The list (default tests/mutants/faults.toml) holds one [[fault]] table per
planted fault; every *.toml file of the folder faults.d beside it (tests/mutants/faults.d/,
one file per tactic or module: the tactic plug-in design, slice (a1)) is read as part of
the same list, in name order. An id given twice, in one file or in two, a file that does not
parse and a file with anything but [[fault]] tables make the whole list malformed (exit 2):
a fault file is never skipped. Each entry has:
  id          a unique name, lower case, digits and hyphens;
  file        the file the fault changes, relative to the root;
  old         text that must occur in that file exactly once;
  new         its replacement, the fault;
  test        the shell command, run in the copy's root with bash, that
              must catch it, i.e. fail (exit nonzero or time out); $GFORTH
              names the Gforth to use, also exported to the command;
  reason      one line: what the fault breaks and why the test sees it;
  equivalent  optional: why no test can catch it (it behaves exactly as
              the original), so it is expected to survive;
  gap         optional: a known test gap it shows, expected to survive
              until a test is added;
  quick       optional, true: part of the sample that --quick runs.

Every entry's old text is checked first: one that does not occur exactly
once is stale (the code changed under it). Then the root's files are copied
into a new temporary directory outside the root (the pristine copy, never
run in), the copy that faults run in is made from it, and every distinct test
command runs once on the unchanged copy, which it must pass. Then each fault
in turn is written into the copy, the changed file checked to still load (a
Forth file on its own and silently, as make smoke requires; a Python file
must parse), its test run, and the file restored. The
working tree itself is only ever read: its files are listed and hashed
before and after, and any change stops the run with exit status 3.

After every test, a control's or a fault's, the copy is compared with the
pristine copy, every file, folder and link of it (content, mode, link
target), and the test's scratch folder ($LF_TEST_SCRATCH) and temporary
folder ($TMPDIR, one per copy) are emptied: the next test always starts
from the pristine state (2026-11-20: a fault's test wrote a run record over
tests/reference/composition.ndjson of the copy, and the 681 faults after it
ran against that). A copy that differs is rebuilt from the pristine copy. A
test that changed or removed a file of the copy (a file of the root; the
fault's own file is restored first) is an error of that test: the fault
is reported as CHANGED THE COPY whatever its verdict, and a control that
does so fails the controls. New files a test left in the copy are only
named, in a note, and removed with the rebuild.

Each fault is reported as caught or survived. The run fails (exit 1) when
an entry is stale, a changed file does not load (the test would then prove
nothing), a fault expected to be caught survives, a fault
listed as equivalent or as a gap is caught (the list must then be
corrected), or a fault's test changed its copy. Exit 2 means the list is
malformed, a test failed on (or changed) the unchanged copy, or the
temporary directory would lie inside the root.
An entry is stale too when its test names a file of tests/ or scripts/ that is not there.
--check only validates the list and looks for stale entries, running
nothing. --quick runs the faults marked quick (every entry is still checked
for staleness); --only runs the named ones.

--load says which faults' changed files no longer load, without running any test: each chosen
fault is written into a copy of the tree, the changed file loaded as above (the very check that
makes a run say BROKEN) and restored, --jobs at a time, and each one that does not load is
named (exit 1). A file that does not load unchanged either is said so (exit 2). Files that are
neither Forth nor Python have no such check and are counted apart. --only and --quick limit it
as they limit a run; --base REF limits it to the faults the branch touched, those whose file,
old or new text is not what the list had at the merge base of REF and HEAD (the working tree's
list counts, a commit or not). With --check, both are done. scripts/pre-tier.sh runs it so.

--jobs N (default $LEANFORTH_TEST_JOBS, else min(4, cores), as tests/support/parallel_runs.py;
`ulimit -u 1200` holds for four) runs N faults at once, each in a copy of the tree of its own
(the pristine copy, copied N times, each with a scratch and a temporary folder of its own); the
controls run once, on the first copy; the results are printed in the listed order, so the
output and the exit status are those of --jobs 1. A fault's test must not write a fixed file
outside its copy (use LF_TEST_SCRATCH), or two runs at once could meet, nor any file inside it.

A fault's test must not name the machine-local toolchain folder .tools/: a relative path of it
exists only in the main checkout (a worktree has none); use $GFORTH and $LEAN. --check fails
for such a test.

The history rule (plan 9.4.8j; the s1-synth review's B1, where one commit
overwrote 13 faults' replacement texts so that their files no longer
loaded, unnoticed): a commit may change the file, the original text (old)
or the replacement text (new) of a fault that existed before it only when
its message names that fault's id (review reuse-out-2 L2: re-targeting a
fault is as much a change as rewriting it). --check also reads every commit
of BASE..HEAD (--base, default main: the branch's own commits; none on main
itself) that changed the list and fails for each such change without the id
in its message; --history checks only this, for make test. A merge counts
only for a text that differs from every parent's. A list that does not
parse hides nothing: a commit is compared with the nearest version before
it that parses (first parents), so breaking the list in one commit and
repairing it, changed, in the next still needs the name. The rule is not
retroactive: a commit whose own scripts/mutants.py predates it (has no
RETARGET_RULE line) is held only to naming changes of new, as it was then.
A commit of the range that did not name a fault it changed is named
afterwards by a later commit of the range whose message holds both the
earlier commit's first 12 hex digits and the fault's id (slice S1's fix
round, 2026-12-19: history is never rewritten, and the reviews cite those
commits): the change is then named, by the commit that took it over.
"""
import argparse
import contextlib
import hashlib
import os
import re
import shlex
import shutil
import signal
import stat
import subprocess
import sys
import tempfile
import threading
import time
import tomllib
import uuid
import queue
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tests" / "support"))
sys.path.insert(0, str(ROOT / "scripts"))
import gforth_pin  # noqa: E402
import parallel_runs  # noqa: E402  (run_all: side-by-side runs, results in order; job_count)
from core_limit import no_core_dumps  # noqa: E402
DEFAULT_LIST = "tests/mutants/faults.toml"
FAULTS_DIR = "faults.d"   # beside the list: each *.toml in it is part of the list
REQUIRED = ("id", "file", "old", "new", "test", "reason")
OPTIONAL = ("equivalent", "gap", "quick")
ID = re.compile(r"^[a-z0-9][a-z0-9-]*$")
# Directories never copied: version control, the local toolchains (linked
# instead when present, see copy_tree), agents' scratch files and make's
# shared results (build/, ignored by git; review L3 of speed-lf).
SKIPPED = {".git", ".tools", ".claude", "__pycache__", ".profiling", "build"}
# Environment variables of an enclosing make that must not reach a test.
MAKE_VARIABLES = ("MAKEFLAGS", "MAKELEVEL", "MFLAGS", "MAKEOVERRIDES")


class ListError(Exception):
    """The fault list is malformed."""


def text_field(fault, key, where, single_line=False):
    value = fault[key]
    if not isinstance(value, str) or (key != "new" and not value):
        raise ListError(f"{where}: {key} must be a non-empty string")
    if single_line and "\n" in value:
        raise ListError(f"{where}: {key} must be one line")
    return value


def check_fault(fault, index, seen, origin="the list"):
    """Check one entry; SEEN maps each id met so far to the file that gave it."""
    where = f"{origin}: fault {index + 1}"
    if not isinstance(fault, dict):
        raise ListError(f"{where}: not a table")
    unknown = set(fault) - set(REQUIRED) - set(OPTIONAL)
    missing = [key for key in REQUIRED if key not in fault]
    if unknown or missing:
        raise ListError(f"{where}: unknown keys {sorted(unknown)}, missing {missing}")
    ident = text_field(fault, "id", where, True)
    where = f"{origin}: fault {ident}"
    if not ID.match(ident):
        raise ListError(f"{where}: id must be lower case, digits and hyphens")
    if ident in seen:
        raise ListError(f"{where}: id must be unique; {seen[ident]} gives it too")
    seen[ident] = origin
    name = text_field(fault, "file", where, True)
    if name.startswith("/") or ".." in Path(name).parts:
        raise ListError(f"{where}: file must be a path inside the root")
    if text_field(fault, "old", where) == text_field(fault, "new", where):
        raise ListError(f"{where}: new must differ from old")
    text_field(fault, "test", where, True)
    text_field(fault, "reason", where, True)
    for key in ("equivalent", "gap"):
        if key in fault:
            text_field(fault, key, where, True)
    if "equivalent" in fault and "gap" in fault:
        raise ListError(f"{where}: equivalent and gap exclude each other")
    if not isinstance(fault.get("quick", False), bool):
        raise ListError(f"{where}: quick must be true or false")


def list_files(path):
    """The files of the fault list at PATH: PATH, then each *.toml of the faults.d folder beside
    it, in name order."""
    path = Path(path)
    folder = path.parent / FAULTS_DIR
    return [path] + (sorted(folder.glob("*.toml")) if folder.is_dir() else [])


def load_list(path):
    """The validated list of faults (dicts) in the TOML file at path and the files of the
    faults.d folder beside it, as one list (ListError on any malformed file or a repeated id)."""
    seen, faults = {}, []
    for name in list_files(path):
        try:
            with open(name, "rb") as handle:
                data = tomllib.load(handle)
        except (OSError, tomllib.TOMLDecodeError) as error:
            raise ListError(f"{name}: {error}") from error
        if set(data) != {"fault"} or not isinstance(data["fault"], list):
            raise ListError(f"{name}: expected only [[fault]] tables")
        for index, fault in enumerate(data["fault"]):
            check_fault(fault, index, seen, str(name))
        faults += data["fault"]
    return faults


def git_text(root, *args):
    """Git's output in root, or None when git fails (no repository, an unknown revision)."""
    try:
        run = subprocess.run(["git", "-C", str(root), *args], capture_output=True, text=True,
                             timeout=120)
    except (OSError, subprocess.TimeoutExpired):
        return None
    return run.stdout if run.returncode == 0 else None


def replacements(text):
    """{id: (file, old, new)} of a fault list's text; None when it does not parse."""
    try:
        faults = tomllib.loads(text or "").get("fault", [])
    except tomllib.TOMLDecodeError:
        return None
    return {f["id"]: (f.get("file"), f.get("old"), f.get("new"))
            for f in faults if isinstance(f, dict) and "id" in f}


# The marker of the file/old/new rule (review reuse-out-2 L2), read in each commit's own copy.
RETARGET_RULE = "a fault's file, old and new text are all named when they change"


def judged_whole(root, commit):
    """Whether commit is held to the whole rule (file, old and new): its tree's
    scripts/mutants.py states it, or it has no such file (a repository of its own)."""
    text = git_text(root, "show", f"{commit}:scripts/mutants.py")
    return text is None or RETARGET_RULE in text


def list_names_at(root, list_name, commit):
    """The fault list's files in COMMIT's tree: LIST_NAME and its faults.d folder's *.toml."""
    folder = str(Path(list_name).parent / FAULTS_DIR)
    listed = git_text(root, "ls-tree", "--name-only", f"{commit}:{folder}") or ""
    return [list_name] + [f"{folder}/{n}" for n in sorted(listed.split()) if n.endswith(".toml")]


def replacements_at(root, list_name, commit):
    """replacements() of the whole list (all its files) at COMMIT, or None when a file does not
    parse. A fault that moves from one file to another keeps its id, so it is compared as one."""
    found = {}
    for name in list_names_at(root, list_name, commit):
        part = replacements(git_text(root, "show", f"{commit}:{name}"))
        if part is None:
            return None
        found.update(part)
    return found


def parsed_before(root, list_name, commit, limit=200):
    """replacements() of the list at commit, or at the nearest first-parent ancestor whose list
    parses ({} when none within limit commits, or no list there)."""
    for _ in range(limit):
        found = replacements_at(root, list_name, commit)
        if found is not None:
            return found
        parent = (git_text(root, "rev-parse", "--verify", "--quiet", f"{commit}^") or "").strip()
        if not parent:
            return {}
        commit = parent
    return {}


def names_fault(message, ident):
    """Whether a commit message names the fault ident (as a whole id, not inside another)."""
    return re.search(r"(?<![a-z0-9-])" + re.escape(ident) + r"(?![a-z0-9-])", message) is not None


def named_later(messages, commit, ident):
    """Whether a commit message of the range holds commit's first 12 hex digits and names the
    fault ident: an earlier commit's unnamed change, named afterwards."""
    return any(commit[:12] in message and names_fault(message, ident) for message in messages)


def unnamed_replacements(root, list_name, base):
    """[(commit, id)] for every commit of BASE..HEAD that changed the file, old or new text of a
    fault that existed before it without naming the fault in its message. A commit whose list
    does not parse is skipped; the next one is compared with the last list before it that
    parses."""
    folder = str(Path(list_name).parent / FAULTS_DIR)
    listing = git_text(root, "log", "--format=%H %P", f"{base}..HEAD", "--", list_name, folder)
    messages = (git_text(root, "log", "--format=%B%x00", f"{base}..HEAD") or "").split("\0")
    problems = []
    for line in (listing or "").splitlines():
        commit, *parents = line.split()
        after = replacements_at(root, list_name, commit)
        if after is None:
            continue
        before = [parsed_before(root, list_name, p) for p in parents]
        if not judged_whole(root, commit):
            after = {k: v[2] for k, v in after.items()}
            before = [{k: v[2] for k, v in b.items()} for b in before]
        message = git_text(root, "log", "-1", "--format=%B", commit) or ""
        for ident, new in sorted(after.items()):
            olds = [b[ident] for b in before if ident in b]
            if olds and all(old != new for old in olds) and not names_fault(message, ident) \
                    and not named_later(messages, commit, ident):
                problems.append((commit[:12], ident))
    return problems


def history_problems(root, list_path, base):
    """The history rule's failures, printed; their number."""
    try:
        name = str(list_path.resolve().relative_to(root))
    except ValueError:
        return 0
    problems = unnamed_replacements(root, name, base)
    for commit, ident in problems:
        print(f"{'REPLACED UNNAMED':<34} {ident:<44} commit {commit} changes its file, old or "
              f"new text without naming it")
    return len(problems)


# A relative .tools/ path (or one under $PWD): it exists only in the main checkout, never in a
# linked checkout's copy of the tree, so such a fault's control fails there (2026-11-19, a tier).
TOOLS_PATH = re.compile(r"""(?:^|[\s"'=:(;|&]|\$\{?PWD\}?/)(?:\./)?\.tools/""")


def tools_path_faults(faults):
    """The ids of the faults whose test command names a relative .tools/ path."""
    return [f["id"] for f in faults if TOOLS_PATH.search(f["test"])]


def expected(fault):
    """'caught', or why the fault is expected to survive."""
    if "equivalent" in fault:
        return "known equivalent"
    if "gap" in fault:
        return "known gap"
    return "caught"


TEST_FILE = re.compile(r"(?<![\w./-])(?:tests|scripts)/[\w./-]+\.(?:py|fs|sh)\b")


def stale_reason(root, fault):
    """None when the old text occurs exactly once in the file and each test file that the
    test names is there, else why not."""
    path = root / fault["file"]
    try:
        text = path.read_text(encoding="utf-8")
    except OSError:
        return "file missing or unreadable"
    for name in TEST_FILE.findall(fault["test"]):
        if not (root / name).is_file():
            return f"its test names {name}, which is not there"
    count = text.count(fault["old"])
    return None if count == 1 else f"old text found {count} times"


def tree_files(root):
    """The root's files to copy: git's tracked and new, not ignored, files when
    the root is a git checkout, else every file outside SKIPPED."""
    if (root / ".git").exists():
        listing = subprocess.run(
            ["git", "-C", str(root), "ls-files", "-z", "--cached", "--others",
             "--exclude-standard"], capture_output=True, check=True).stdout
        names = [name for name in listing.decode("utf-8").split("\0") if name]
    else:
        names = []
        for directory, subdirectories, files in os.walk(root):
            subdirectories[:] = [d for d in subdirectories if d not in SKIPPED]
            base = Path(directory).relative_to(root)
            names.extend(str(base / name) for name in files)
    return sorted(name for name in set(names)
                  if Path(name).parts[0] not in SKIPPED
                  and (root / name).is_file() and not (root / name).is_symlink())


def copy_tree(root, target):
    """Copy the root's files into target. A .tools directory or link in the
    root is linked, not copied, so that a test finds the local toolchains."""
    for name in tree_files(root):
        destination = target / name
        destination.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(root / name, destination)
        shutil.copymode(root / name, destination)
    if (root / ".tools").exists():
        os.symlink((root / ".tools").resolve(), target / ".tools")


def fingerprint(root, names):
    """Content hash and modification time of each named file of the root."""
    result = {}
    for name in sorted(names):
        path = root / name
        data = path.read_bytes()
        result[name] = (hashlib.sha256(data).hexdigest(), path.stat().st_mtime_ns)
    return result


def tree_state(top):
    """{path: entry} of everything under top, by path relative to it: a file's content hash and
    mode, a folder's mode, a link's target (never followed, so the .tools link is one entry)."""
    state = {}
    for directory, subdirectories, files in os.walk(top):
        for name in subdirectories + files:
            path = os.path.join(directory, name)
            info = os.lstat(path)
            mode = stat.S_IMODE(info.st_mode)
            if stat.S_ISLNK(info.st_mode):
                entry = ("link", os.readlink(path))
            elif stat.S_ISREG(info.st_mode):
                try:
                    with open(path, "rb") as handle:
                        entry = ("file", hashlib.file_digest(handle, "sha256").hexdigest(), mode)
                except OSError:
                    entry = ("unreadable file", mode)
            else:
                entry = (stat.S_IFMT(info.st_mode), mode)
            state[os.path.relpath(path, top)] = entry
    return state


def departures(state, pristine):
    """(changed, new): the paths of the pristine state that state changes or lacks, and the
    paths it adds, each sorted."""
    changed = sorted(path for path, entry in pristine.items() if state.get(path) != entry)
    return changed, sorted(set(state) - set(pristine))


CLOCK = 5
# The memory in use, swapped out or not, of each process of a test, in KB: a fault can take away what ends a loop,
# and one such test took 20.6 GB, whereupon the system killed 30 processes of other runs (2026-12-26). It is watched,
# as no `ulimit -v` fits: tests/rt/waits.fs maps 529 GB and uses little of it, pinned Lean wants over 16 GB.
MEMORY = 8 << 20
RUN_MARK = "LF_MUTANT_RUN"      # in the environment of all that a test starts: this run's mark


def marked(mark, proc="/proc"):
    """The folder in proc of each process that has mark in its environment (without /proc, none)."""
    for environ in Path(proc).glob("[0-9]*/environ"):
        try:
            if mark.encode() in environ.read_bytes():
                yield environ.parent
        except OSError:                    # ended meanwhile, or another user's
            pass


def end(process):
    try:
        os.kill(int(process.name), signal.SIGKILL)
    except OSError:                        # ended meanwhile
        pass


def end_left(mark, proc="/proc"):
    """End every process that still has mark in its environment: what a test left behind, also
    in a session of its own, where killpg does not reach it."""
    for process in marked(mark, proc):
        end(process)


def end_group(process):
    """End the process's own group if it still runs: just started, its environment may not show the mark yet."""
    if process.poll() is None:
        with contextlib.suppress(ProcessLookupError):
            os.killpg(process.pid, signal.SIGKILL)


def end_large(mark, done, ended):
    """Until done is set, end each process of the mark that uses more than MEMORY; ended gets its pid."""
    while not done.wait(0.5):
        for process in marked(mark):
            try:
                used = re.findall(r"^Vm(?:RSS|Swap):\s+(\d+)", (process / "status").read_text(errors="replace"), re.M)
            except OSError:
                continue
            if sum(map(int, used)) > MEMORY:
                ended.append(process.name)
                end(process)


def run_test(command, cwd, env, timeout):
    """(exit status or None on timeout, output) of command run with bash. The limit is of
    processor time for each process, so that a busy machine neither fails a control nor counts a
    surviving fault as caught; CLOCK times as much by the clock ends a test that only waits.
    A process that uses more than MEMORY is ended, and the test has failed, whatever its status.
    Nothing that the test started outlives it: a fault may take away the kill it tests."""
    mark = f"{os.getpid()}-{uuid.uuid4().hex}"
    env = dict(env, **{RUN_MARK: f"{env.get(RUN_MARK, '')} {mark}"})
    limited = f"ulimit -t {max(1, int(timeout))}; {command}"
    process = subprocess.Popen(["bash", "-c", limited], cwd=cwd, env=env,
                               stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT, start_new_session=True)
    done, ended = threading.Event(), []
    try:
        threading.Thread(target=end_large, args=(mark, done, ended), daemon=True).start()
        output, _ = process.communicate(timeout=CLOCK * timeout)
        if ended:
            return 137, output + b"\nended: it used more memory than a test may\n"
        return process.returncode, output
    except subprocess.TimeoutExpired:
        for sig, grace in ((signal.SIGTERM, 5), (signal.SIGKILL, None)):
            if sig == signal.SIGKILL:
                end_left(mark)
            try:
                os.killpg(process.pid, sig)
            except ProcessLookupError:
                break
            try:
                output, _ = process.communicate(timeout=grace)
                break
            except subprocess.TimeoutExpired:
                continue
        return None, output or b""
    finally:
        end_left(mark)
        end_group(process)
        done.set()


def tail(output, lines=6):
    text = output.decode("utf-8", "replace")
    return "\n".join("    | " + line for line in parallel_runs.last_lines(text, lines))


def test_environment(gforth):
    env = {key: value for key, value in os.environ.items() if key not in MAKE_VARIABLES}
    strict = str(Path(__file__).resolve().parent / "gforth-strict.sh")
    if gforth != strict:  # tests run Gforth through the exit-status wrapper
        env["LEANFORTH_GFORTH"] = gforth
        gforth = strict
    env["GFORTH"] = gforth
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    return env


def resolve_gforth(root, given):
    if given is None:
        given = str(gforth_pin.local(root / ".tools") or "gforth")
    if "/" in given:
        given = str((Path.cwd() / given).resolve())
    return given


class Slot:
    """A copy of the tree that faults run in, one at a time, with a scratch folder
    ($LF_TEST_SCRATCH) and a temporary folder ($TMPDIR) of its own; reference is the pristine
    copy it is made from and rebuilt from, pristine that copy's tree_state."""

    def __init__(self, work, number, env, reference, pristine):
        self.copy = work / f"tree{number}"
        self.scratch = work / f"scratch{number}"
        self.temporary = work / f"tmp{number}"
        self.reference, self.pristine = reference, pristine
        self.env = dict(env, LF_TEST_SCRATCH=str(self.scratch), TMPDIR=str(self.temporary))
        shutil.copytree(reference, self.copy, symlinks=True)
        self.scratch.mkdir()
        self.temporary.mkdir()

    def settle(self):
        """After a test: the scratch and temporary folders emptied, the copy compared with the
        pristine one and, when it differs, rebuilt from it. (changed, new) as departures()."""
        for folder in (self.scratch, self.temporary):
            shutil.rmtree(folder)
            folder.mkdir()
        changed, new = departures(tree_state(self.copy), self.pristine)
        if changed or new:
            shutil.rmtree(self.copy)
            shutil.copytree(self.reference, self.copy, symlinks=True)
            if departures(tree_state(self.copy), self.pristine) != ([], []):
                raise RuntimeError(f"{self.copy} differs from {self.reference} after a rebuild")
        return changed, new


def named(paths, limit=8):
    """Up to limit of paths, comma separated, and how many more."""
    more = f" and {len(paths) - limit} more" if len(paths) > limit else ""
    return ", ".join(paths[:limit]) + more


def changes_said(changed, new):
    """The lines that say how a test left its copy: none when it left it as it was."""
    lines = []
    if changed:
        lines.append(f"    its test changed or removed files of its copy (rebuilt): {named(changed)}; "
                     "a test may write only to $LF_TEST_SCRATCH or $TMPDIR")
    if new:
        lines.append(f"    note: its test left new files in its copy (removed): {named(new)}")
    return lines


def controls(faults, slot, timeout):
    """Run every distinct test once on the unchanged copy: True when all pass and leave the copy
    as it was."""
    good = True
    for command in dict.fromkeys(fault["test"] for fault in faults):
        status, output = run_test(command, slot.copy, slot.env, timeout)
        changed, new = slot.settle()
        if status != 0:
            good = False
            why = "timed out" if status is None else f"exit {status}"
            print(f"control FAILED ({why}) on the unchanged copy: {command}\n{tail(output)}")
        if changed:
            good = False
            print(f"control FAILED (changed the copy) on the unchanged copy: {command}")
        for line in changes_said(changed, new):
            print(line)
    return good


def load_command(name):
    """A command that fails when the changed file no longer loads on its own
    (a Forth module, silently, as make smoke requires) or parses (Python);
    None for other files."""
    if name.endswith(".fs"):
        return (f'out=$("$GFORTH" {shlex.quote(name)} -e bye 2>&1); status=$?; '
                'printf "%s\\n" "$out"; [ $status = 0 ] && [ -z "$out" ]')
    if name.endswith(".py"):
        return f"python3 -c 'import ast, sys; ast.parse(open(sys.argv[1]).read())' {shlex.quote(name)}"
    return None


@contextlib.contextmanager
def planted(copy, fault):
    """The fault written into the copy while this lasts; then the file as it was."""
    path = copy / fault["file"]
    original = path.read_bytes()
    text = original.decode("utf-8")
    path.write_bytes(text.replace(fault["old"], fault["new"], 1).encode("utf-8"))
    try:
        yield
    finally:
        path.write_bytes(original)


def loads(copy, name, env, timeout):
    """(whether the file name of the copy loads, the output): load_command's check; true of a file
    that has none."""
    command = load_command(name)
    if not command:
        return True, b""
    status, output = run_test(command, copy, env, timeout)
    return status == 0, output


def plant(copy, fault, env, timeout):
    """Write fault into the copy, check that the file still loads, run the
    fault's test and restore the file: (verdict, how, output), the verdict
    'caught', 'survived' or 'broken' (the changed file does not load, so
    the test proves nothing)."""
    with planted(copy, fault):
        good, output = loads(copy, fault["file"], env, timeout)
        if not good:
            return "broken", "no load", output
        status, output = run_test(fault["test"], copy, env, timeout)
    if status is None:
        return "caught", "timeout", output
    return ("caught" if status != 0 else "survived"), f"exit {status}", output


def report(fault, verdict, how, seconds, output, changed=(), new=()):
    """Print one fault's result; True when it is as the list expects. changed and new: the files
    of its copy its test changed or removed, and those it added (Slot.settle)."""
    want = expected(fault)
    if verdict == "broken":
        line = "BROKEN: the change does not load"
    elif changed:
        line = f"CHANGED THE COPY ({verdict})"
    elif verdict == "caught":
        line = "caught" if want == "caught" else f"CAUGHT, listed as {want}"
    else:
        line = f"survived ({want})" if want != "caught" else "SURVIVED"
    print(f"{line:<34} {fault['id']:<44} {how:<8} {seconds:5.1f}s", flush=True)
    good = (verdict != "broken" and not changed
            and (verdict == "caught") == (want == "caught"))
    if not good:
        print(f"    {fault['file']}: {fault['reason']}\n    test: {fault['test']}")
        if verdict != "survived":
            print(tail(output))
    for text in changes_said(list(changed), list(new)):
        print(text)
    return good


def selected(faults, args, stale):
    chosen = [f for f in faults if f["id"] not in stale]
    if args.quick:
        chosen = [f for f in chosen if f.get("quick")]
    if args.only:
        wanted = set(args.only.split(","))
        unknown = wanted - {f["id"] for f in faults}
        if unknown:
            raise ListError(f"--only names unknown faults: {sorted(unknown)}")
        chosen = [f for f in chosen if f["id"] in wanted]
    return chosen


def inside(path, root):
    try:
        path.resolve().relative_to(root.resolve())
        return True
    except ValueError:
        return False


def make_slots(reference, work, env, count):
    """COUNT copies of the pristine copy REFERENCE, each a Slot: faults run side by side each in a
    copy of its own."""
    pristine = tree_state(reference)
    return [Slot(work, number, env, reference, pristine) for number in range(count)]


def run_in_a_slot(slots, timeout):
    """( fault -- (verdict, how, output, seconds, changed, new) ): plant a fault in whichever copy
    is free, and settle that copy before it is free again (Slot.settle)."""
    free = queue.Queue()
    for slot in slots:
        free.put(slot)

    def run(fault):
        slot = free.get()
        try:
            started = time.monotonic()
            try:
                verdict, how, output = plant(slot.copy, fault, slot.env, timeout)
            finally:
                changed, new = slot.settle()
            return verdict, how, output, time.monotonic() - started, changed, new
        finally:
            free.put(slot)
    return run


def temporary_base(root, args):
    """The folder the copies are made in, or None (said) when it lies inside the root."""
    base = Path(args.tmpdir) if args.tmpdir else Path(tempfile.gettempdir())
    if inside(base, root):
        print(f"refused: the temporary directory {base} lies inside the root {root}")
        return None
    return base


def load_in_a_copy(copies, env, timeout):
    """( fault -- (verdict, output) ): load the fault's changed file in whichever copy is free:
    "loads", "broken", or "unchanged" when the file does not load without the fault either."""
    free = queue.Queue()
    for copy in copies:
        free.put(copy)

    def run(fault):
        copy = free.get()
        try:
            with planted(copy, fault):
                good, output = loads(copy, fault["file"], env, timeout)
            if good:
                return "loads", output
            good, unchanged = loads(copy, fault["file"], env, timeout)
            return ("broken", output) if good else ("unchanged", unchanged)
        finally:
            free.put(copy)
    return run


def run_loads(root, chosen, args):
    """Load each chosen fault's changed file, args.jobs at once: the exit status."""
    checked = [fault for fault in chosen if load_command(fault["file"])]
    base = temporary_base(root, args)
    if base is None:
        return 2
    found = {"broken": [], "unchanged": []}
    started = time.monotonic()
    if checked:
        work = Path(tempfile.mkdtemp(prefix="leanforth-mutants-", dir=base))
        try:
            copies = [work / f"tree{number}" for number in range(max(1, min(args.jobs, len(checked))))]
            for copy in copies:
                copy.mkdir()
                copy_tree(root, copy)
            env = test_environment(resolve_gforth(root, args.gforth))
            run = load_in_a_copy(copies, env, args.timeout)
            for fault, (verdict, output) in zip(checked, parallel_runs.run_all(checked, len(copies), run)):
                if verdict == "loads":
                    continue
                found[verdict].append(fault["id"])
                line = "BROKEN: the change does not load" if verdict == "broken" else "UNCHANGED DOES NOT LOAD"
                print(f"{line:<34} {fault['id']:<44} {fault['file']}\n{tail(output)}", flush=True)
        finally:
            shutil.rmtree(work, ignore_errors=True)
    print(f"mutants: {len(checked)} changed files loaded in {time.monotonic() - started:.1f}s, "
          f"{len(chosen) - len(checked)} with no load check (neither Forth nor Python)")
    for verdict, what in (("broken", "do not load"), ("unchanged", "are of a file that does not load unchanged")):
        if found[verdict]:
            print(f"mutants: {len(found[verdict])} faults {what}: {', '.join(found[verdict])}")
    return 2 if found["unchanged"] else 1 if found["broken"] else 0


def touched(root, list_path, faults, base):
    """The faults whose file, old or new text is not what the list had at the merge base of BASE
    and HEAD: those new on the branch or changed (ListError when git cannot say)."""
    merge = (git_text(root, "merge-base", base, "HEAD") or "").strip()
    if not merge:
        raise ListError(f"--base {base}: no merge base with HEAD")
    before = parsed_before(root, str(list_path.resolve().relative_to(root)), merge)
    return [f for f in faults if before.get(f["id"]) != (f["file"], f["old"], f["new"])]


def run_faults(root, chosen, args):
    """Plant each chosen fault in a temporary copy: (exit status, counts). With args.jobs above 1
    that many copies are made and the faults run side by side, but the results are reported in
    the listed order, as a serial run reports them; the controls run once, on the first copy."""
    gforth = resolve_gforth(root, args.gforth)
    env = test_environment(gforth)
    base = temporary_base(root, args)
    if base is None:
        return 2, None
    work = Path(tempfile.mkdtemp(prefix="leanforth-mutants-", dir=base))
    try:
        reference = work / "pristine"   # never run in: each copy is made and rebuilt from it
        reference.mkdir()
        copy_tree(root, reference)
        # The tests' scratch files (tests/support/scratch.fs) go to each copy's own folder.
        slots = make_slots(reference, work, env, max(1, min(args.jobs, len(chosen))))
        if not controls(chosen, slots[0], args.timeout):
            return 2, None
        counts = {"caught": 0, "known equivalent": 0, "known gap": 0, "unexpected": 0,
                  "changed": 0}
        results = parallel_runs.run_all(chosen, len(slots), run_in_a_slot(slots, args.timeout))
        for fault, (verdict, how, output, seconds, changed, new) in zip(chosen, results):
            counts["changed"] += bool(changed)
            if not report(fault, verdict, how, seconds, output, changed, new):
                counts["unexpected"] += 1
            elif verdict == "caught":
                counts["caught"] += 1
            else:
                counts[expected(fault)] += 1
        return (1 if counts["unexpected"] else 0), counts
    finally:
        shutil.rmtree(work, ignore_errors=True)


def summary(chosen, counts, stale):
    survived = counts["known equivalent"] + counts["known gap"]
    print(f"mutants: {len(chosen)} run, {counts['caught']} caught, {survived} survived as "
          f"listed ({counts['known equivalent']} known equivalent, "
          f"{counts['known gap']} known gaps), {counts['unexpected']} not as listed "
          f"({counts['changed']} changed their copy), {len(stale)} stale")


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--list", default=None)
    parser.add_argument("--root", default=str(ROOT))
    parser.add_argument("--gforth", default=os.environ.get("GFORTH"))
    parser.add_argument("--only", default=None)
    parser.add_argument("--quick", action="store_true")
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--history", action="store_true")
    parser.add_argument("--load", action="store_true",
                        help="only load each chosen fault's changed file, and name those that do not")
    parser.add_argument("--base", help="the history rule's base (default main); with --load, also: "
                                       "only the faults the branch touched since it")
    parser.add_argument("--jobs", type=int, default=parallel_runs.job_count(),
                        help="faults run at once, each in a copy of its own (default: "
                             "$LEANFORTH_TEST_JOBS, else min(4, cores))")
    parser.add_argument("--timeout", type=float, default=120.0)
    parser.add_argument("--tmpdir", default=None)
    args = parser.parse_args(argv)
    no_core_dumps()   # a planted fault may crash the engine it runs on
    root = Path(args.root).resolve()
    list_path = Path(args.list) if args.list else root / DEFAULT_LIST
    try:
        faults = load_list(list_path)
    except ListError as error:
        print(f"bad fault list: {error}")
        return 2
    since = args.base or "main"
    if args.history:
        unnamed = history_problems(root, list_path, since)
        print(f"mutants: {len(faults)} entries, {unnamed} replacement texts changed unnamed "
              f"since {since}")
        return 1 if unnamed else 0
    stale = {}
    for fault in faults:
        why = stale_reason(root, fault)
        if why:
            stale[fault["id"]] = why
            print(f"{'STALE':<34} {fault['id']:<44} {fault['file']}: {why}")
    checked = 0
    if args.check:
        unnamed = history_problems(root, list_path, since)
        tools = tools_path_faults(faults)
        for ident in tools:
            print(f"{'TOOLS PATH':<34} {ident:<44} its test names a relative .tools/ path; "
                  f"use $GFORTH or $LEAN")
        print(f"mutants: {len(faults)} entries, {len(stale)} stale, {unnamed} replacement texts "
              f"changed unnamed since {since}, {len(tools)} tests naming .tools/")
        checked = 1 if stale or unnamed or tools else 0
        if not args.load:
            return checked
    try:
        chosen = selected(faults, args, stale)
        if args.load and args.base:
            chosen = touched(root, list_path, chosen, args.base)
    except (ListError, ValueError) as error:
        print(f"bad arguments: {error}")
        return 2
    before = fingerprint(root, set(tree_files(root)))
    if args.load:
        status, counts = run_loads(root, chosen, args), None
        status = max(status, checked, 1 if stale else 0)
    else:
        status, counts = run_faults(root, chosen, args)
    after = fingerprint(root, set(tree_files(root)))
    if after != before:
        changed = sorted(n for n in set(before) | set(after) if before.get(n) != after.get(n))
        print(f"FAILED: the working tree changed during the run: {', '.join(changed)}")
        return 3
    if counts is None:
        return status
    summary(chosen, counts, stale)
    return 1 if status or stale else 0


if __name__ == "__main__":
    sys.exit(main())
