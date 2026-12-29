#!/usr/bin/env python3
"""A survey of Mathlib's own source files, or of another library's that imports Mathlib, through
bin/leanforth elab (slice S1 of "Mathlib at scale"; a developer's tool, not product code): each
file of a fixed sample is elaborated and checked by LeanForth, compared with the library's built
module file and with pinned Lean's own run, and the report says what stops the files that are not
equal to Lean's, most frequent first.

  python3 scripts/mathlib-survey.py --mathlib DIR --make-sample
  python3 scripts/mathlib-survey.py --mathlib DIR --out DIR --seeds DIR --lean LEAN --gforth GFORTH
      [--set size|folder|all] [--spread N] [--limit N] [--jobs 3] [--resume] [--report-only]
      [--time 1800] [--memory 8000] [--free 5500] [--one-run]
  python3 scripts/mathlib-survey.py --mathlib DIR ... --one-run --every [--limit N] [--resume]
  python3 scripts/mathlib-survey.py --library DIR --mathlib DIR ... (the same)

--library DIR surveys another built library of the pinned Lean, such as Physlib: all below holds
of it where it says Mathlib, with these differences. Its imports are its own module files, then
--mathlib's and its packages'. Its name, source roots and each root's options are read from its
lakefile.toml (every lean_lib, one folder of the same name; moreLeanArgs -D of the package and of
the root, the linters left out; a lakefile.lean, another key that changes what is built, or
another argument is refused, never passed over). Its sample is tests/elab/<name>-sample.txt, both
sets of 100 files; a folder of the set `folder` is one below a root. A record and the report name
the library's commit and Lean beside Mathlib's, so a changed import is never resumed over.

The sample (tests/elab/mathlib-sample.txt, made by --make-sample without randomness): the files
that make no constant (imports, attributes and the like
only) are left out and counted apart; set `size` is 100 files evenly spaced
over the list of the others by size, set `folder` 300 files shared between Mathlib's top folders
in proportion to their files (at least one each), evenly spaced by path within a folder.

Each file runs from the Mathlib folder as `elab` wants it, with the options of Mathlib's
lakefile (the linters left out), --times, --json and --compare against the built .olean, under
`ulimit -u` and `nice`, within a limit of processor time (--time) and of memory (--memory), and,
as a guard against a run that only waits, of wall time (--wall, 5 times --time)
(tests/support/bounded_run.py). Another file starts only while enough memory is free; a start the
system refused is no result (patient_run tries again). Pinned Lean runs the same file with the
same options once; its answer is kept in OUT/lean. The files run in an order in which every
beginning is spread over the set, so that a cut survey is not one of the smallest files only.

With --one-run the files go through one run of `elab --all --jobs N`, which checks each imported constant once
for all of them (ADR 0025): far less time a file, one large library process, --time and --memory for each copy
that it makes. There --time is the limit by the clock too (--wall is not used), and a file that passes it so counts as
stopped by a limit: with as many copies as processors, or more, give a larger --time. survey_one_run.py has the text on what is stored of it, and when. Its results are kept apart from
those of the way above, so each has its own report.

--every takes every source file (those without a declaration too) in place of the sample, each after the files that it
imports, so that the library that --one-run checks grows with them; --limit N takes the first N. A library's root
file (Mathlib.lean, Physlib.lean) is one of them, with its library's options. To do them in
parts: --limit 2000, then --limit 4000 --resume, and so on, and at last without a limit; each part checks the library
that its files need anew. The report says how many of all have a result, and gives no interval and no estimate.

What is stored is what was run and measured (OUT/VERSION/files/*.json, logs/), with all a result
depends on: VERSION names LeanForth's source, the launchers, Gforth and the seeds; the record
adds the options, the file's source, Mathlib's commit and the file's module files (size and
time), pinned Lean and Gforth. The verdict is made from the stored output and status each time a
report is made, and only from a result that still holds. It comes from the process's status and
the report at the END of the JSON output only (never from what the file prints):

  equal         status 0, everything accepted, the constants Lean's (every other group of
                --compare empty), and pinned Lean without an error and with the same messages
  differs       accepted, other constants than the published module file's: the cause names --compare's
                groups
  published-differs
                differs, but equal to a fresh run of pinned Lean: counted apart, never as equal
  lean-differs  accepted and the constants Lean's, but pinned Lean reports an error or other
                messages
  stopped       with the first cause: message-differs, lean-refuses, not-supported, no-code, panic,
                deadlock, limit, import-refused, rejected, not-checked, not-compared, malformed,
                may differ, exception, died, unclear. `may differ: OPERATION` is a run that ended
                with status 2 and refused nothing: LeanForth says of that operation of Lean's that its
                answer can be another than Lean's. A limit named `cpu` or `memory` is this script's, of the
                whole run; one named `kernel ...` is LeanForth's own. `unclear` may be the
                machine's failure or ours and so counts against us: a run without a report that
                says "Cannot allocate memory", "No space left on device" or the like, and one the
                wall guard ended that used little processor time
  machine       what only the system says, or no answer of pinned Lean's: signal 9 or 15 not sent
                by the script, status 126, 127, 137 or 143, a failed `ulimit`, the launcher's line
                that Gforth was not started or was ended so, the wall guard on a working run. In
                no share (the report gives the equal share with them counted as not equal too)
  trusted       the output of a run with `elab --trust-imports`, which this script never asks for: no
                full check, so in no share and listed as not run

With --write-modules elab also writes the module file of each file that it accepts, below OUT/VERSION/modules, and the
report says which have the same bytes as the library's own build (survey_modules.py; no verdict rests on it).

A file that differs is compared once more, since the published module file may be another than what pinned
Lean makes of the source here: pinned Lean writes the file's module file with -o into OUT/VERSION/fresh, and
LeanForth runs that file again, alone (with --one-run too: it checks that file's imports anew), with
--compare on that module file. Only then is a result published-differs; one whose fresh run has other messages is
lean-differs, and any other stays differs. The report names each of these files and what the fresh run said.
--report-only runs nothing and reads what is stored.

--resume keeps the results that still hold, but not a `machine` or `unclear` one, not one without
an answer of pinned Lean's, and not one stopped by a smaller --time or --memory. Without it the
chosen files' stored results are set aside (files/*.previous.json) and all are run. The report is
OUT/VERSION/report.txt and report.json (format leanforth-mathlib-survey 0.2). Exit status: 0
when the report was written, 1 when the script itself failed on a file (the report lists it),
2 usage, 3 refused (no sample, no Mathlib, --out below .tools, a library or its Mathlib that is not
built or not of the pinned Lean, a lakefile.toml that cannot be read; LeanForth's code or a commit
changed during the survey), 130 interrupted.
"""
import argparse
import hashlib
import importlib.util
import json
import math
import os
import pathlib
import re
import shutil
import signal
import statistics
import subprocess
import sys
import threading
import tomllib
import typing

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tests/support"))
sys.path.insert(0, str(ROOT / "scripts"))
from core_limit import no_core_dumps  # noqa: E402
import bounded_run  # noqa: E402  (bounded: the limits and the measuring; STOP, interrupted)
import import_order  # noqa: E402  (in_order: --every)
import lean_pin  # noqa: E402  (pinned_lean: never an elan proxy)
import parallel_runs  # noqa: E402  (run_all, patient_run)
import survey_modules  # noqa: E402  (--write-modules)
import survey_one_run  # noqa: E402  (--one-run)

SAMPLES = ROOT / "tests/elab"          # <name of the library>-sample.txt
SAMPLE = SAMPLES / "mathlib-sample.txt"
PIN = ROOT / "lean-toolchain"
BUILT = ".lake/build/lib/lean"
FORMAT, FORMAT_VERSION = "leanforth-mathlib-survey", "0.3"
SIZE_FILES, FOLDER_FILES = 100, 300
SETS = ("size", "folder")
# Mathlib's own options when its lakefile cannot be read (lakefile.lean, mathlibLeanOptions).
OPTIONS = ("autoImplicit=false", "maxSynthPendingDepth=3", "pp.unicode.fun=true")
PARTS = ("seeds", "imports", "leanCode", "importedConstants", "ownConstants",
         "importedConstantsAgain", "ownConstantsAgain", "rest")
REPORT_FORMAT = "leanforth-elab-report"
NEVER = "no result: the system refused to start the run"
PUBLISHED = "published-differs"    # equal to a fresh run of pinned Lean, the published module file differs
COUNTED = ("equal", PUBLISHED, "differs", "lean-differs", "stopped")     # the verdicts shares are made of
NO_MODULE, OUT_OF_DATE, NO_RESULT = "no built module file", "stored result out of date", "no result"
UNSUPPORTED = "not supported yet by LeanForth"    # elab's verdict of what it cannot answer as Lean does
TRUSTED = "a run with --trust-imports, which is no full check"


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


def radical_inverse(k):
    """k's binary digits mirrored behind the point: 1/2, 1/4, 3/4, 1/8, ..."""
    value, unit = 0.0, 0.5
    while k:
        value, unit, k = value + unit * (k & 1), unit / 2, k // 2
    return value


def spread_order(items):
    """items in an order in which every beginning is spread over them."""
    found, k = {}, 1
    while len(found) < len(items):
        found.setdefault(int(radical_inverse(k) * len(items)), None)
        k += 1
    return [items[i] for i in found]


def root_of(path):
    """The source root with whose options path is built: its first folder, or, of a library's root file
    (Mathlib.lean), the name without the ending, as Lake builds it with its library."""
    return path.split("/")[0].removesuffix(".lean")


def top_folder(path):
    """path's source root and the folder below it; the root alone for a file right in it."""
    parts = path.split("/")
    return "/".join(parts[:2]) if len(parts) > 2 else parts[0]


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


def source_files(folder, roots):
    """[(path, size, has a declaration)] of the source files below the roots of a checkout."""
    found = []
    for file in (file for root in roots for file in sorted((folder / root).rglob("*.lean"))):
        text = file.read_text(encoding="utf-8")
        found.append((file.relative_to(folder).as_posix(), file.stat().st_size, has_declaration(text)))
    return found


def sample_text(files, size_count=SIZE_FILES, folder_count=FOLDER_FILES, name="Mathlib"):
    by_size, by_folder, without = make_sample(files, size_count, folder_count)
    listed = "".join(f"{p} {s}\n" for p, s, _ in sorted(files))
    lines = [
        "# The fixed sample of scripts/mathlib-survey.py, made by --make-sample; do not edit.",
        "# set `size`: evenly spaced over the files with a declaration, by size; set `folder`:",
        f"# shared between {name}'s top folders in proportion to their files, at least one each.",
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
    """The files of one set (all: size then folder, each file once) in the order they run: with
    spread, that many evenly spaced over them; every beginning spread over its set."""
    names = SETS if which == "all" else (which,)
    paths = list(dict.fromkeys(p for name in names for p in sets[name]))
    if spread:
        paths = spread_order(evenly(paths, spread))
    else:
        paths = list(dict.fromkeys(p for name in names for p in spread_order(sets[name])))
    return paths[:limit] if limit else paths


def every_file(folder, roots):
    """All source files below the roots of a checkout, in the order of their imports."""
    files = [file for root in roots for file in (folder / root).rglob("*.lean")]
    files += [file for root in roots if (file := folder / f"{root}.lean").is_file()]
    return import_order.in_order({file.relative_to(folder).as_posix(): code_only(file.read_text(encoding="utf-8"))
                                  for file in files})


# ---- What is surveyed, its options and the code version.

class Refused(Exception):
    """What cannot be surveyed, with why."""


class Tree(typing.NamedTuple):
    """The library surveyed: Mathlib, or another one that imports it."""
    name: str                # "Mathlib", or the lakefile's name
    folder: pathlib.Path     # its built checkout, from which its files run
    options: dict            # {source root: [NAME=VALUE]}
    folder_files: int        # the files of its sample set `folder`


# Keys of a lakefile.toml that change what is built or where it lies, and are not read.
UNREAD = ("leanOptions", "weakLeanArgs", "srcDir", "roots", "globs")
LINTERS = ("linter.", "weak.linter.")
PLAIN_NAME = re.compile(r"\w[\w-]*")


def table_options(where, table):
    """NAME=VALUE of each -D of a lakefile.toml table's moreLeanArgs, the linters left out; what
    this script does not read is refused, never passed over."""
    args = table.get("moreLeanArgs", [])
    unread = [k for k in UNREAD if k in table] + [a for a in args if not re.fullmatch(r"-D[^=]+=.*", a)]
    if unread:
        raise Refused(f"{where}: not read by the survey: {', '.join(unread)}")
    return [a[2:] for a in args if not a[2:].startswith(LINTERS)]


def plain_name(where, table):
    name = table.get("name", "")
    if not PLAIN_NAME.fullmatch(name):
        raise Refused(f"{where} has no name of letters, digits, _ and -")
    return name


def lakefile_of(folder):
    """The data of folder's lakefile.toml."""
    try:
        return tomllib.loads((folder / "lakefile.toml").read_text(encoding="utf-8"))
    except OSError:
        other = " (a lakefile.lean is not read)" if (folder / "lakefile.lean").is_file() else ""
        raise Refused(f"no lakefile.toml in {folder}{other}") from None
    except ValueError as error:      # no TOML, or no UTF-8
        raise Refused(f"{folder}/lakefile.toml: {error}") from None


def library_tree(folder):
    """The Tree of the library that folder's lakefile.toml describes: every lean_lib a root."""
    data = lakefile_of(folder)
    name = plain_name(f"{folder}/lakefile.toml", data)
    if name == "Mathlib":
        raise Refused(f"{folder} is Mathlib itself: use --mathlib alone")
    package = table_options("lakefile.toml", data)
    roots = {}
    for lib in data.get("lean_lib", []):
        root = plain_name(f"{folder}/lakefile.toml: a lean_lib", lib)
        roots[root] = package + table_options(f"lean_lib {root}", lib)
    if not roots:
        raise Refused(f"{folder}/lakefile.toml has no lean_lib")
    missing = [root for root in roots if not (folder / root).is_dir()]
    if missing:
        raise Refused(f"no source folder for {', '.join(missing)} in {folder}")
    return Tree(name, folder, roots, SIZE_FILES)


def toolchain_of(folder):
    try:
        return (folder / "lean-toolchain").read_text(encoding="utf-8").strip()
    except OSError:
        return "no stated Lean"


def check_built(folder):
    """Refuses a checkout that is not of the pinned Lean, or not built."""
    said, pinned = toolchain_of(folder), PIN.read_text(encoding="utf-8").strip()
    if said != pinned:
        raise Refused(f"{folder.name} is of {said}, not the pinned {pinned}")
    if not (folder / BUILT).is_dir():
        raise Refused(f"{folder.name} is not built (no {BUILT})")


def tree_of(args):
    """What the arguments ask to survey."""
    mathlib = args.mathlib.resolve()
    if not (mathlib / "Mathlib").is_dir():
        raise Refused(f"no Mathlib folder in {args.mathlib}")
    if not args.library:
        return Tree("Mathlib", mathlib, {"Mathlib": mathlib_options(mathlib)}, FOLDER_FILES)
    tree = library_tree(args.library.resolve())
    for folder in (tree.folder, mathlib):
        check_built(folder)
    return tree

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


SEEN = {}      # (path, size, mtime) -> the SHA-256 of a seed already read


def file_digest(path):
    st = path.stat()
    key = (str(path), st.st_size, st.st_mtime_ns)
    if key not in SEEN:
        SEEN[key] = hashlib.sha256(path.read_bytes()).hexdigest()
    return SEEN[key]


def code_version(leanforth, gforth, seeds):
    root, files = code_files(leanforth)
    said = subprocess.run([gforth, "--version"], capture_output=True, stdin=subprocess.DEVNULL)
    parts = [said.stdout + said.stderr, os.path.basename(gforth)]
    for file in files:
        parts += [os.path.relpath(file, root), file.read_bytes()]
    for seed in sorted(seeds.glob("*.seed")):
        parts += [seed.name, file_digest(seed)]
    return digest(parts)[:12]


def identity(program):
    """What tells one build of a program from another: its file, size, time and --version."""
    path = pathlib.Path(program).resolve()
    st = path.stat()
    said = subprocess.run([str(path), "--version"], capture_output=True, stdin=subprocess.DEVNULL)
    return [str(path), st.st_size, st.st_mtime_ns, digest([said.stdout, said.stderr])]


def checkout_commit(folder):
    """The commit a checkout is at, read from its files (no git run there)."""
    try:
        git = folder / ".git"
        if git.is_file():
            git = (folder / git.read_text().split(":", 1)[1].strip()).resolve()
        head = (git / "HEAD").read_text().strip()
        if not head.startswith("ref: "):
            return head
        ref = head[len("ref: "):]
        if (git / "commondir").is_file():
            git = (git / (git / "commondir").read_text().strip()).resolve()
        if (git / ref).is_file():
            return (git / ref).read_text().strip()
        for line in (git / "packed-refs").read_text().splitlines():
            if line.endswith(" " + ref):
                return line.split()[0]
    except (OSError, IndexError):
        pass
    return "unknown"


def commit_of(leanforth):
    """The commit of the checkout whose bin/leanforth that is; "unknown" for an unpacked copy, also one in a
    folder of some checkout, whose commit says nothing of the copy (the version names its code)."""
    folder = leanforth.resolve().parent.parent

    def git(*words):
        return subprocess.run(["git", "-C", str(folder), *words], capture_output=True, text=True,
                              stdin=subprocess.DEVNULL).stdout.strip()
    top = git("rev-parse", "--show-toplevel")
    own = top and pathlib.Path(top).resolve() == folder
    return own and git("describe", "--always", "--dirty") or "unknown"


# ---- Running within limits (tests/support/bounded_run.py).

def limited(command, nproc, niceness, wall):
    """command under `ulimit -u`, nice and, should this script be killed and nobody else end it,
    `timeout`; the first the system kills when memory runs out."""
    guard = f"timeout -k 10 {int(wall) + 60} " if wall < math.inf else ""
    return ["bash", "-c", "echo 500 2>/dev/null >/proc/self/oom_score_adj; "
            f'ulimit -S -u {int(nproc)} && exec {guard}nice -n {int(niceness)} "$@"', "survey", *command]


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
    """The report at the end of elab's output: {"times", "summary", "comparison", "declarations",
    "operations", "messages"}; a part that is not where elab puts it is missing. (The lines of the
    operations of Lean's stand between those of the refused and of the accepted declarations.)"""
    found = objects(stdout)
    report = {"times": None, "summary": None, "comparison": None, "declarations": [], "operations": []}
    if found and found[-1] and "times" in found[-1]:
        report["times"] = found.pop()["times"]
    if found and found[-1] and found[-1].get("format") == REPORT_FORMAT:
        report["summary"] = found.pop()
        if found and found[-1] and "comparedWith" in found[-1]:
            report["comparison"] = found.pop()
        while found and found[-1] and "verdict" in found[-1] and \
                ("declaration" in found[-1] or "operation" in found[-1]):
            line = found.pop()
            report["declarations" if "declaration" in line else "operations"].insert(0, line)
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


HIDDEN = "cannot check without the hidden parts of the imports"
# What only the system says of a run it did not start or ended: lines of standard error, matched whole.
MACHINE_LINES = re.compile(
    r"(?m)^(?:survey: line \d+: ulimit: .*"
    r"|leanforth: internal fault: could not start Gforth: exec failed \(status (?:126|127)\); "
    r"the user has (?:\d+|\?) threads, process limit (?:\d+|unlimited|\?)"
    r"|leanforth: internal fault: Gforth ended with status (?:126|127|137|143))$")
# What a program says of a failure that may be the machine's or ours: Gforth answers a wrong size of
# ours with the first.
UNCLEAR_TEXTS = ("Cannot allocate memory", "No space left on device", "Disk quota exceeded",
                 "exec failed")
IDLE = 0.1      # processor time under this share of the wall time: the run only waited


# A copy of `elab --all` that a signal nobody of ours sends ended (its limits have words of their own).
ENDED_OUTSIDE = re.compile(r"the process of this file was ended by signal (?:9|15)\b")
PASSED = "the process of this file passed its limit of time or memory"


def machine_cause(status, stderr):
    """The cause of a run without a report that the system did not start or ended, or None."""
    if status in (-signal.SIGKILL, -signal.SIGTERM):
        return cause("machine", f"signal {-status}, not sent by the survey")
    if status in (126, 127, 137, 143):
        return cause("machine", f"status {status}: not started, or ended from outside", stderr[-300:])
    said = MACHINE_LINES.search(stderr)
    if not said:
        return None
    return cause("machine", said[0].removeprefix("leanforth: internal fault: ").split(";")[0], said[0])


def unclear_cause(stdout, stderr):
    """The cause of a run without a report that says what may be the machine's failure, or None."""
    lines = stderr.splitlines() + [line for line in stdout.splitlines() if line.startswith("error: ")]
    line = next((line for line in lines if any(text in line for text in UNCLEAR_TEXTS)), None)
    return cause("unclear", mask(line), line) if line else None


def cause(kind, name="", detail=""):
    return {"kind": kind, "name": name, "detail": detail[:600]}


def refusal_cause(line):
    """The cause a refused declaration's report line names."""
    verdict, reason, who = line.get("verdict"), line.get("reason", ""), line.get("declaration", "")
    detail = f"{who}: {verdict}: {reason}"
    imported = IMPORTED.match(reason)
    # ("fuel exhausted": the kernel's second check, over the real constants of the imports)
    for limit, words in (("fuel", "out of fuel"), ("fuel", "fuel exhausted"), ("memory", "out of memory"),
                         ("recursion", "too deep a recursion")):
        if words in reason:
            where = f", checking the imported {imported[1]}" if imported else ""
            return cause("limit", f"kernel {limit}{where}", detail)
    differ = PARTS_DIFFER.search(reason)
    if differ:
        return cause("malformed", f"the exported and private part of {differ[1]} (module {differ[2]}) differ",
                     detail)
    if imported and HIDDEN in imported[2]:
        return cause("not-supported", f"LeanForth {HIDDEN}: {imported[1]}", detail)
    if imported:
        how = mask(imported[2].split(": ")[0])
        return cause("import-refused", f"{imported[1]}: {how}", detail)
    if verdict == "rejected":
        return cause("rejected", mask(reason), detail)
    if verdict == UNSUPPORTED:
        return cause("not-supported", mask(reason), detail)
    return cause("not-checked", mask(reason), detail)


def refusals(declarations):
    return [d for d in declarations if d.get("verdict") in
            ("rejected", UNSUPPORTED, "not checked")]


CONSEQUENCE = re.compile(r"it uses '.*', which was refused\Z", re.S)


def first_refusal(declarations):
    """The first refused line that is not a consequence of an earlier one."""
    lines = refusals(declarations)
    own = [d for d in lines if not CONSEQUENCE.match(d.get("reason", ""))]
    return (own or lines or [None])[0]


def stopped_cause(status, stdout, stderr):
    """Why a run without a report stopped."""
    errors = [line[len("error: "):] for line in stdout.splitlines() if line.startswith("error: ")]
    last = errors[-1] if errors else ""
    panic = re.search(r"INTERNAL PANIC: (.*)", stderr)
    if panic:
        return cause("panic", mask(panic[1]), panic[0])
    if "tasks wait and no task is left to run" in last:
        return cause("deadlock", "no task is left to run", last)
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
        return cause("died", ended[0], (stderr.strip().splitlines() or [""])[-1])
    if status == 3:
        return cause("limit", mask(last) or "resource", last)
    if status == 2:
        return cause("not-supported", mask(last) or "(not named)", last)
    if status == 4:
        return cause("malformed", mask(last) or "(not named)", last)
    said = last or (stderr.strip().splitlines() or [""])[-1]
    return cause("died", mask(f"status {status}: {said}" if said else f"status {status}"), said)


def other_groups(comparison):
    """{group of --compare's report whose constants are not Lean's: the first names}, over the
    checked and the unsafe or partial: every group of the report but `equal`; and the imports
    that only one of the two has."""
    found = {}
    for part in ("checked", "unsafeOrPartial"):
        for group, held in comparison.get(part, {}).items():
            if group != "equal" and held.get("constants"):
                found.setdefault(group, []).extend(held.get("first", []))
    if "imports" in comparison:
        found["imports"] = [*comparison["imports"]["onlyHere"], *comparison["imports"]["onlyInLean"]]
    return found


def classify(status, limit, stdout, stderr, lean, idle=False):
    """The verdict of one run of elab: status its exit status, limit the limit that ended it
    ("cpu", "memory", "wall" or None), lean pinned Lean's answer {"status", "messages"} or
    {"missing": why}, idle whether it used little processor time for its wall time."""
    report = report_of(stdout)
    summary, comparison = report["summary"], report["comparison"]
    answer = lean if "messages" in lean else None
    differ = message_difference(report["messages"], answer["messages"]) if answer else None
    errors = [m for m in answer["messages"] if m[0] == "error"] if answer else []
    found = {"verdict": "stopped", "cause": None, "messagesDiffer": bool(differ),
             "leanStatus": answer["status"] if answer else None, "leanMissing": lean.get("missing"),
             "counts": {k: summary.get(k, 0) for k in ("accepted", "acceptedAuxiliary", "notProved",
                                                       "relaxed", "refused")} if summary else None,
             "times": report["times"]}

    def given(verdict, why=None):
        found["verdict"], found["cause"] = verdict, why
        return found

    def stopped(why):
        return given("machine" if why["kind"] == "machine" else "stopped", why)

    if summary and summary.get("importsTrusted"):
        return given("trusted", cause("trusted", TRUSTED))
    unanswered = cause("machine", f"no answer of pinned Lean's: {lean.get('missing')}")
    if limit == "wall" and idle:
        return stopped(cause("unclear", "the wall-time guard ended a run that used little processor time"))
    if limit == "wall":
        return stopped(cause("machine", "the wall-time guard ended the run"))
    if limit:
        return stopped(cause("limit", limit, f"the run was ended at its {limit} limit"))
    outside = None if summary and status >= 0 else \
        machine_cause(status, stderr) or unclear_cause(stdout, stderr)
    if outside:
        return stopped(outside)
    if status < 0:
        return stopped(cause("died", f"signal {-status}", (stderr.strip().splitlines() or [""])[-1]))
    if summary and summary.get("status") != status:
        return stopped(cause("died", f"status {status} beside a report of status {summary.get('status')}"))
    if not summary:
        if status == 0:
            return stopped(cause("died", "status 0 without a report"))
        return stopped(stopped_cause(status, stdout, stderr))
    if "stopped" in summary:    # cut short: the reason is there, and what it refused is no verdict
        if ENDED_OUTSIDE.search(summary["stopped"]):
            return stopped(cause("machine", summary["stopped"]))
        return stopped(stopped_cause(status, f"error: {summary['stopped']}", stderr))
    first = first_refusal(report["declarations"])
    if first:
        return stopped(refusal_cause(first))
    if differ and (summary.get("leanErrors") or status not in (0, 7)):
        return stopped(cause("message-differs", differ[0], differ[1]))
    if summary.get("leanErrors"):
        if not answer:
            return stopped(unanswered)
        error = next((m[5] for m in report["messages"] if m[0] == "error"), "") or ""
        return stopped(cause("lean-refuses", mask(error), error))
    if not comparison or "notCompared" in comparison:
        why = comparison["notCompared"] if comparison else "no comparison in the report"
        if status in (0, 4, 7):
            return stopped(cause("not-compared", mask(why), why))
    unsure = [o for o in report["operations"] if o["verdict"] == UNSUPPORTED]
    if status == 2 and unsure and summary.get("refused") == 0:
        names = sorted({str(o["operation"]) for o in unsure})
        return stopped(cause("may differ", "+".join(names), f"{unsure[0]['operation']}: {unsure[0].get('reason', '')}"))
    if status not in (0, 7):
        return stopped(cause("died", f"status {status} without a named cause", stderr.strip()[-300:]))
    if "checked" not in comparison or "unsafeOrPartial" not in comparison:
        return stopped(cause("not-compared", "the comparison has no groups"))
    if summary.get("refused") != 0:
        return stopped(cause("died", "a declaration refused and none named"))
    if answer and (errors or answer["status"] != 0):
        return given("lean-differs", cause("lean-errors", "pinned Lean reports an error, LeanForth none",
                                           errors[0][5] if errors else f"status {answer['status']}"))
    groups = other_groups(comparison)
    if status == 7 or groups or comparison.get("same") is not True:
        names = [name for found_names in groups.values() for name in found_names]
        return given("differs", cause("constants-differ", "+".join(groups) or "(no group named)",
                                      ", ".join(names[:5])))
    if not answer:
        return stopped(unanswered)
    if differ:
        return given("lean-differs", cause("message-differs", differ[0], differ[1]))
    return given("equal")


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


class Survey:
    """One survey's settings: an argparse namespace's, the paths resolved."""
    def __init__(self, args):
        self.mathlib = args.mathlib.resolve()
        self.tree = tree_of(args)
        self.out = args.out.resolve()
        self.seeds = args.seeds.resolve()
        self.lean = str(pathlib.Path(args.lean_checked).resolve())
        self.gforth = str(pathlib.Path(args.gforth).resolve())
        self.leanforth = args.leanforth.resolve()
        self.args = args
        # (`elab --all` ends each copy at --max-seconds by either clock.)
        self.limits = {"cpu": args.time, "memory": args.memory, "wall": args.time if args.one_run else args.wall}
        self.version = self.version_now()
        self.commit = commit_of(self.leanforth)
        self.folder = self.out / self.version
        self.programs = {"lean": identity(self.lean), "gforth": identity(self.gforth)}
        self.checkouts = {"Mathlib": self.mathlib, self.tree.name: self.tree.folder}
        self.commits = {name: checkout_commit(folder) for name, folder in self.checkouts.items()}
        self.library = None if self.tree.name == "Mathlib" else {
            "name": self.tree.name, "commit": self.commits[self.tree.name],
            "toolchain": toolchain_of(self.tree.folder), "mathlibToolchain": toolchain_of(self.mathlib)}
        self.failed = {}          # path -> why the script itself failed on it
        self.answers = {}         # --one-run: path -> pinned Lean's answer
        self.changed = None       # what changed under the survey and stopped it
        self.modules = None if not args.write_modules else survey_modules.Modules(
            self.folder / "modules", self.tree.folder / BUILT,
            "mathlib" if self.tree.name == "Mathlib" else self.tree.name)     # (the package's name)
        prefix = pathlib.Path(self.lean).parent.parent
        imports = dict.fromkeys([str(self.tree.folder / BUILT), *library_path(self.mathlib)])
        self.path = os.pathsep.join([str(prefix / "lib/lean"), *imports])

    def version_now(self):
        return code_version(self.leanforth, self.gforth, self.seeds)

    def olean(self, path):
        return self.tree.folder / BUILT / (path[:-len(".lean")] + ".olean")

    def module_files(self, path):
        """[[name, size, time]] of the file's module file and its parts."""
        first = self.olean(path)
        return [[f.name, f.stat().st_size, f.stat().st_mtime_ns]
                for f in sorted(first.parent.glob(first.name + "*"))]

    def depends(self, path):
        """All a stored result of path rests on: it counts only while this is the same."""
        of_library = {"library": self.library} if self.library else {}
        return {"code": self.version, "options": self.tree.options[root_of(path)],
                "source": hashlib.sha256((self.tree.folder / path).read_bytes()).hexdigest(),
                "mathlib": self.commits["Mathlib"], "olean": self.module_files(path), **of_library,
                **({"way": "one run"} if self.args.one_run else {}),
                **({"modules": "written"} if self.modules else {}), **self.programs}

    def record_file(self, path):
        return self.folder / "files" / f"{slug(path)}.json"

    def log_file(self, path, stream):
        return self.folder / "logs" / f"{slug(path)}.{stream}"

    def judge(self, record, stored=None):
        """The verdict of a stored record, made from its output (stored(path, stream): default the
        first run's) and status."""
        out, err = ((stored or self.log_file)(record["file"], s).read_text(encoding="utf-8")
                    for s in ("out", "err"))
        return classify(record["status"], record["limit"], out, err, record["lean"],
                        idle=record["cpu"] < IDLE * record["wall"])

    def kept(self, path):
        """Whether --resume keeps the stored result of path."""
        record = load(self.record_file(path))
        if not record or record.get("depends") != self.depends(path) or "messages" not in record["lean"]:
            return False
        return self.lasting(record, self.judge(record))

    def lasting(self, record, found):
        """Whether --resume keeps a record whose verdict is found."""
        why = found["cause"]
        if found["verdict"] == "trusted":
            return False
        if found["verdict"] == "machine" or why and why["kind"] == "unclear":
            return False
        if why and why["kind"] == "limit" and why["name"] in ("cpu", "memory"):
            return record["limits"][why["name"]] >= self.limits[why["name"]]
        if why and why["kind"] == "limit" and why["name"].startswith(PASSED):
            return all(record["limits"][name] >= self.limits[name] for name in ("cpu", "memory"))
        return True

    def set_aside(self, paths):
        """Before a run: the stored results that --resume does not keep no longer count."""
        for path in paths:
            record = self.record_file(path)
            if record.is_file():
                try:
                    if self.args.resume and self.kept(path):
                        continue
                except Exception:  # noqa: BLE001  (an unreadable record is run again)
                    pass
                os.replace(record, record.with_name(f"{slug(path)}.previous.json"))
            self.fresh_file(path, "json").unlink(missing_ok=True)

    save = staticmethod(save)

    def bounds(self, command):
        """command for a run of any length, whose files have limits of their own."""
        return limited(command, self.args.nproc, self.args.nice, math.inf)

    def bounded(self, command, env):
        a = self.args
        return parallel_runs.patient_run(
            limited(command, a.nproc, a.nice, a.wall), start=bounded_run.bounded, cwd=self.tree.folder, env=env,
            cpu_seconds=a.time, memory_mb=a.memory, wall_seconds=a.wall, free_mb=a.free, poll=a.poll)

    def defines(self, path):
        return [word for option in self.tree.options[root_of(path)] for word in ("-D", option)]

    def lean_answer(self, path, depends):
        """Pinned Lean's {"status", "messages"} for path, run once and kept; {"missing": why} when
        it gave none; BlockingIOError when the system refused to start it."""
        stored = self.out / "lean" / f"{slug(path)}.json"
        basis = [depends[k] for k in ("options", "source", "mathlib", "olean", "lean")]
        key = digest([json.dumps(basis + [depends[k] for k in ("library",) if k in depends])])
        answer = load(stored)
        if answer and answer.get("key") == key:
            return {"status": answer["status"], "messages": answer["messages"]}
        run, answer = self.run_lean(path)
        if "messages" in answer:
            save(stored, {"key": key, "file": path, "stderr": run.stderr[-2000:], "cpu": run.cpu,
                          "wall": run.wall, **answer})
        return answer

    def run_lean(self, path, *more):
        """(the run of pinned Lean on path, its answer: {"status", "messages"} or {"missing": why});
        BlockingIOError when the system refused to start it."""
        env = dict(os.environ, LEAN_PATH=self.path, ELAN_HOME=lean_pin.elan_home(self.lean))
        run = self.bounded([self.lean, "--json", *self.defines(path), *more, path], env)
        if run.returncode == parallel_runs.REFUSED:
            raise BlockingIOError(NEVER)
        if run.limit:
            return run, {"missing": f"it was ended at its {run.limit} limit"}
        if run.returncode not in (0, 1) or MACHINE_LINES.search(run.stderr) or \
                any(text in run.stderr for text in UNCLEAR_TEXTS):
            return run, {"missing": f"it ended with status {run.returncode}"}
        return run, {"status": run.returncode, "messages": messages(objects(run.stdout))}

    def one(self, path):
        """Run path and store what was measured, if it has no kept result."""
        self.guarded(path, self.run_file)

    def guarded(self, path, step):
        """step(path), unless the survey is stopping. Nothing that goes wrong with one file ends
        the survey."""
        try:
            if not bounded_run.STOP.is_set():
                step(path)
        except BlockingIOError:
            print(f"{path}: {NEVER}", flush=True)
        except Exception as error:  # noqa: BLE001  (said, listed in the report, exit status 1)
            self.failed[path] = f"{type(error).__name__}: {error}"
            print(f"{path}: the survey failed on this file: {self.failed[path]}", flush=True)

    def moved(self):
        """Whose commit is not the one the survey began with, or None."""
        return next((f"{name}'s commit" for name, folder in self.checkouts.items()
                     if checkout_commit(folder) != self.commits[name]), None)

    def has_module(self, path):
        if self.olean(path).is_file():
            return True
        print(f"{path}: not run: {NO_MODULE}", flush=True)
        return False

    def has_changed(self):
        """Whether what every result rests on changed under the survey, which that ends."""
        changed = "LeanForth's code" if self.version_now() != self.version else self.moved()
        if changed:
            self.changed = changed
            bounded_run.interrupted()
            print(f"{changed} changed during the survey; stopping, what came last is not stored", flush=True)
        return bool(changed)

    def ask_lean(self, paths):
        """Pinned Lean's answer for each path, before a run of them all; none for one that failed."""
        def ask(path):
            self.answers[path] = self.lean_answer(path, self.depends(path))
        self.each(paths, ask)

    def each(self, paths, step):
        """step of each path, --jobs at a time, each guarded."""
        for _ in parallel_runs.run_all(paths, jobs=self.args.jobs, run=lambda path: self.guarded(path, step)):
            pass

    def keep(self, path, depends, out, err, measured):
        """The output of a run of path and its record, with what was measured."""
        self.log_file(path, "out").parent.mkdir(parents=True, exist_ok=True)
        self.log_file(path, "out").write_text(out, encoding="utf-8")
        self.log_file(path, "err").write_text(err, encoding="utf-8")
        record = {"file": path, "depends": depends, "commit": self.commit, "limits": self.limits, **measured}
        if self.modules:
            record["module"] = self.modules.became(path, objects(out))
        save(self.record_file(path), record)
        found = self.judge(record)
        why = found["cause"]
        print(f"{path}: {found['verdict']}" + (f": {why['kind']}: {why['name']}" if why else "") +
              f" ({record['wall']:.0f} s)", flush=True)

    def run_file(self, path):
        depends = self.depends(path)
        if self.record_file(path).is_file():
            return                  # kept: set_aside left it
        if not self.has_module(path):
            return
        lean = self.lean_answer(path, depends)
        write = self.modules.options(self.modules.file(path)) if self.modules else []
        run = self.run_elab(path, depends, self.olean(path), *write)
        if run:
            self.keep(path, depends, run.stdout, run.stderr, self.measured(run, lean))

    def run_elab(self, path, depends, olean, *more):
        """The run of `elab` on path beside the module file olean; None when nothing of it is to be
        stored (interrupted, or what it rests on changed meanwhile)."""
        env = dict(os.environ, GFORTH=self.gforth, LEANFORTH_SEEDS=str(self.seeds))
        env.pop("LEAN_PATH", None)
        run = self.bounded([str(self.leanforth), "elab", "--no-kept", *self.defines(path), "--seeds", str(self.seeds),
                            "--lean-path", self.path, "--times", "--json", "--compare", str(olean), *more, path], env)
        if bounded_run.STOP.is_set():
            print(f"{path}: interrupted", flush=True)
            return None
        if run.returncode == parallel_runs.REFUSED:
            raise BlockingIOError(NEVER)
        if self.has_changed():
            return None
        if self.depends(path) != depends:
            print(f"{path}: not stored: the file or its module file changed during its run", flush=True)
            return None
        return run

    @staticmethod
    def measured(run, lean):
        """What a record holds of a run of elab."""
        return {"status": run.returncode, "limit": run.limit, "cpu": run.cpu, "wall": run.wall,
                "peakMB": run.peak, "lean": lean}

    # A file whose constants differ from the published module file is compared with one that pinned
    # Lean makes of it now (the script's text).

    def fresh_file(self, path, what):
        return self.folder / "fresh" / f"{slug(path)}.{what}"

    def differs_from_published(self, path):
        record = load(self.record_file(path))
        return bool(record) and record.get("depends") == self.depends(path) \
            and self.judge(record)["verdict"] == "differs"

    def fresh_holds(self, path, depends):
        record = load(self.fresh_file(path, "json"))
        if not record or record.get("depends") != depends or "missing" in record:
            return False
        return self.lasting(record, self.judge(record, self.fresh_file))

    def compare_fresh(self, paths):
        """For each of paths that differs from its published module file: the run beside a fresh one."""
        def fresh(path):
            if self.differs_from_published(path):
                self.run_fresh(path)
        self.each(paths, fresh)

    def run_fresh(self, path):
        """Pinned Lean writes path's module file below OUT, and LeanForth runs path again beside it."""
        depends = self.depends(path)
        if self.fresh_holds(path, depends):
            return
        record = self.fresh_file(path, "json")
        record.unlink(missing_ok=True)
        folder = self.fresh_file(path, "olean.d")
        shutil.rmtree(folder, ignore_errors=True)         # (this survey's own, below OUT)
        folder.mkdir(parents=True)
        made = folder / (pathlib.Path(path).stem + ".olean")
        lean_run, lean = self.run_lean(path, "-o", str(made))
        if "missing" not in lean and (lean["status"] != 0 or not made.is_file()):
            lean = {"missing": f"it ended with status {lean_run.returncode} and wrote no module file"}
        if bounded_run.STOP.is_set():
            return
        if "missing" in lean:
            save(record, {"file": path, "depends": depends, "missing": lean["missing"]})
            print(f"{path}: no fresh run of pinned Lean: {lean['missing']}", flush=True)
            return
        run = self.run_elab(path, depends, made)
        if not run:
            return
        self.fresh_file(path, "out").write_text(run.stdout, encoding="utf-8")
        self.fresh_file(path, "err").write_text(run.stderr, encoding="utf-8")
        save(record, {"file": path, "depends": depends, "commit": self.commit, "limits": self.limits,
                      **self.measured(run, lean)})
        print(f"{path}: beside a fresh run of pinned Lean: {self.judge(load(record), self.fresh_file)['verdict']}"
              f" ({run.wall:.0f} s)", flush=True)

    def beside_fresh(self, path, found):
        """What the run beside a fresh module file makes of a result that differs from the published
        one: found, with "freshRun" saying it, and another verdict where the fresh run's constants
        are LeanForth's."""
        published = found["cause"]["name"]
        record = load(self.fresh_file(path, "json"))
        if not record or record.get("depends") != found["depends"]:
            return {**found, "freshRun": "not compared with a fresh run of pinned Lean"}
        if "missing" in record:
            return {**found, "freshRun": f"no fresh run of pinned Lean: {record['missing']}"}
        fresh = self.judge(record, self.fresh_file)
        verdict, why = fresh["verdict"], fresh["cause"]
        differs = f"the published build differs ({published})"
        if verdict == "equal":
            return {**found, "verdict": PUBLISHED, "freshRun": f"equal to it; {differs}",
                    "cause": cause("published build differs", published, found["cause"]["detail"])}
        if verdict == "lean-differs":
            return {**found, "verdict": verdict, "cause": why,
                    "freshRun": f"its constants, other messages; {differs}"}
        said = f"{verdict}: {why['kind']}: {why['name']}" if why else verdict
        return {**found, "freshRun": f"not equal to it either ({said})"}

    def results(self, paths):
        """(the results that count, {why: paths without one}, the results of machine failures)."""
        counted, machine, not_run = [], [], {}
        for path in paths:
            try:
                why, result = self.result(path)
            except Exception as error:  # noqa: BLE001
                why, result = f"unreadable: {type(error).__name__}", None
                self.failed[path] = f"{type(error).__name__}: {error}"
            if result and result["verdict"] == "trusted":
                why = TRUSTED
            if why:
                not_run.setdefault(why, []).append(path)
            else:
                (machine if result["verdict"] == "machine" else counted).append(result)
        return counted, not_run, machine

    def result(self, path):
        """(why path has no result, None), or (None, its record with its verdict)."""
        if not self.olean(path).is_file():
            return NO_MODULE, None
        record = load(self.record_file(path))
        if not record:
            other = any(self.out.glob(f"*/files/{slug(path)}.json"))
            return (OUT_OF_DATE if other else NO_RESULT), None
        if record.get("depends") != self.depends(path):
            return OUT_OF_DATE, None
        found = {**record, **self.judge(record)}
        return None, self.beside_fresh(path, found) if found["verdict"] == "differs" else found


# ---- The report.

# The 97.5 % point of Student's t for 1 to 30 degrees of freedom.
T975 = (12.706, 4.303, 3.182, 2.776, 2.571, 2.447, 2.365, 2.306, 2.262, 2.228, 2.201, 2.179, 2.160,
        2.145, 2.131, 2.120, 2.110, 2.101, 2.093, 2.086, 2.080, 2.074, 2.069, 2.064, 2.060, 2.056,
        2.052, 2.048, 2.045, 2.042)


def mean_interval(values):
    """(mean, low, high): an interval of about 95 % of the mean of a random sample (less if a few
    values are far above the rest: Student's t supposes none are); None, None for one value."""
    mean = statistics.mean(values)
    if len(values) < 2:
        return mean, None, None
    df = len(values) - 1
    t = T975[df - 1] if df <= len(T975) else 1.96 + 2.4 / df
    half = t * statistics.stdev(values) / math.sqrt(len(values))
    return mean, max(0.0, mean - half), mean + half


def share(files, of):
    """{files, of, low, high}: Wilson's 95 % interval of a share, in percent."""
    if not of:
        return {"files": files, "of": of, "low": None, "high": None}
    z, p = 1.96, files / of
    middle = (p + z * z / (2 * of)) / (1 + z * z / of)
    half = z * math.sqrt(p * (1 - p) / of + z * z / (4 * of * of)) / (1 + z * z / of)
    return {"files": files, "of": of, "low": round(100 * max(0.0, middle - half)),
            "high": round(100 * min(1.0, middle + half))}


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
    timed = sorted(((r["cpu"], r["wall"], r["peakMB"], r["file"]) for r in records), reverse=True)
    return [{"file": f, "cpu": round(c, 1), "wall": round(w, 1), "peakMB": round(m)}
            for c, w, m, f in timed[:count]]


def causes(records):
    """The causes by frequency, then kind and name; the cheapest file of each as its example."""
    groups = {}
    for r in records:
        if r["cause"]:
            groups.setdefault((r["cause"]["kind"], r["cause"]["name"]), []).append(r)
    found = []
    for (kind, name), of in sorted(groups.items(), key=lambda g: (-len(g[1]), g[0])):
        example = min(of, key=lambda r: r["cpu"])
        found.append({"kind": kind, "name": name, "files": len(of), "share": share(len(of), len(records)),
                      "example": example["file"], "detail": example["cause"]["detail"]})
    return found


def estimate(records, sets, totals, no_module=()):
    """Processor hours for all files of Mathlib with a declaration, from each set whose every file
    has a result (or no module file): the mean of its runs, a stopped one costing what it cost,
    times the files, with the 95 % interval. A part of a set gives none: it is not the sample."""
    by_file = {r["file"]: r for r in records}
    files = totals.get("with-declarations", 0)
    found = []
    for name, paths in sets.items():
        ran = [by_file[p] for p in paths if p in by_file]
        if not ran or any(p not in by_file and p not in no_module for p in paths):
            found.append({"set": name, "withheld": f"{len(ran)} of its {len(paths)} files have a result"})
            continue
        mean, low, high = mean_interval([r["cpu"] for r in ran])
        equal = [r["cpu"] for r in ran if r["verdict"] == "equal"]
        hours = [None if x is None else round(x * files / 3600, 1) for x in (mean, low, high)]
        found.append({"set": name, "files": len(ran), "of": len(paths),
                      "meanCpuSeconds": [None if x is None else round(x, 1) for x in (mean, low, high)],
                      "cpuHours": hours,
                      "meanOfTheEqual": round(statistics.mean(equal), 1) if equal else None})
    return found


def report(counted, not_run, machine, paths, sets, totals, meta):
    """The report's data; sets holds the sets that were chosen, no other. counted are the results
    shares are made of; a failure of the machine is in none."""
    done = len(counted)
    by_set = {name: [r for r in counted if r["file"] in set(of)] for name, of in sets.items()}
    answered = [r for r in counted if r.get("leanStatus") is not None]
    return {
        "format": FORMAT, "version": FORMAT_VERSION, **meta,
        "mathlib": totals, "chosen": len(paths), "counted": done,
        "notRun": not_run,
        "machine": [{"file": r["file"], "name": r["cause"]["name"]} for r in machine],
        "equalWithMachineAsNot": share(sum(r["verdict"] == "equal" for r in counted), done + len(machine)),
        "limits": [dict(found) for found in sorted({tuple(sorted(r["limits"].items())) for r in counted})],
        "verdicts": {v: share(sum(r["verdict"] == v for r in counted), done) for v in COUNTED},
        "freshRuns": {r["file"]: r["freshRun"] for r in counted if "freshRun" in r},
        "perSet": {name: {"of": len(of), "counted": len(by_set[name]),
                          "equal": share(sum(r["verdict"] == "equal" for r in by_set[name]), len(by_set[name]))}
                   for name, of in sets.items()},
        "unconfirmed": sum(r["verdict"] == "equal" and bool(r.get("cut")) for r in counted),
        "equalNotProved": [r["file"] for r in counted
                           if r["verdict"] == "equal" and r["counts"]["notProved"]],
        "leanRuns": {"answered": len(answered), "status0": sum(r["leanStatus"] == 0 for r in answered),
                     "unanswered": [r["file"] for r in counted + machine if r.get("leanMissing")]},
        "causes": causes(counted), "parts": parts_of(counted), "slowest": slowest(counted),
        "estimate": estimate(counted, sets, totals, not_run.get(NO_MODULE, [])),
        "peakMB": round(max((r["peakMB"] for r in counted), default=0)),
    }


def without_intervals(data):
    """data with no interval in it: the files are not a random sample."""
    if isinstance(data, dict):
        return {key: None if key in ("low", "high") else without_intervals(value) for key, value in data.items()}
    return [without_intervals(value) for value in data] if isinstance(data, list) else data


def said_share(s):
    """"7 (40 to 89 %)"."""
    return f"{s['files']}" + (f" ({s['low']} to {s['high']} %)" if s["low"] is not None else "")


def said_options(options):
    """A list of options, or {root: its options} where the roots' differ."""
    if isinstance(options, dict):
        return "; ".join(f"{root}: {' '.join(found)}" for root, found in options.items())
    return " ".join(options)


def report_text(data):
    v = data["verdicts"]
    name, commits = "Mathlib", f"Mathlib {data['mathlibCommit'][:12]}"
    if "library" in data:
        name = data["library"]["name"]
        commits = f"{name} {data['library']['commit'][:12]}, {commits}"
    limits = "; ".join(f"{g['cpu']:g} CPU s, {g['memory']:g} MB, {g['wall']:g} s wall" for g in data["limits"])
    every = data.get("every")
    lines = [
        f"{name} survey: LeanForth {data['commit']} (version {data['codeVersion']}), {commits}, "
        f"options {said_options(data['options'])}",
        f"every source file of {name}, {every}, in the order of their imports: {data['counted']} of {every} have a "
        f"result here" + ("" if data["counted"] == every else ", so this is NOT a survey of all") if every else
        f"{name}'s files: {data['mathlib'].get('files', '?')}; without any declaration, judged by their text "
        f"(not in the sample): {data['mathlib'].get('without-declarations', '?')}",
        f"results: {data['counted']} of the {data['chosen']} files chosen ({data['selection']}); "
        f"limits of these runs: {limits or 'none'}",
    ]
    for why, paths in sorted(data["notRun"].items()):
        lines.append(f"not run: {why}: {len(paths)} (first {paths[0]})")
    if data["machine"]:
        lines.append(f"failed by the machine or without pinned Lean, in no share: {len(data['machine'])}")
        lines += [f"  {m['file']}: {m['name']}" for m in data["machine"]]
    for path, why in sorted(data["scriptFailures"].items()):
        lines.append(f"the survey itself failed on {path}: {why}")
    if data["changed"]:
        lines.append(f"the survey stopped: {data['changed']} changed during it")
    lines += [
        f"not run: {name}'s linter options" if every else
        f"not run: the rest of the sample and of {name}; {name}'s linter options",
        "",
        "(the first files in the order of imports: no sample, so nothing follows for others)" if every else
        "(in brackets the 95 % interval of a share, as of a random sample)",
        f"equal to Lean's: {said_share(v['equal'])}; equal to a fresh run of pinned Lean, the published build "
        f"differs: {said_share(v[PUBLISHED])}; accepted, constants differ: {said_share(v['differs'])}; "
        f"accepted, pinned Lean's run differs: {said_share(v['lean-differs'])}; stopped: "
        f"{said_share(v['stopped'])}",
    ]
    if data["freshRuns"]:
        lines.append(f"  differ from the published module file, so run again beside a fresh run of pinned Lean: "
                     f"{len(data['freshRuns'])}")
        lines += [f"    {file}: {said}" for file, said in sorted(data["freshRuns"].items())[:20]]
    if data["unconfirmed"]:
        lines.append(f"  equal, but not confirmed by the end of their run, which was cut: {data['unconfirmed']}")
    low = data["equalWithMachineAsNot"]
    if low["of"]:
        percent = round(100 * low['files'] / low['of'])
        lines.append(f"  left out of these shares as machine: {len(data['machine'])}; with those counted as "
                     f"not equal, equal: {low['files']} of {low['of']} = {percent} %"
                     + (f" ({low['low']} to {low['high']} %)" if low["low"] is not None else ""))
    for name, s in data["perSet"].items():
        lines.append(f"  set {name}: {s['counted']} of {s['of']} with a result, equal {said_share(s['equal'])}")
    if data["equalNotProved"]:
        lines.append(f"  equal, with a declaration NOT PROVED: {len(data['equalNotProved'])} "
                     f"(first {data['equalNotProved'][0]})")
    lean = data["leanRuns"]
    lines.append(f"pinned Lean, same options: {lean['status0']} of {lean['answered']} files end with status 0"
                 + (f"; no answer for {len(lean['unanswered'])} (first {lean['unanswered'][0]})"
                    if lean["unanswered"] else ""))
    lines += ["", "what stops the others, most frequent first (files, cause, example):"]
    for c in data["causes"]:
        lines.append(f"  {c['files']:4}  {c['kind']}: {c['name']}")
        lines.append("        " + (f"({c['share']['low']} to {c['share']['high']} %) " if c["share"]["low"] is not None
                                   else "") + f"e.g. {c['example']}")
    if not data["causes"]:
        lines.append("  nothing")
    lines += ["", "seconds in the parts of --times, processor (wall), over the results that have them:",
              f"  {'part':26}{'files':>6}{'sum':>18}{'median':>16}"]
    for part, t in data["parts"].items():
        if t["cpu"]["files"]:
            total = f"{t['cpu']['sum']} ({t['wall']['sum']})"
            median = f"{t['cpu']['median']} ({t['wall']['median']})"
            lines.append(f"  {part:26}{t['cpu']['files']:6}{total:>18}{median:>16}")
    lines += ["", "slowest runs (processor s, wall s, peak MB), the whole process:"]
    lines += [f"  {s['cpu']:8}{s['wall']:8}{s['peakMB']:7}  {s['file']}" for s in data["slowest"]]
    if every:
        return "\n".join(lines) + "\n"
    lines += ["", f"processor hours of elab for all {data['mathlib'].get('with-declarations', '?')} files with a "
              "declaration (mean of a complete set x files; a run that stopped cost less than a full "
              "check will, so this is low while files stop;",
              "in brackets an interval of about 95 %: costs are skewed, so less if a few files are very "
              "expensive):"]
    for e in data["estimate"]:
        if "withheld" in e:
            lines.append(f"  set {e['set']}: no estimate: {e['withheld']}, which is not the sample")
            continue
        (mean, low, high), (hours, h_low, h_high) = e["meanCpuSeconds"], e["cpuHours"]
        lines.append(f"  set {e['set']} ({e['files']} of {e['of']}): {mean} CPU s a file"
                     + (f" ({low} to {high})" if low is not None else "")
                     + f", {hours} CPU h" + (f" ({h_low} to {h_high})" if h_low is not None else "")
                     + (f"; the mean of the equal ones alone is {e['meanOfTheEqual']} s"
                        if e["meanOfTheEqual"] is not None else ""))
    return "\n".join(lines) + "\n"


def write_report(survey, paths, sets, totals, selection, every=0):
    counted, not_run, machine = survey.results(paths)
    roots = survey.tree.options
    shared = len({tuple(found) for found in roots.values()}) == 1
    data = report(counted, not_run, machine, paths, sets, totals, {
        "commit": survey.commit, "codeVersion": survey.version, "mathlibCommit": survey.commits["Mathlib"],
        "options": next(iter(roots.values())) if shared else roots, "selection": selection,
        "scriptFailures": survey.failed, "changed": survey.changed,
        **({"library": survey.library} if survey.library else {}),
        **({"modules": survey_modules.figures(counted)} if survey.modules else {}),
        **({"runs": survey_one_run.measured(survey.folder)} if survey.args.one_run else {})})
    if every:
        data = without_intervals({**data, "every": every})
    save(survey.folder / "report.json", data)
    modules = survey_modules.said(data["modules"]) if survey.modules else []
    text = report_text(data) + "".join(line + "\n" for line in modules) + "".join(
        line + "\n" for line in survey_one_run.said(data.get("runs", []), counted + machine))
    (survey.folder / "report.txt").write_text(text, encoding="utf-8")
    return text


# ---- The command.

def arguments(argv):
    parser = argparse.ArgumentParser(description="A survey of Mathlib's or a library's source files "
                                     "through elab.")
    parser.add_argument("--mathlib", type=pathlib.Path, required=True, help="a built Mathlib checkout")
    parser.add_argument("--library", type=pathlib.Path,
                        help="survey this built library, which imports Mathlib, instead")
    parser.add_argument("--make-sample", action="store_true", help="write the sample and stop")
    parser.add_argument("--sample", type=pathlib.Path, help="default tests/elab/<name>-sample.txt")
    parser.add_argument("--out", type=pathlib.Path, help="the folder of the results")
    parser.add_argument("--set", choices=(*SETS, "all"), default="size")
    parser.add_argument("--spread", type=int, default=0, help="N files evenly spaced over those chosen")
    parser.add_argument("--limit", type=int, default=0, help="the first N of those chosen, in running order")
    parser.add_argument("--jobs", type=int, default=3)
    parser.add_argument("--one-run", action="store_true",
                        help="all files by one elab --all: each imported constant is checked once")
    parser.add_argument("--write-modules", action="store_true",
                        help="write each accepted file's module file below OUT and compare its bytes with the built one's")
    parser.add_argument("--every", action="store_true",
                        help="every source file in the order of imports, in place of a sample")
    parser.add_argument("--resume", action="store_true")
    parser.add_argument("--report-only", action="store_true")
    parser.add_argument("--time", type=float, default=1800, help="processor seconds a run")
    parser.add_argument("--wall", type=float, help="wall seconds a run, a guard (default 5 times --time)")
    parser.add_argument("--memory", type=float, default=8000, help="MB a run")
    parser.add_argument("--free", type=float, default=5500, help="MB free before another run starts")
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
    if args.every and (args.make_sample or args.spread):
        parser.error("--every takes no sample")
    if args.jobs < 1:
        parser.error("--jobs is at least 1")
    args.wall = args.wall or 5 * args.time
    return args


def main(argv=None):
    args = arguments(argv)
    no_core_dumps()
    try:
        tree = tree_of(args)
    except Refused as why:
        print(f"mathlib-survey: {why}", file=sys.stderr)
        return 3
    args.sample = args.sample or SAMPLES / f"{tree.name.lower()}-sample.txt"
    if args.make_sample:
        text = sample_text(source_files(tree.folder, tree.options), folder_count=tree.folder_files,
                           name=tree.name)
        args.sample.write_text(text, encoding="utf-8")
        sets, totals = read_sample(text)
        print(f"{args.sample}: {totals['files']} files, {totals['without-declarations']} without a "
              f"declaration; {len(sets['size'])} by size, {len(sets['folder'])} by folder")
        return 0
    if not args.every and not args.sample.is_file():
        print(f"mathlib-survey: no sample {args.sample} (--make-sample)", file=sys.stderr)
        return 3
    if ".tools" in args.out.resolve().parts:
        print("mathlib-survey: --out is below .tools, which is not written to", file=sys.stderr)
        return 3
    if args.every:
        files = every_file(tree.folder, tree.options)
        args.set, sets, totals = "every", {"every": files[:args.limit or None]}, {"files": len(files)}
    else:
        sets, totals = read_sample(args.sample.read_text(encoding="utf-8"))
    paths = sets["every"] if args.every else chosen(sets, args.set, args.spread, args.limit)
    selection = ("every file" if args.every else f"set {args.set}") + (f", {args.spread} spread" if args.spread else "") + \
        (f", first {args.limit}" if args.limit else "")
    args.lean_checked = lean_pin.pinned_lean(args.lean)
    survey = Survey(args)
    bounded_run.STOP.clear()
    if not args.report_only:
        survey.set_aside(paths)
        print(f"{len(paths)} files, {args.jobs} at a time; results in {survey.folder}", flush=True)
        with bounded_run.ended_by_signals():
            if args.one_run:
                survey_one_run.run(survey, paths)
            else:
                for _ in parallel_runs.run_all(paths, jobs=args.jobs, run=survey.one):
                    pass
            survey.compare_fresh(paths)
    names = SETS if args.set == "all" else (args.set,)
    print(write_report(survey, paths, {n: sets[n] for n in names}, totals, selection,
                       len(files) if args.every else 0), end="")
    print(f"report: {survey.folder}/report.txt and report.json")
    if survey.changed:
        return 3
    if bounded_run.STOP.is_set():
        return 130
    return 1 if survey.failed else 0


if __name__ == "__main__":
    sys.exit(main())
