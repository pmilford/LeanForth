#!/usr/bin/env python3
"""The converter on Init's tactic proofs: the yardstick (converter slice 1b; make
reference-convert-init, daily).

    LEAN=... GFORTH=... python3 tests/convert/check_convert_init.py SNAPSHOT DATA WORK
        [--syntax DATA] [-n N] [--no-census] [--report FILE]

The corpus is Init's theorems proved by a `by` block of two or more tactics (the 9,089 of
tests/syntax/check_parse.py init, listed with their module and line by `lean-trees.lean list`),
shortest command first. `bin/leanforth convert` reads each theorem in its own source file, so
its namespaces, variables and opens are Lean's: one run a module (the snapshot load, about 20
seconds, dominates), CONVERT_JOBS runs at a time (at most 6). A converted theorem is renamed
hand_cK and written alone (a copy under Init's name would shadow the library's), then the first
N converted ones are checked, in batches, by `bin/leanforth check` against SNAPSHOT and DATA
(Init with its equation layer, as make reference-hand-init), and judged against pinned Lean's
type and value of Init's own theorem (tests/convert/init-terms.lean) node for node. Each of the
first N theorems gets one class:

  X  convert stopped (the cause: the form its message names)
  U  converted, check answered not supported (the cause: its error and text)
  K  converted, accepted, term equal to pinned Lean's node for node
  S  converted, as pinned Lean on the same library: accepted with the term, or rejected with the
     error, of pinned Lean's own run of the theorem's Lean text on the whole of Init
     (tests/convert/init-rerun.lean), where Init's stored term differs (it was made in its file,
     at its place: an earlier simp set and instances, its file's aux-lemma cache, its module's
     private helper names), so the comparison with it says nothing of the converter
  D  converted, accepted, term different from Lean's      (a bug: the run fails)
  R  converted, rejected where Lean accepts               (a bug: the run fails)
  E  anything else: a crash, exit 3 or 5, a timeout      (a bug: the run fails)

A D or R is checked again before it counts, first with the library as Lean's own build had it
before the theorem (check --simp-hide: the default simp set less every lemma not declared above
it in its module or in a module it imports, tests/convert/init-before.lean), then run again by
pinned Lean (init-rerun.lean): S when either gives check's term node for node (type, term,
helpers) with Init's stored one, the run's, or check's error is the run's first error.

Then the census: convert alone over every module of the corpus (no check), the causes ranked.
Untrusted test tooling: a converted text is only ever checked by the kernel.
"""
import argparse
import collections
import json
import os
import pathlib
import re
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor

ROOT = pathlib.Path(__file__).resolve().parent.parent.parent
sys.path.insert(0, str(ROOT / "tests/front"))
sys.path.insert(0, str(ROOT / "tests/syntax"))
sys.path.insert(0, str(ROOT / "scripts"))
import check_simp_init as si  # noqa: E402  (check_part, dumped_entries, lean_terms, judged)
import check_parse as cp  # noqa: E402  (syntax_data)
import lean_pin  # noqa: E402

GFORTH = os.environ.get("GFORTH", "gforth")
JOBS = min(6, int(os.environ.get("CONVERT_JOBS", "4")))
BATCH = 24                       # converted theorems a check run starts with
CONVERT_LIMIT = 1800             # seconds a convert run may take
NOT_CONVERTED = re.compile(r"^not converted: (.+?): (.*) at (\d+):(\d+)$")
NO_NAME = "a name that is no local and no constant"
THEOREM_LINE = re.compile(r"^(?:protected )?theorem (\S+)$")


def cause_key(message):
    """A convert message as a cause: the form it names, with the one name it names left out
    where that varies without end (an identifier)."""
    return NO_NAME if message.startswith(NO_NAME) else message


def converted_units(text):
    """{full name: the theorem's text, from `theorem NAME` (or `protected theorem NAME`) to
    `end NAME`} of a converted file: namespace lines around a theorem give its full name and are
    dropped, and so are comment lines between theorems."""
    units, ns, current, lines = {}, [], None, []
    for line in text.splitlines():
        if current is None:
            if line.startswith("namespace "):
                ns.append(line.split()[1])
            elif line.startswith("end ") and ns and line.split()[1] == ns[-1]:
                ns.pop()
            elif THEOREM_LINE.match(line):
                current, lines = THEOREM_LINE.match(line).group(1), [line]
        else:
            lines.append(line)
            if line == f"end {current}":
                units[".".join(ns + [current])] = "\n".join(lines) + "\n"
                current = None
    return units


def renamed(unit, alias):
    """A converted theorem's text under another name (theorem NAME ... end NAME); a protected
    mark goes (the alias is in no namespace, and the mark only hides the short name from later
    uses, which an alias has none of)."""
    lines = unit.splitlines()
    lines[0] = f"theorem {alias}"
    lines[-1] = f"end {alias}"
    return "\n".join(lines) + "\n"


def lean_name(text):
    """A name as the corpus spells it (Lean's Name.toString without escapes): no guillemets."""
    return text.replace("«", "").replace("»", "")


def not_converted(stderr):
    """{full name: message} of a convert run's `not converted:` lines; an instance with no
    name under instance@LINE, the line of its first token, where Lean's range starts."""
    found = {}
    for line in stderr.splitlines():
        m = NOT_CONVERTED.match(line)
        if m:
            name = m.group(1)
            found[f"instance@{m.group(3)}" if name == "instance" else lean_name(name)] = m.group(2)
    return found


STOPPED = re.compile(r"^error (\d+):\d+ stopped: (.*)$", re.M)
PARSE_ERROR = re.compile(r"^error (\d+):\d+ (?!stopped)(.*)$", re.M)
NEAR = 60   # lines: a parse error this close after a theorem's first line is taken for its own


def convert_result(name, line, code, stderr, units, text="", kind=""):
    """The convert side of one theorem (at LINE of its file): ("ok", unit text), ("X", cause)
    or ("E", why); KIND is the keyword of the command at LINE (declaration_kind). TEXT is what the run wrote on standard output and to its file: a line
    `error L:C stopped: WHY` says the parser stopped there, so no theorem after it was read;
    any other `error L:C WHY` is a parse error (exit 4), the commands after it still read."""
    if name in units:
        return "ok", units[name]
    if code not in (0, 2, 4):
        return "E", f"convert exit {code}"
    failed = not_converted(stderr)
    for key in (name, f"instance@{line}"):
        if key in failed:
            return "X", cause_key(failed[key])
    stop = STOPPED.search(text)
    if stop and line >= int(stop.group(1)):
        return "X", "file stopped: " + stop.group(2)
    near = [(int(m.group(1)), m.group(2)) for m in PARSE_ERROR.finditer(text)
            if 0 <= int(m.group(1)) - line <= NEAR]
    if near:
        return "X", "parse error: " + min(near)[1]
    return "X", "no result: neither text nor message" + (f" ({kind})" if kind else "")


DECLARATION = re.compile(r"\b(theorem|instance|def|lemma|example|abbrev|structure)\b")


def declaration_kind(source_lines, line):
    """The first declaration keyword in the few lines of an Init source from LINE (1-based)."""
    m = DECLARATION.search("\n".join(source_lines[line - 1:line + 6]))
    return m.group(1) if m else "?"


def classify(stopped, message, verdict_line, judged):
    """The class and cause of a converted theorem from the check: STOPPED (code, line,
    unsupported) when its run stopped at it, with MESSAGE; else its VERDICT_LINE ("NAME:
    accepted ...") and, if accepted, JUDGED (check_simp_init.judged's answer)."""
    if stopped:
        code, _, unsupported = stopped
        return ("U" if unsupported else "R"), f"error {code}: " + re.sub(r"; see line:col \d+:\d+", "", message)
    if verdict_line is None:
        return "E", "no verdict from check"
    word = re.match(r"\w+", verdict_line.split(": ", 1)[-1]).group(0) if ": " in verdict_line else ""
    if word == "accepted":
        return ("K", "") if judged == "k" else ("D", judged)
    if word in ("unsupported", "unknown"):
        return "U", verdict_line.split(": ", 1)[1].strip()
    return "R", verdict_line.split(": ", 1)[1].strip() if ": " in verdict_line else verdict_line


def ranked(pairs, examples=3):
    """[(cause, count, [first names])] of (cause, name) pairs, most frequent first."""
    by = collections.defaultdict(list)
    for cause, name in pairs:
        by[cause].append(name)
    return sorted(((c, len(v), v[:examples]) for c, v in by.items()), key=lambda r: (-r[1], r[0]))


def table(title, rows, top=None):
    out = [f"{title}"]
    for cause, count, names in rows[:top]:
        out.append(f"  {count:5d}  {cause}   e.g. {', '.join(names)}")
    return out


def run(argv, **kw):
    return subprocess.run(argv, cwd=ROOT, stdin=subprocess.DEVNULL, capture_output=True,
                          text=True, **kw)


def lean_env():
    lean = lean_pin.pinned_lean()
    prefix = run([lean, "--print-prefix"], timeout=120).stdout.strip()
    return lean, dict(os.environ, PATH=f"{prefix}/bin:{os.environ.get('PATH', '')}")


def corpus(work):
    """[entry] of the corpus, shortest command first (then in Init's order)."""
    lean, env = lean_env()
    listing = work / "list.jsonl"
    out = run([lean, "-DwarningAsError=true", "--run", "tests/syntax/lean-trees.lean", "list", str(listing)], env=env, timeout=1800)
    if out.returncode != 0:
        sys.exit(f"check_convert_init: Lean failed ({out.returncode}): {out.stderr[-2000:]}")
    entries = [json.loads(l) for l in listing.read_text(encoding="utf-8").splitlines()]
    for i, e in enumerate(entries):
        e["index"] = i
    return sorted(entries, key=lambda e: (e["size"], e["index"]))


def convert_file(file, syntax, snapshot, data, conv, reuse=False):
    """bin/leanforth convert of one Init source file: (exit code, stderr, units, text); the text,
    standard output, stderr and exit code are kept in CONV, and REUSE reads them again."""
    out = conv / (str(file).split("/src/lean/")[-1].replace("/", ".") + ".lf")
    kept = {k: conv / (out.name + k) for k in (".err", ".out", ".code")}
    if reuse and all(p.exists() for p in kept.values()):
        code, err, stdout = (int(kept[".code"].read_text()), kept[".err"].read_text(encoding="utf-8"),
                             kept[".out"].read_text(encoding="utf-8"))
    else:
        argv = ["bin/leanforth", "convert", "--syntax", str(syntax), "--snapshot", str(snapshot),
                "--elab-data", str(data), "-o", str(out), str(file)]
        try:
            done = run(argv, timeout=CONVERT_LIMIT, env=dict(os.environ, GFORTH=GFORTH))
            code, err, stdout = done.returncode, done.stderr, done.stdout
        except subprocess.TimeoutExpired:
            code, err, stdout = -9, "timeout", ""
        kept[".err"].write_text(err, encoding="utf-8")
        kept[".out"].write_text(stdout, encoding="utf-8")
        kept[".code"].write_text(str(code))
    text = out.read_text(encoding="utf-8") if out.exists() and code in (0, 2, 4) else ""
    return code, err, converted_units(text), text + stdout


def convert_files(files, syntax, snapshot, data, conv, reuse=False):
    """{file: (code, stderr, units, text)} of the files, JOBS runs at a time."""
    with ThreadPoolExecutor(max_workers=JOBS) as pool:
        results = pool.map(lambda f: convert_file(f, syntax, snapshot, data, conv, reuse), files)
        return dict(zip(files, results))


def lean_program(work, name):
    """WORK/NAME: tests/front/sx-print.lean then tests/convert/NAME, the program a run reads."""
    program = work / name
    program.write_text((ROOT / "tests/front/sx-print.lean").read_text(encoding="utf-8")
                       + (ROOT / "tests/convert" / name).read_text(encoding="utf-8"), encoding="utf-8")
    return program


def renamed_dump(lines):
    """The dump lines of LINES ("== KEY.. CONSTANT" heads, a constant's lines after its head)
    named by alias: [(head words, line)] where a head's words are (alias, constant) after
    the caller's mapping; each constant's lines and its helpers' named after the alias, a
    helper being any constant REAL._X (simp's _simp_N, omega's and abstractNestedProofs'
    _proof_N_M; converter batch 1h, where omega's were left under Lean's name)."""
    text, alias, real = [], None, None
    for words, line in lines:
        if words is not None:
            alias, real = words
        elif alias and real and line.startswith(real):
            text.append(alias + line[len(real):].replace(f"{real}._", f"{alias}._"))
    return si.lean_terms("\n".join(text) + "\n")


def init_rows(stdout, aliases):
    """init-terms.lean's output read: {alias: row}, a head "== NAME MODULE CONSTANT" naming the
    theorem by its user name and module (ALIASES: {(name, module): alias})."""
    def heads(line):
        if not line.startswith("== "):
            return None, line
        _, user, module, real = line.split(" ", 3)
        return (aliases.get((user, module)), real), line
    return renamed_dump(heads(l) for l in stdout.splitlines())


def lean_rows(entries, aliases, work):
    """pinned Lean's rows (check_simp_init's lean_terms) of Init's theorems ENTRIES, named by
    their ALIASES ({(name, module): alias})."""
    lean, env = lean_env()
    names = work / "names.txt"
    names.write_text("".join(f"{e['name']} {e['module']}\n" for e in entries), encoding="utf-8")
    program = lean_program(work, "init-terms.lean")
    out = run([lean, "-DwarningAsError=true", "--run", str(program), str(names)], env=env, timeout=3600)
    if out.returncode != 0:
        sys.exit(f"check_convert_init: Lean's terms failed ({out.returncode}): {out.stderr[-2000:]}")
    return init_rows(out.stdout, aliases)


def rerun_rows(stdout):
    """init-rerun.lean's output read: ({alias: row}, {alias: first error}); a head
    "== ALIAS CONSTANT" before the constant's dump, "== ALIAS error MESSAGE", "== ALIAS missing"."""
    errors = {}
    def heads(line):
        if not line.startswith("== "):
            return None, line
        _, alias, rest = line.split(" ", 2)
        if rest.startswith("error ") or rest == "missing":
            errors[alias] = rest
            return (None, None), line
        return (alias, rest), line
    rows = renamed_dump(heads(l) for l in stdout.splitlines())
    return rows, errors


def lean_reruns(entries, work):
    """pinned Lean's own runs of ENTRIES' texts on the whole of Init (init-rerun.lean)."""
    if not entries:
        return {}, {}
    lean, env = lean_env()
    wanted = work / "rerun.txt"
    wanted.write_text("".join(f"{e['alias']} {e['line']} {e['file']}\n" for e in entries), encoding="utf-8")
    program = lean_program(work, "init-rerun.lean")
    out = run([lean, "-DwarningAsError=true", "--run", str(program), str(wanted)], env=env, timeout=3600)
    if out.returncode != 0:
        sys.exit(f"check_convert_init: Lean's runs failed ({out.returncode}): {out.stderr[-2000:]}")
    return rerun_rows(out.stdout)


def simp_origins(data):
    """The default simp set's lemmas of the elaboration data DATA: {dotted name: JSON name}."""
    out = {}
    with open(data, encoding="utf-8") as f:
        for line in f:
            if line.startswith('{"simp_lemma"'):
                name = json.loads(line)["simp_lemma"]["origin"]
                out[".".join(str(p) for p in name)] = json.dumps(name, separators=(",", ":"))
    return out


def before_rows(stdout):
    """init-before.lean's output read: ({module: direct imports}, {(name, module): (module index,
    line, full name)}, {JSON name: (module index, line)})."""
    imports, theorems, places = collections.defaultdict(set), {}, {}
    for line in stdout.splitlines():
        f = line.split(" ")
        if f[0] == "I":
            imports[int(f[1])].add(int(f[2]))
        elif f[0] == "T" and len(f) == 6:
            theorems[(f[1], f[2])] = (int(f[3]), int(f[4]), f[5])
        elif f[0] == "N" and len(f) == 4:
            places[f[1]] = (int(f[2]), int(f[3]))
    return imports, theorems, places


def imported(imports, module):
    """Every module MODULE imports, directly or not."""
    seen, todo = set(), [module]
    while todo:
        for j in imports[todo.pop()] - seen:
            seen.add(j)
            todo.append(j)
    return seen


def hidden(theorem, imports, places, origins):
    """The dotted names of ORIGINS ({dotted: JSON}) not declared before THEOREM (module, line,
    full name) in Lean's build: T itself, a lemma of a module its module does not import, and one
    of its own module at or below its line (or with no line)."""
    module, line, full = theorem
    seen = imported(imports, module)

    def before(text, js):
        i, at = places.get(js, (-1, -1))
        if text == full:
            return False
        return (i in seen and i != module) or (i == module and 0 <= at < line)
    return sorted(t for t, js in origins.items() if not before(t, js))


def before_hides(entries, data, work):
    """{alias: hide file} of ENTRIES: each theorem's lemmas of hidden(), one a line."""
    if not entries:
        return {}
    lean, env = lean_env()
    origins = simp_origins(data)
    request = work / "before.txt"
    request.write_text("".join(f"T {e['module']} {e['name']}\n" for e in entries)
                       + "".join(f"N {js}\n" for js in origins.values()), encoding="utf-8")
    out = run([lean, "-DwarningAsError=true", "--run", str(ROOT / "tests/convert/init-before.lean"),
               str(request)], env=env, timeout=3600)
    if out.returncode != 0:
        sys.exit(f"check_convert_init: Lean's declaration places failed ({out.returncode}): "
                 f"{out.stderr[-2000:]}")
    imports, theorems, places = before_rows(out.stdout)
    hides = {}
    (work / "hide").mkdir(parents=True, exist_ok=True)
    for e in entries:
        theorem = theorems.get((e["name"], e["module"]))
        if theorem is None:
            continue
        hides[e["alias"]] = work / "hide" / f"{e['alias']}.txt"
        hides[e["alias"]].write_text("".join(f"{t}\n" for t in hidden(theorem, imports, places, origins)),
                                     encoding="utf-8")
    return hides


def before_checks(hides, snapshot, data, work):
    """{alias: check_batches' answer} of each text of HIDES checked alone with its hide file."""
    def one(alias):
        left, stopped, messages = [alias], {}, {}
        try:
            out = si.check_part(left, work / f"before-{alias}.lf", snapshot, data, work, stopped,
                                messages, ("--simp-hide", str(hides[alias])))
        except (si.Failure, subprocess.TimeoutExpired) as e:
            return alias, ("failed", str(e)[:200], None)
        if alias in stopped:
            return alias, ("stopped", stopped[alias], messages[alias])
        line = next((l for l in out.splitlines() if l.startswith(f"{alias}: ")), None)
        return alias, ("ran", line, si.dumped_entries(out, left)[alias])
    with ThreadPoolExecutor(max_workers=JOBS) as pool:
        return dict(pool.map(one, list(hides)))


def as_before(alias, cls, answer, rows):
    """A D or R (CLS) of ALIAS re-checked with the library before the theorem (ANSWER, as
    check_batches gives one): ("S", why) when its term is Init's stored one (ROWS) node for node."""
    if answer is not None and judge(alias, answer, rows)[0] == "K":
        return "S", "the term of Init with the library as it was before the theorem (--simp-hide)"
    return cls


def as_lean_on_init(alias, cls, answer, row, error):
    """A D or R (CLS, its cause) of ALIAS against pinned Lean's own run on the whole of Init:
    ("S", why) when check's term is the run's node for node (ROW, judged as judge does) or
    check's rejection has the run's first ERROR (its message, check's own being Lean's text);
    else CLS unchanged."""
    if cls[0] == "D" and row is not None and answer[0] == "ran":
        entry = answer[2]
        if entry[0] == "accepted" and si.judged(row, si.helpers_named(alias, entry)) == "k":
            return "S", "the term of Lean's own run on the whole of Init"
    if cls[0] == "R" and error and error.startswith("error "):
        message = error[len("error "):].strip()
        if message and message in cls[1]:
            return "S", f"rejected as Lean's own run on the whole of Init: {message}"
    return cls


def check_batches(texts, snapshot, data, work):
    """{alias: ("stopped", (code, line, unsupported), message) | ("ran", verdict line, entry)} of
    the converted texts {alias: text}, checked BATCH at a time, JOBS batches at a time."""
    (work / "lf").mkdir(parents=True, exist_ok=True)
    for alias, text in texts.items():
        (work / "lf" / f"{alias}.lf").write_text(text, encoding="utf-8")
    names = list(texts)
    groups = [names[i:i + BATCH] for i in range(0, len(names), BATCH)]

    def one(k):
        left, stopped, messages = list(groups[k]), {}, {}
        try:
            out = si.check_part(left, work / f"batch-{k}.lf", snapshot, data, work, stopped, messages)
        except (si.Failure, subprocess.TimeoutExpired) as e:
            return {a: ("failed", str(e)[:200], None) for a in groups[k]}
        entries = si.dumped_entries(out, left)
        result = {a: ("stopped", stopped[a], messages[a]) for a in stopped}
        for a in left:
            line = next((l for l in out.splitlines() if l.startswith(f"{a}: ")), None)
            result[a] = ("ran", line, entries[a])
        return result

    with ThreadPoolExecutor(max_workers=JOBS) as pool:
        merged = {}
        for part in pool.map(one, range(len(groups))):
            merged.update(part)
    return merged


def judge(alias, answer, rows):
    """(class, cause) of a converted theorem from check_batches' answer and Lean's rows."""
    kind = answer[0]
    if kind == "failed":
        return "E", answer[1]
    if kind == "stopped":
        return classify(answer[1], answer[2], None, None)
    _, line, entry = answer
    row = rows.get(alias)
    if row is None or "type" not in row or "term" not in row:
        return "E", "no term from pinned Lean"
    judged = si.judged(row, si.helpers_named(alias, entry)) if entry[0] == "accepted" else None
    return classify(None, "", line, judged)


def check_command(snapshot, data, work, alias):
    return (f"GFORTH={GFORTH} bin/leanforth check --snapshot {snapshot} --elab-data {data} "
            f"{work / 'lf' / (alias + '.lf')}")


def main(argv):
    ap = argparse.ArgumentParser()
    ap.add_argument("snapshot")
    ap.add_argument("data")
    ap.add_argument("work")
    ap.add_argument("--syntax")
    ap.add_argument("-n", type=int, default=300)
    ap.add_argument("--no-census", action="store_true")
    ap.add_argument("--reuse", action="store_true", help="read each module's kept convert run, if any")
    ap.add_argument("--report")
    args = ap.parse_args(argv[1:])
    snapshot, data, work = (pathlib.Path(p).resolve() for p in (args.snapshot, args.data, args.work))
    missing = [str(p) for p in (snapshot, data) if not p.exists()]
    if missing:
        print(f"check_convert_init: SKIPPED, NOT RUN: no {', '.join(missing)}.")
        return 1 if os.environ.get("REQUIRE_INIT_SNAPSHOT") == "1" else 0
    conv = work / "conv"
    conv.mkdir(parents=True, exist_ok=True)
    begun = time.time()
    syntax = cp.syntax_data(work, pathlib.Path(args.syntax).resolve() if args.syntax else None)
    entries = corpus(work)
    first = entries[:args.n]
    stamps = {"list": time.time() - begun}
    log = []

    def say(*lines):
        for line in lines:
            print(line, flush=True)
            log.append(line)

    sources = {}

    def kind_of(e):
        if e["file"] not in sources:
            sources[e["file"]] = pathlib.Path(e["file"]).read_text(encoding="utf-8").split("\n")
        return declaration_kind(sources[e["file"]], e["line"])

    # 1. convert the modules of the first N, check what converted
    t = time.time()
    results = convert_files(sorted({e["file"] for e in first}), syntax, snapshot, data, conv, args.reuse)
    stamps["convert first N"] = time.time() - t
    classes, causes, texts, bugs = {}, [], {}, []
    for k, e in enumerate(first):
        code, err, units, text = results[e["file"]]
        state, what = convert_result(e["name"], e["line"], code, err, units, text, kind_of(e))
        e["alias"] = f"hand_c{e['index']}"
        if state == "ok":
            texts[e["alias"]] = renamed(what, e["alias"])
        else:
            classes[e["name"]] = (state, what)
    t = time.time()
    done = {}
    if texts:
        rows = lean_rows([e for e in first if e["alias"] in texts],
                         {(e["name"], e["module"]): e["alias"] for e in first}, work)
        done = check_batches(texts, snapshot, data, work)
        judged = {e["alias"]: judge(e["alias"], done[e["alias"]], rows) for e in first if e["alias"] in texts}
        again = [e for e in first if judged.get(e["alias"], ("",))[0] in ("D", "R")]
        hides = before_hides(again, data, work)
        befores = before_checks(hides, snapshot, data, work)
        for e in again:
            judged[e["alias"]] = as_before(e["alias"], judged[e["alias"]], befores.get(e["alias"]), rows)
        again = [e for e in again if judged[e["alias"]][0] in ("D", "R")]
        rerun, errors = lean_reruns(again, work)
        for e in first:
            if e["alias"] in texts:
                cls = judged[e["alias"]]
                if e in again:
                    cls = as_lean_on_init(e["alias"], cls, done[e["alias"]], rerun.get(e["alias"]), errors.get(e["alias"]))
                classes[e["name"]] = cls
                if cls[0] in "DRE":
                    bugs.append(f"{cls[0]} {e['name']} ({e['alias']}): {cls[1]}: "
                                f"{check_command(snapshot, data, work, e['alias'])}")
    stamps["check"] = time.time() - t
    counts = collections.Counter(c for c, _ in classes.values())
    say(f"check_convert_init: the first {len(first)} of {len(entries)} theorems, shortest first: "
        + ", ".join(f"{c} {counts[c]}" for c in "XUKSDRE"))
    for c, title in (("X", "X (convert stopped), by cause"), ("U", "U (check: not supported), by cause"),
                     ("S", "S (as Lean's own run on the whole of Init), by cause")):
        say(*table(title, ranked((cause, e["name"]) for e in first
                                 for cl, cause in [classes[e["name"]]] if cl == c)))
    say(*(["bugs (D, R, E):"] + [f"  {b}" for b in bugs] if bugs else ["bugs (D, R, E): none"]))

    # 2. the census: convert alone over every module of the corpus
    census = None
    if not args.no_census:
        t = time.time()
        rest = sorted({e["file"] for e in entries} - set(results))
        results.update(convert_files(rest, syntax, snapshot, data, conv, args.reuse))
        stamps["convert the rest"] = time.time() - t
        ok, stops, errors = 0, [], 0
        for e in entries:
            code, err, units, text = results[e["file"]]
            state, what = convert_result(e["name"], e["line"], code, err, units, text, kind_of(e))
            ok += state == "ok"
            errors += state == "E"
            if state != "ok":
                stops.append((what, e["name"]))
        census = (ok, len(entries), errors, ranked(stops))
        say(f"census: of {len(entries)} theorems of the corpus {ok} converted, {len(entries) - ok} not "
            f"({errors} by a crash or timeout)", *table("X causes, ranked", census[3], 10))
    say("run times (s): " + ", ".join(f"{k} {v:.0f}" for k, v in stamps.items())
        + f", total {time.time() - begun:.0f}")
    if args.report:
        lines = list(log)
        lines += table("all X causes of the first N", ranked((c, n) for n, (cl, c) in classes.items() if cl == "X"))
        lines += table("all U causes of the first N", ranked((c, n) for n, (cl, c) in classes.items() if cl == "U"))
        if census:
            lines += table("all causes of the census", census[3])
        lines += [f"K {n}" for n, (cl, _) in classes.items() if cl == "K"]
        pathlib.Path(args.report).write_text("\n".join(lines) + "\n", encoding="utf-8")
    (work / "convert-init.log").write_text("\n".join(log) + "\n", encoding="utf-8")
    return 1 if bugs or (census and census[2]) else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
