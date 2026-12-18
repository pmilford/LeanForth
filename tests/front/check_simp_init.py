#!/usr/bin/env python3
"""by-simp on Init's one-line simp proofs against pinned Lean's re-run (simp group 4, pass 3;
make reference-simp-init, tests/front/simp-init.sh; the measurement of
docs/development/measurements/simp-init-2026-11-26).

    python3 tests/front/check_simp_init.py LEAN.ndjson EXPORT DATA SNAPSHOT WORK [--only N,..]

LEAN.ndjson is tests/front/simp-init.lean's output: one line per measured theorem with pinned
Lean's re-run (closed or not, its term), and the theorem as LeanForth text ("lf") or why it
cannot be written ("lf_why"). EXPORT is Init's export (its manifest beside it, naming DATA's
records), DATA its format-4.1 elaboration data (4.2 with SIMP_INIT_EQNS=1, EXPORT then Init
with its equations, tests/front/simp-init.sh), SNAPSHOT that export's snapshot (make parallel-init),
WORK a folder for the texts and the runs.

1. N: the theorems of shape `simp` and `simp [..]`, and (simp family slice 3c) the shape simpa:
   `simpa`, `simpa [..]` and `simpa only [..]`, each with or without `using e` (written only when
   e is a name), and (simp family slice 4b) the shape simp_all: `simp_all`, `simp_all [..]`,
   `simp_all only` and `simp_all only [..]`; each one that can be written is a file
   WORK/lf/si_NNNN.lf with by-simp, by-simp[ ... ], simpa's word or simp_all's. The report
   gives N, written, equal (K), different and not supported yet for each shape too.
2. tests/front/simp-init.fs (Gforth 1.0) runs every file against EXPORT and DATA in one process:
   ok, or the authoring error with the backtrace of its first unsupported throw.
3. The texts that ran go into files of at most PART_TEXTS texts, WORK/ran-K.lf (each under
   the checker's 1024 declarations), each checked by bin/leanforth's own check
   against SNAPSHOT and DATA (gforth-fast src/main.fs tests/front/elab-dump.fs, cli-dump-kinds: each
   declaration printed as it is handed to the kernel); a text that stops there is taken out
   and its file checked again.
4. Each theorem the kernel accepted is compared with Lean's: its type with Lean's statement
   and its value with Lean's re-run term, node for node, and each helper theorem the text
   handed to the kernel (n._simp_1_k) with the one Lean's re-run made: the same names, and
   for each its universe parameters, type and value (review B3, second half). K counts those
   equal to all.

5. The fixed cases of tests/front/simp-init-cases/ (each file's Lean twin in its first lines:
   the review of simp group 4's B1 probes, simp batch 3's M2 twins, simp batch 4's perm
   twins and task F's getFunInfo twins) run in step 2 beside the
   texts, each as its "\\ Expect:" line says (none: error 99): "error 99" must stop not
   supported yet, never be accepted with another term nor refused with Lean's error; "error
   N" (a wrong twin, which pinned Lean refuses: twins-wrong.lean) must stop with error N;
   "accepted" must be accepted in step 3 with the type and value pinned Lean gives its twin
   (twins.lean's dump, lean-terms.txt), node for node, and with its helper theorems. A case with a "\\ Needs: eqns" line
   (it uses a lemma or helper only Init's equation layer exports: case u8_lt meets
   UInt8.lt_irrefl, whose proof UInt8.lt_irrefl._simp_1 the plain export lacks) is held to
   its Expect line only with that layer (DATA of format 4.2, 4.3 or 4.4, SIMP_INIT_EQNS=1); without it,
   it must stop with error 99; a "\\ Needs: refl" line is held to it only with format 4.4's
   @[refl] lemmas (batch 12), and without them must stop with rfl's error 93; a "\\ Needs:
   coe" line, only with format 4.4's coe_decl tags (batch 13: a coercion found is expanded),
   and without them must stop with the coercion's error 131. And DATA's
   simproc records must be
   tests/front/simp-data/init-simprocs.fs's (each a row of simp/simprocs/guards.fs's table or
   a port): a new Lean's simproc fails the run.

The report says K of N; U, the theorems not supported (error 99) by reason, the reason
the word that refused (the backtrace's first frame outside meta-must.fs; for the unifier's
refusals also the step that refused, src/front/defeq.fs's lf-defeq-why); the other
errors by code; the theorems that cannot be written by why. Four counts must be 0, else
the run fails and names them (a BUG): accepted with a term other than Lean's, accepted with a
helper theorem other than Lean's, accepted where
Lean's re-run fails, and accepted with a statement LeanForth elaborates differently from
Lean's (the dumped types differ): simp-init.lean writes a text only when pinned Lean reads
its Lean twin as the theorem's own statement (review of simp group 4, M2), so a difference
is LeanForth's elaborator's. A fifth (review of simp batch 5, M1): rejected where Lean
closes it, a definite answer of the proof (an error that does not say "not supported yet",
at the `:= by` line or the tactic's, or a run with no error recorded) on a theorem Lean's
re-run closes; each is printed, and one not in ALLOW (tests/front/simp-init-rejected.txt,
one Lean name and its reason a line) fails the run. A sixth (re-check of simp batch 5, R3):
statement refused where Lean reads it, an error before the `:= by` line, on a theorem Lean's
re-run closes, that neither says "not supported yet" nor is a step not ported yet
(STATEMENT_UNPORTED), under the same ALLOW rule. The report goes to WORK/report.json and
standard output.
"""
import collections
import json
import os
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent.parent
sys.path.insert(0, str(ROOT / "tests/support"))
import toolchain  # noqa: E402  (tests/support/toolchain.py)
GFORTH = os.environ.get("GFORTH", "gforth")
OPTIONS = toolchain.gforth_options()   # scripts/gforth-options: bin/leanforth's stack sizes
FRAME = re.compile(r"^\s*(\S+\.fs):(\d+):\d+:\s+\d+\s+\$[0-9A-Fa-f]+\s+(\S+)")
ERROR = re.compile(r"error (\d+) at line:col (\d+):\d+(.*)")   # its line's rest: the message
UNSUPPORTED = "not supported yet"   # each unsupported outcome's message (src/author/errors.fs)
WHY = re.compile(r"<why>(.*?)</why>")   # lf-defeq-why at the first unsupported throw
SIMPROC = re.compile(r"<simproc>(.*?)</simproc>")   # lf-simproc-why: the simproc tried last
NAME = r"(si_\d+|case_\w+|hand_\w+)"   # a text's theorem, a fixed case's, a hand proof's
# (tests/front/check_hand_init.py, batch 10: lean_terms, check_part, dumped_entries, judged)
VERDICT = re.compile(NAME + r": (accepted|rejected|unknown|unsupported)\S*")
STALE = ("(this build: ", "carry: a snapshot of verdict version",
         "this build reads snapshots of verdict versions", "newer than this build's",
         "the snapshot was refused")
# The word that refused, by file and word (or a text its line holds): the reason.
SKIPPED = ("tests/front/simp-init.fs", "tactic-run.fs", "author/errors.fs", "/share/gforth/")
# The Meta layer's throwing faces (front/meta-must.fs): the engine that refused.
META = {"lf-defeq!": "unification (isDefEq) not supported",
        "lf-defeq-approx!": "unification (isDefEq) not supported",
        "lf-whnf!": "whnf not supported", "lf-whnf-r!": "whnf not supported",
        "lf-whnf-d!": "whnf not supported", "lf-infer!": "type inference not supported",
        "lf-is-prop!": "type inference not supported", "lf-level!": "type inference not supported",
        "lf-instantiate!": "instantiation not supported"}
REASONS = [
    ("simp/args.fs", "sar-decl", "swap if", "bracket: a theorem with <- (Lean's auxiliary lemma)"),
    ("simp/args.fs", "sar-decl", "lf-is-prop!", "bracket: a definition or simproc (unfold)"),
    ("simp/args.fs", None, None, "bracket: another item"),
    ("simp/theorems.fs", "lf-simp-thm-usable", None, "left-out helper (a lemma the export lacks or the decoder refuses, reached in candidate order)"),
    ("simp/theorems.fs", "sth-same-keys", None, "recorded keys not the statement's (no_index)"),
    ("simp/theorems.fs", "sth-perm-same", None, "lemma form: isPerm not the record's perm flag"),
    ("simp/theorems.fs", None, None, "lemma form (theorems.fs {word})"),
    ("simp/simprocs.fs", None, None, "simproc family (guard only){simproc}"),
    ("simp/simprocs/", None, None, "simproc family (port){simproc}"),
    ("simp/discharge.fs", "dis-eqn", None,
     "conditional rule: an equation theorem's hypothesis (unifyEq?)"),
    ("simp/discharge.fs", None, None, "conditional rule (discharge.fs {word})"),
    ("ac-lt.fs", None, None, "perm lemma: acLt (ac-lt.fs {word})"),
    ("simp/rewrite.fs", None, "lf-simp-discharge", "conditional rule (the discharger)"),
    ("simp/main.fs", "sm-class-proj", "lf-simp-unfold?",
     "unfold (a class projection the set unfolds, reduceProjFn?)"),
    ("simp/main.fs", "sm-class-proj", None, "projection: a class projection of a constructor"),
    ("simp/main.fs", "sm-iota-of", None, "matcher, recursor or quotient (reduceStep's iota)"),
    ("simp/main.fs", "sm-match-check", None, "matcher, recursor or quotient (simpMatch)"),
    ("simp/main.fs", "sm-beta-check", None, "reduceStep: beta behind an annotation"),
    ("simp/main.fs", "sm-zeta-check", None, "reduceStep: a let (zeta)"),
    ("simp/main.fs", "sm-reduce", None, "reduceStep: past reduce's bound"),
    ("simp/main.fs", "sm-bind", "sm-proof-binder? if lf-unported",
     "contextual (simp_all): a binder over a proof"),
    ("simp/main.fs", "sm-arrow", "sm-ctx-arrow? if lf-unported",
     "contextual (simp_all): an arrow between two propositions"),
    ("simp/main.fs", None, None, "walk (main.fs {word})"),
    ("simp/dsimp.fs", "dsp-pre", None, "dsimp: an annotation (mdata) node"),
    ("simp/dsimp.fs", "dsp-check", None, "dsimp: a dsimproc's continue with a new term"),
    ("simp/dsimp.fs", None, None, "dsimp (dsimp.fs {word})"),
    ("transform.fs", None, None, "dsimp's transform (transform.fs {word})"),
    ("telescope.fs", "lf-binder-local", None, "a binder with no record (withLocalDecl)"),
    ("simp/congr.fs", None, None, "congruence (congr.fs {word})"),
    ("simp/types.fs", "lf-simp-congr-fun", None, "congruence: a function's proof (congrFun, SL1b)"),
    ("simp/types.fs", "lf-simp-sides", None, "a rule whose statement is no Eq (a helper theorem, SL3d)"),
    ("simp/types.fs", None, None, "types.fs {word}"),
    ("simp/preprocess.fs", None, None, "bracket hypothesis preprocessing"),
    ("simp/default-set.fs", None, None, "default set"),
]
GROUPS = [("simproc family", ("simproc family",)), ("left-out helper", ("left-out",)),
          ("conditional rule", ("conditional",)), ("unfold", ("unfold",)),
          ("matcher", ("matcher",)), ("<- theorem item", ("with <-",)),
          ("isDefEq", ("unification",)), ("congruence", ("congruence",)),
          ("contextual", ("contextual",))]


class Failure(Exception):
    pass


def enclosing(path, line):
    """The colon definition of path holding line, and that line's text."""
    lines = pathlib.Path(path).read_text(encoding="utf-8").splitlines()
    text = lines[line - 1] if 0 < line <= len(lines) else ""
    for k in range(line - 1, -1, -1):
        m = re.match(r"^:\s+(\S+)", lines[k]) if k < len(lines) else None
        if m:
            return m.group(1), text
        if lines[k].startswith(":noname"):
            return ":noname", text
    return "?", text


PASSING = ("meta-must.fs", "meta-config.fs")   # the Meta layer's faces and its with-config wrapper


def caller(frames):
    """The first frame outside the skipped files and PASSING, as 'file word': the word that
    asked the Meta layer (simp family slice 2: the isDefEq refusals by caller)."""
    for path, line, _ in frames:
        if not any(skip in path for skip in SKIPPED + PASSING):
            return f"{path.split('/src/front/', 1)[-1]} {enclosing(path, line)[0]}"
    return "?"


UNIFIER = ("lf-defeq!", "lf-defeq-approx!")   # the faces whose refusals carry lf-defeq-why


def reason(frames, step="", simproc=""):
    """The reason of a refusal, from its backtrace's frames (file, line, word called); a Meta
    layer's refusal names the word that asked it, the unifier's also its step (STEP, the
    record's lf-defeq-why) when it names one; a simproc's refusal names the simproc (SIMPROC,
    simprocs.fs's lf-simproc-why: the one tried last, so the one that refused)."""
    named = f": {simproc}" if simproc else ""
    for k, (path, line, _) in enumerate(frames):
        if any(skip in path for skip in SKIPPED):
            continue
        word, text = enclosing(path, line)
        if path.endswith("meta-must.fs"):
            if word in META:
                sub = f": {step}" if step and word in UNIFIER else ""
                return f"{META[word]}{sub} (from {caller(frames[k + 1:])})"
            continue
        rel = path.split("/src/front/", 1)[-1]
        for where, name, holds, why in REASONS:
            if where in rel and (name is None or name == word) and (holds is None or holds in text):
                return why.format(word=word, simproc=named)
        return f"other ({rel} {word})"
    return "a refusal of the tactic's own (no unsupported throw recorded)"


def group(why):
    for name, keys in GROUPS:
        if any(k in why for k in keys):
            return name
    return "other"


CASES = ROOT / "tests/front/simp-init-cases"
SIMPROCS = ROOT / "tests/front/simp-data/init-simprocs.fs"


def expected(text, eqns, merged=None, refl=None):
    """A fixed case's "\\ Expect:" line: "accepted", or the error code (99 when none). A case
    with a "\\ Needs: eqns" line uses a lemma or helper only Init's equation layer exports (the
    SIMP_INIT_EQNS=1 run, eqns true): without it, it must stop not supported yet (99). A case
    with a "\\ Needs: refl" line reads format 4.4's @[refl] lemmas (refl; by default as eqns),
    which only data of that format carries: without them, rfl on a relation other than Eq
    stops not supported yet at the tactic (93); one with a "\\ Needs: coe" line, format 4.4's
    coe_decl tags (batch 13): without them, a coercion found stops not supported yet (131). A
    case with a "\\ Unmerged: error N" line reads a library binder whose kind only format 4.3's
    merged-binder list (merged; by default as eqns) gives as Lean's own: without it, N."""
    if not eqns and re.search(r"^\\ Needs: eqns$", text, re.M):
        return 99
    refl = eqns if refl is None else refl
    for need, code in (("refl", 93), ("coe", 131)):
        if not refl and re.search(rf"^\\ Needs: {need}$", text, re.M):
            return code
    unmerged = re.search(r"^\\ Unmerged: error (\d+)$", text, re.M)
    if unmerged and not (eqns if merged is None else merged):
        return int(unmerged.group(1))
    m = re.search(r"^\\ Expect: (accepted|error (\d+))", text, re.M)
    return 99 if not m else "accepted" if m.group(1) == "accepted" else int(m.group(2))


def data_version(data):
    """DATA's format version, as its header says."""
    with open(data, encoding="utf-8") as lines:
        return json.loads(lines.readline())["elab_data"]["format_version"]


def eqns_data(data):
    """Whether DATA is the data of Init with its equation layer: its header's format 4.2, 4.3
    (also the merged-binder list) or 4.4 (also the @[refl] lemmas)."""
    return data_version(data) in ("4.2", "4.3", "4.4")


def add_cases(work, eqns, merged=False, refl=False):
    """The fixed cases, written beside the texts and added to the list: {name: expected}, as
    a run with the equation layer (eqns) or without expects them. An accepted case's theorem
    is named as its text (case_STEM), so step 3 finds it."""
    names = {}
    for path in sorted(CASES.glob("*.lf")):
        name, text = f"case_{path.stem}", path.read_text(encoding="utf-8")
        names[name] = expected(text, eqns, merged, refl)
        if expected(text, True, True) == "accepted" and f"theorem {name}\n" not in text:
            raise Failure(f"{path}: an accepted case's theorem must be named {name}")
        (work / "lf" / f"{name}.lf").write_text(text, encoding="utf-8")
    with open(work / "list.txt", "a", encoding="utf-8") as out:
        out.writelines(f"{work / 'lf' / n}.lf\n" for n in names)
    return names


HELPER = r"_(?:simp|proof)_"   # a theorem's helpers: simp's _simp_N_k, omega's _proof_N_M


def helper_names(n, text):
    """TEXT with theorem N's helpers named after THEOREM (N._simp_1 is THEOREM._simp_1)."""
    return re.sub(re.escape(n) + r"\.(" + HELPER + ")", r"THEOREM.\1", text)


def lean_terms(text=None):
    """Pinned Lean's dump of the accepted cases' twins (twins.lean; TEXT, else lean-terms.txt):
    {name: row}, a row as judged reads one (closed, its type and term, and its helper theorems,
    the lines CASE._simp_1_k, as helper_decls named THEOREM._simp_1_k: review of simp batch 5,
    B1's case_getd_cons_zero_only), each helper's name in a term written THEOREM._simp_1_k too,
    as helpers_named writes LeanForth's; so too omega's THEOREM._proof_1_1 (HELPER, converter
    batch 1h: its proof is all in the helper)."""
    rows, helpers = collections.defaultdict(lambda: {"closed": True}), collections.defaultdict(dict)
    if text is None:
        text = (CASES / "lean-terms.txt").read_text(encoding="utf-8")
    for line in text.splitlines():
        m = re.match(r"^(case_\w+|hand_\w+) (type|value) (.*)$", line)
        h = re.match(r"^(case_\w+|hand_\w+)\.(" + HELPER + r"\S+) (type|value) (.*)$", line)
        if m:
            term = helper_names(m.group(1), m.group(3))
            rows[m.group(1)]["type" if m.group(2) == "type" else "term"] = term
        elif h:
            helpers[h.group(1), h.group(2)][h.group(3)] = helper_names(h.group(1), h.group(4))
    for (case, name), decl in helpers.items():
        rows[case].setdefault("helper_decls", []).append(dict(decl, name=f"THEOREM.{name}"))
    return rows


def case_bugs(cases, ran1, checked, stopped):
    """Each fixed case against its expectation: the BUG lines."""
    bugs, lean = [], lean_terms()
    for n, want in cases.items():
        code = stopped.get(n, ran1.get(n, (-3,)))[0]
        if want != "accepted":
            if code != want:
                bugs.append(f"{n}: error {code}, expected {want}")
        elif n not in checked:
            bugs.append(f"{n}: error {code}, expected accepted with pinned Lean's terms")
        elif n not in lean:
            bugs.append(f"{n}: no pinned Lean terms (lean-terms.txt)")
        else:
            verdict = judged(lean[n], helpers_named(n, checked[n]))
            if verdict != "k":
                bugs.append(f"{n}: {verdict}, expected accepted with pinned Lean's terms")
    return bugs


def simprocs_listed(data):
    """DATA's simproc records against the committed list: the differences, as text."""
    listed = {tuple(line.split()[1:4]) for line in SIMPROCS.read_text(encoding="utf-8").splitlines()
              if line.startswith("init-simproc: ")}
    found = set()
    for line in open(data, encoding="utf-8"):
        if line.startswith('{"simproc"'):
            r = json.loads(line)["simproc"]
            name = ".".join(str(p) for p in r["name"]).split("._@.")[0]
            found.add((name, "post" if r["post"] else "pre", "d" if r["dsimproc"] else "s"))
    return sorted(f"{' '.join(t)} ({'not listed' if t in found else 'not in the data'})"
                  for t in found ^ listed)


SHAPES = ("bare", "brackets", "simpa", "simp_all")
WORD = {"simpa": "by-simpa", "simp_all": "by-simp-all"}   # a shape's word (simp's otherwise)


def lean_rows(path):
    rows = [json.loads(line) for line in open(path, encoding="utf-8") if line.startswith("{")]
    return [r for r in rows if r.get("shape") in SHAPES]


def by_shape(rows, names, k, bugs, unsupported_names, rejections):
    """Per shape: N, written, K, different (accepted with a term or helper other than Lean's),
    rejected where Lean closes it (REJECTIONS, review of simp batch 5, M1) and not supported
    yet, with its reasons (UNSUPPORTED_NAMES: each text's reason; simp family slice 3c:
    simpa's one-liners counted beside simp's)."""
    out = collections.OrderedDict()
    for shape in SHAPES:
        mine = [r for r in rows if r["shape"] == shape]
        written = [n for n, r in names.items() if r["shape"] == shape]
        why = collections.Counter(unsupported_names[n] for n in written if n in unsupported_names)
        out[shape] = {"N": len(mine), "written": len(written),
                      "K": sum(1 for n in written if n in k),
                      "different": sum(1 for n in written for b in bugs if b.startswith(f"{n} ")
                                       and "other than Lean's" in b),
                      "rejected": sum(1 for n in written if n in rejections),
                      "unsupported": sum(why.values()), "reasons": dict(why.most_common())}
    return out


def write_texts(rows, work):
    folder = work / "lf"
    folder.mkdir(parents=True, exist_ok=True)
    names = {}
    for k, row in enumerate(rows):
        if row.get("lf"):
            name = f"si_{k:04d}"
            (folder / f"{name}.lf").write_text(row["lf"].replace("THEOREM", name), encoding="utf-8")
            names[name] = row
    (work / "list.txt").write_text("".join(f"{folder / n}.lf\n" for n in names), encoding="utf-8")
    return names


def phase1(export, data, work):
    """tests/front/simp-init.fs over the list: {name: (code, line, frames, step, simproc,
    unsupported)}, code 0 for ok, step the unifier's lf-defeq-why at the first unsupported
    throw and simproc the simproc tried last then (each empty if none), unsupported whether
    the error's message says not supported yet."""
    words = f's" {export}" s" {data}" s" {work / "list.txt"}" simp-init-run bye'
    done = subprocess.run([GFORTH, *OPTIONS, "tests/front/simp-init.fs", "-e", words], cwd=ROOT,
                          stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=3600)
    (work / "phase1.txt").write_text(done.stdout + done.stderr, encoding="utf-8")
    if done.returncode != 0:
        raise Failure(f"simp-init.fs: exit {done.returncode}\n{done.stderr[-2000:]}")
    out = {}
    for record in re.split(r"\n(?=ok |error |thrown )", "\n" + done.stdout):
        head = record.strip().split(" ", 2)
        if len(head) < 2 or head[0] not in ("ok", "error", "thrown"):
            continue
        name = pathlib.Path(head[1]).stem
        if head[0] == "ok":
            out[name] = (0, 0, [], "", "", False)
        elif head[0] == "thrown":
            out[name] = (-1, 0, [], "", "", False)
        else:
            m = ERROR.search(record)
            frames = [(f.group(1), int(f.group(2)), f.group(3)) for f in map(FRAME.match, record.splitlines()) if f]
            w, p = WHY.search(record), SIMPROC.search(record)
            step, simproc = (w.group(1) if w else ""), (p.group(1) if p else "")
            out[name] = ((int(m.group(1)), int(m.group(2)), frames, step, simproc,
                          UNSUPPORTED in m.group(3)) if m
                         else (-2, 0, frames, step, simproc, False))
    return out


NOT_RUN = (-3, 0, [], "", "", False)   # a text phase 1 gave no answer


def rejected(code, line, by_simp, unsupported):
    """Whether a text's answer is a definite rejection of its proof (review of simp batch 5,
    M1): an error that is not "not supported yet", at the `:= by` line (Lean's unsolved goals
    point at by) or the tactic's (BY_SIMP), or with no line (a throw, no error read, no run);
    an error on an earlier line is the statement's."""
    return code != 0 and not unsupported and (line <= 0 or line >= by_simp - 1)


# The statement's errors that say a step is not ported yet (src/author/errors.fs), never a
# refusal: 99, instance search's 117 (a pi goal) and 121 (a result with holes), elaboration's
# 131 (a coercion), 133 (an implicit lambda) and 139 (another step).
STATEMENT_UNPORTED = (99, 117, 121, 131, 133, 139)


def statement_refused(code, line, by_simp, unsupported):
    """Whether a text's answer is a definite refusal of its statement (re-check R3 of simp batch
    5): an error before the `:= by` line that neither says "not supported yet" nor is a step
    not ported yet (STATEMENT_UNPORTED). simp-init.lean writes a text only when pinned Lean
    reads its twin as the theorem's statement, so such a refusal is LeanForth's bug."""
    return (code > 0 and not unsupported and 0 < line < by_simp - 1
            and code not in STATEMENT_UNPORTED)


ALLOW = ROOT / "tests/front/simp-init-rejected.txt"


def allowed(text):
    """The allow file's text: {Lean theorem name: reason}, a line "NAME REASON" each ('#' starts
    a comment line); a name without a reason fails the run."""
    out = {}
    for line in text.splitlines():
        if line.strip() and not line.startswith("#"):
            name, _, why = line.strip().partition(" ")
            if not why.strip():
                raise Failure(f"{ALLOW}: {name} has no reason")
            out[name] = why.strip()
    return out


def unlisted(found, what, names, allow):
    """The bugs of FOUND ({text: why}, rejections or refused statements) that ALLOW does not list."""
    return [f"{n} {why}: {what} (not in {ALLOW.name})"
            for n, why in found.items() if names[n]["name"] not in allow]


def allow_bugs(rejections, refused, names, allow):
    """The rejections and the refused statements that ALLOW does not list: each fails the run."""
    return (unlisted(rejections, "rejected where Lean closes it", names, allow)
            + unlisted(refused, "statement refused where Lean reads it", names, allow))


def print_listed(found, what, names, allow):
    """FOUND's count, how many ALLOW lists, and each one with its allowed reason."""
    print(f"  {len(found)} {what} ({ALLOW.name} allows "
          f"{sum(1 for n in found if names[n]['name'] in allow)})")
    for n, why in found.items():
        listed = allow.get(names[n]["name"])
        print(f"    {n} {why}" + (f" (allowed: {listed})" if listed else ""))


# Texts a part of ran.lf holds: each part's declarations (its theorems, the helper theorems
# their texts hand to the kernel and the library constants they name) must stay under the
# checker's lf-pres-declaration-capacity (1024, src/present/binder-table.fs:40). One file of
# about 560 texts passed it (simp batch 4: the last texts stopped with error 66); a part of
# 128 holds about a quarter of the capacity.
PART_TEXTS = 128
ENTRIES_FULL = 66   # lfa-e-entries-full (src/author/errors.fs): too many declarations


def parts(names, size=PART_TEXTS):
    """names in consecutive parts of at most size texts, in their order (each text is whole:
    the helper theorems it needs are its own declarations)."""
    return [names[i:i + size] for i in range(0, len(names), size)]


def phase2(names, ran, snapshot, data, work):
    """bin/leanforth's check of the texts that ran, in parts (WORK/ran-K.lf, parts), a text that
    stops taken out of its part: {name: (verdict, type, value, helpers)} and {name: (code, line,
    unsupported)} for the ones taken out. A part that reaches the declaration capacity fails the run."""
    checked, stopped, logs = {}, {}, []
    for k, part in enumerate(parts(list(ran))):
        out = check_part(part, work / f"ran-{k}.lf", snapshot, data, work, stopped)
        logs.append(out)
        checked.update(dumped_entries(out, part))
    (work / "phase2.txt").write_text("".join(logs), encoding="utf-8")
    return checked, stopped


def unanswered(code, out, left, path):
    """A run that failed (nonzero exit) without a verdict for some text in LEFT, and no
    "not checked:" line: a throw or crash outside the check, a harness bug, never a count
    of "not accepted" (review simp-b4 L3)."""
    if code == 0:
        return
    seen = {v.group(1) for v in map(VERDICT.match, out.splitlines()) if v}
    missing = [n for n in left if n not in seen]
    if missing:
        raise Failure(f"{path}: exit {code} with no verdict for {len(missing)} of "
                      f"{len(left)} texts (first {missing[0]}); output ends: {out[-300:]!r}")


def check_part(left, path, snapshot, data, work, stopped, messages=None, extra=()):
    """One part's check until no text stops: LEFT loses each text that stops (into STOPPED, and
    its error's message, the line's rest, into MESSAGES when given); the last run's output.
    EXTRA: more options of check (tests/convert's --simp-hide FILE)."""
    fast = os.environ.get("GFORTH_FAST") or pathlib.Path(GFORTH).parent / "gforth-fast"
    engine = str(fast) if pathlib.Path(fast).exists() else GFORTH
    out = ""
    while left:
        path.write_text("".join((work / "lf" / f"{n}.lf").read_text(encoding="utf-8") for n in left),
                        encoding="utf-8")
        argv = [engine, *OPTIONS, "src/main.fs", "tests/front/elab-dump.fs", "-e", "cli-dump-kinds (bye)",
                "check",
                "--snapshot", str(snapshot), "--elab-data", str(data), *extra, str(path)]
        done = subprocess.run(argv, cwd=ROOT, stdin=subprocess.DEVNULL, capture_output=True,
                              text=True, timeout=3600)
        out = done.stdout + done.stderr
        stale = next((s for s in STALE if s in out), None)
        if stale:
            raise Failure(f"{snapshot} is not this build's snapshot ({stale}); make parallel-init")
        m = re.search(r"not checked: error (\d+) at line:col (\d+):(.*)", out)
        if not m:
            unanswered(done.returncode, out, left, path)
            break
        if int(m.group(1)) == ENTRIES_FULL:
            raise Failure(f"{path}: error {ENTRIES_FULL}, the declaration capacity; lower PART_TEXTS")
        bad, line = theorem_at(left, work, int(m.group(2)))
        stopped[bad] = (int(m.group(1)), line, UNSUPPORTED in m.group(3))
        if messages is not None:
            messages[bad] = m.group(3).strip()
        left.remove(bad)
    return out


def dumped_entries(out, left):
    """A part's check output read: {name: (verdict, type, value, helpers)} for its texts left."""
    verdicts, dumped = {}, collections.defaultdict(dict)
    helpers = collections.defaultdict(lambda: collections.defaultdict(dict))
    for line in out.splitlines():
        v = VERDICT.match(line)
        if v:
            verdicts[v.group(1)] = v.group(2)
        d = re.match(r"^" + NAME + r" (type|value) (.*)$", line)
        if d:
            dumped[d.group(1)][d.group(2)] = d.group(3)
        h = re.match(r"^" + NAME + r"\.(" + HELPER + r"\S+) (type|value) (.*)$", line)
        if h:
            helpers[h.group(1)][h.group(2)][h.group(3)] = h.group(4)
    return {n: (verdicts.get(n), dumped[n].get("type"), dumped[n].get("value"), helpers[n])
            for n in left}


def theorem_at(left, work, line):
    """The theorem of a part of ran.lf whose text holds line, and the line in that text."""
    at = 0
    for n in left:
        size = len((work / "lf" / f"{n}.lf").read_text(encoding="utf-8").splitlines())
        if line <= at + size:
            return n, line - at
        at += size
    raise Failure(f"ran.lf: no theorem holds line {line}")


def judged(row, entry):
    """Phase 2's (verdict, type, value, helpers) of a theorem against its Lean row: "not
    accepted", "unclosed" (accepted where Lean's re-run fails), "other statement" (the type,
    binder kinds included, differs), "other term", "other helper" (the helper theorems the
    text handed to the kernel differ from those of Lean's re-run, by name, universe parameters,
    type or value: review B3, second half), or "k"."""
    verdict, typ, value, helpers = entry
    if verdict != "accepted":
        return "not accepted"
    if not row.get("closed"):
        return "unclosed"
    if typ != row.get("type"):
        return "other statement"
    if value != row.get("term"):
        return "other term"
    return "other helper" if helpers != lean_helpers(row) else "k"


def lean_helpers(row):
    """simp-init.lean's helper_decls of a row: {THEOREM._simp_1_k: {type, value}}."""
    return {h["name"]: {"type": h["type"], "value": h["value"]} for h in row.get("helper_decls", [])}


def helpers_named(n, entry):
    """Phase 2's entry with the text's helper theorems (simp family slice 1: n._simp_1_k, n the
    text's theorem name) named as Lean's re-run names them, THEOREM._simp_1_k (simp-init.lean's
    runCore: the theorem THEOREM's name generator): the same helper, another theorem name; the
    helpers' own declarations too, {THEOREM._simp_1_k: {type, value}}."""
    verdict, typ, value, helpers = entry
    def named(text):
        return helper_names(n, text)
    return verdict, typ, named(value), {f"THEOREM.{h}": {k: named(t) for k, t in d.items()}
                                        for h, d in helpers.items()}


SELF_TEST_LF ="theorem st_kinds  Nat implicit: n  n n =  := rfl  end st_kinds\n"
# simp-init.lean's spellings of `*` and `-x` (simp batch 7, task C) as the front end reads them,
# on the simp slice: pinned Lean closes `simp only [*]` with h : a = 0 and, h erased,
# `simp only [*, -h]` makes no progress (500).
SELF_TEST_ITEMS = ("theorem st_star  Nat explicit: a  a 0 = explicit: h  a 0 =  "
                   ":= by by-simp-only[ '* ]  end st_star\n"
                   "theorem st_erase  Nat explicit: a  a 0 = explicit: h  a 0 =  "
                   ":= by by-simp-only[ '* -' h ]  end st_erase\n")


def self_test(work):
    """A kind-wrong table (statement review B, M2, 2026-12-02): a statement equal to Lean's but
    for one binder's kind is another statement, never K; Lean's row and LeanForth's dump both
    print kinds ((pi K T B), simp-init.lean's sxk and elab-dump.fs's cli-dump-kinds). The dump's
    side too (re-check F-5): cli-dump-kinds on a one-line text with an implicit binder prints
    (pi i, so both printers dropping kinds cannot pass."""
    row = {"closed": True, "type": "(pi i Nat.{} (pi d #0 Sort 0))", "term": "(lam i Nat.{} #0)"}
    same = ("accepted", row["type"], row["term"], {})
    kind_wrong = ("accepted", "(pi d Nat.{} (pi d #0 Sort 0))", row["term"], {})
    if judged(row, same) != "k" or judged(row, kind_wrong) != "other statement":
        raise Failure("harness self-test: a binder kind other than Lean's is not seen")
    # A fixed case's expectation in either run (nightly 2026-12-10): one that needs the
    # equation layer expects 99 without it and its Expect line with it; one that does not, its
    # Expect line in both; no Expect line, 99.
    needs = "\\ Needs: eqns\n\\ Expect: accepted\n"
    if ([expected(t, e) for t in (needs, "\\ Expect: error 89\n", "") for e in (False, True)]
            != [99, "accepted", 89, 89, 99, 99]):
        raise Failure("harness self-test: a fixed case's Expect or Needs line is misread")
    refl = "\\ Needs: refl\n\\ Expect: accepted\n"
    if [expected(refl, True, True, r) for r in (False, True)] != [93, "accepted"]:
        raise Failure("harness self-test: a fixed case's Needs: refl line is misread")
    coe = "\\ Needs: coe\n\\ Expect: error 97\n"
    if [expected(coe, True, True, r) for r in (False, True)] != [131, 97]:
        raise Failure("harness self-test: a fixed case's Needs: coe line is misread")
    unmerged = "\\ Unmerged: error 133\n\\ Expect: accepted\n"
    if ([expected(unmerged, e, m) for e, m in ((False, False), (True, False), (True, True))]
            != [133, 133, "accepted"]):
        raise Failure("harness self-test: a fixed case's Unmerged line is misread")
    # ran.lf's parts (simp batch 4): every text once, in order, none past PART_TEXTS.
    names = [f"si_{i:04d}" for i in range(2 * PART_TEXTS + 3)]
    cut = parts(names)
    if sum(cut, []) != names or max(map(len, cut)) > PART_TEXTS or len(cut) != 3 or parts([]):
        raise Failure("harness self-test: ran.lf's parts lose, repeat or overfill a text")
    # A helper's universe parameters, type or value other than Lean's, or one helper more or
    # less, is another helper, never K (review B3, second half).
    helper = {"type": ".{u} (pi d Sort u Prop)", "value": "(lam d Sort u True.intro)"}
    row = dict(row, helper_decls=[dict(helper, name="THEOREM._simp_1_1")])
    entry = helpers_named("si_0001", ("accepted", row["type"], row["term"], {"_simp_1_1": helper}))
    wrong = [{"_simp_1_1": dict(helper, type=helper["type"].replace(".{u} ", ""))},
             {"_simp_1_1": dict(helper, value="(lam d Sort u trivial)")},
             {}, {"_simp_1_1": helper, "_simp_1_2": helper}]
    if judged(row, entry) != "k" or any(judged(row, helpers_named("si_0001", ("accepted", row["type"],
                                                   row["term"], h))) != "other helper" for h in wrong):
        raise Failure("harness self-test: a helper theorem other than Lean's is not seen")
    rejections_self_test()
    # A fixed case's helper theorems, read from lean-terms.txt (review of simp batch 5, B1).
    case = lean_terms("case_a type T\ncase_a value (app case_a._simp_1_1.{} x)\n"
                      "case_a._simp_1_1 type HT\ncase_a._simp_1_1 value HV\ncase_b value W\n")
    if (lean_helpers(case["case_a"]) != {"THEOREM._simp_1_1": {"type": "HT", "value": "HV"}}
            or case["case_a"]["term"] != "(app THEOREM._simp_1_1.{} x)"
            or lean_helpers(case["case_b"])):
        raise Failure("harness self-test: a fixed case's helper theorems are misread")
    # omega's helper, THEOREM._proof_1_1, read and named as simp's (converter batch 1h).
    case = lean_terms("hand_c1 value (app hand_c1._proof_1_1.{} x)\nhand_c1._proof_1_1 type HT\n"
                      "hand_c1._proof_1_1 value HV\n")
    named = helpers_named("hand_c1", ("accepted", "T", "(app hand_c1._proof_1_1.{} x)",
                                      {"_proof_1_1": {"type": "HT", "value": "HV"}}))
    if (lean_helpers(case["hand_c1"]) != {"THEOREM._proof_1_1": {"type": "HT", "value": "HV"}}
            or named[2] != case["hand_c1"]["term"] or "THEOREM._proof_1_1" not in named[3]):
        raise Failure("harness self-test: omega's helper theorem is misread")
    path = work / "self-test.lf"
    path.write_text(SELF_TEST_LF, encoding="utf-8")
    # (the start, options included, kept whole for the second run: review b9 F2, where a fixed
    # argv[:6] cut the options' two words in and the check command off)
    start = [GFORTH, *OPTIONS, "src/main.fs", "tests/front/elab-dump.fs", "-e",
             "cli-dump-kinds (bye)", "check"]
    argv = start + ["--env", "tests/front/s2-slice.ndjson",
                    "--elab-data", "tests/front/s2-slice.elab.ndjson", str(path)]
    done = subprocess.run(argv, cwd=ROOT, stdin=subprocess.DEVNULL, capture_output=True,
                          text=True, timeout=600)
    if "st_kinds type (pi i " not in done.stdout + done.stderr:
        raise Failure("harness self-test: cli-dump-kinds prints no implicit kind:\n"
                      + done.stdout + done.stderr)
    items = work / "self-test-items.lf"
    items.write_text(SELF_TEST_ITEMS, encoding="utf-8")
    argv = start + ["--env", "tests/front/simp-slice.ndjson",
                    "--elab-data", "tests/front/simp-slice.elab.ndjson", str(items)]
    done = subprocess.run(argv, cwd=ROOT, stdin=subprocess.DEVNULL, capture_output=True,
                          text=True, timeout=600)
    out = done.stdout + done.stderr
    if "st_star value " not in out or "error 500 at line:col 2:" not in out:
        raise Failure("harness self-test: the items '* and -' NAME are not read as Lean's * and "
                      "-x:\n" + out)


def rejections_self_test():
    """A definite rejection of the proof is seen, and nothing else is (review of simp batch 5,
    M1): si_0052's unsolved goals at `by` (line 5 of a by-simp on line 6) and an error at the
    tactic are; a "not supported yet" anywhere, a statement's error, ok, are not; a throw or
    no answer is. The error line's message is read, and the allow file needs its reasons."""
    record = "error x.lf error 89 at line:col 5:4 (token `by`): unsolved goals\nv1 : Int"
    m = ERROR.search(record)
    unsup = ERROR.search("error 99 at line:col 6:3 (token `by-simp`): not supported yet: a case")
    cases = [((89, 5, 6, UNSUPPORTED in m.group(3)), True), ((500, 6, 6, False), True),
             ((99, 6, 6, UNSUPPORTED in unsup.group(3)), False), ((93, 6, 6, True), False),
             ((96, 3, 6, False), False), ((0, 0, 6, False), False), ((-1, 0, 6, False), True),
             (NOT_RUN[:2] + (6, False), True), ((89, 4, 6, False), False)]
    if [rejected(*a) for a, _ in cases] != [want for _, want in cases] or m.group(1, 2) != ("89", "5"):
        raise Failure("harness self-test: a rejection where Lean closes the goal is misread")
    # A statement's definite refusal (re-check R3): an error before `:= by` (line 5 here) that
    # is no step not ported yet; the proof's errors, a throw, no answer and ok are not.
    stated = [((96, 3, 6, False), True), ((89, 4, 6, False), True), ((96, 1, 6, False), True)]
    stated += [((c, 3, 6, False), False) for c in STATEMENT_UNPORTED]
    stated += [((96, 3, 6, True), False), ((89, 5, 6, False), False), ((500, 6, 6, False), False),
               ((-1, 0, 6, False), False), (NOT_RUN[:2] + (6, False), False),
               ((0, 0, 6, False), False)]
    if [statement_refused(*a) for a, _ in stated] != [want for _, want in stated]:
        raise Failure("harness self-test: a statement refused where Lean reads it is misread")
    found = {"si_0001": "List.foo: error 96 at line 3", "si_0002": "List.bar: error 96 at line 3"}
    named = {"si_0001": {"name": "List.foo"}, "si_0002": {"name": "List.bar"}}
    if allow_bugs({}, found, named, {"List.foo": "why"}) != [
            f"si_0002 List.bar: error 96 at line 3: statement refused where Lean reads it "
            f"(not in {ALLOW.name})"]:
        raise Failure("harness self-test: a statement refusal is misread against the allow file")
    if allowed("# a comment\n\nList.foo the reason, kept whole\n") != {"List.foo": "the reason, kept whole"}:
        raise Failure("harness self-test: the allow file is misread")
    try:
        allowed("List.foo\n")
    except Failure:
        return
    raise Failure("harness self-test: an allowed rejection without a reason passes")


def main(argv):
    lean, export, data, snapshot, work = (pathlib.Path(a).resolve() for a in argv[1:6])
    work.mkdir(parents=True, exist_ok=True)
    self_test(work)
    rows = lean_rows(lean)
    names = write_texts(rows, work)
    if "--only" in argv:
        keep = set(argv[argv.index("--only") + 1].split(","))
        names = {n: r for n, r in names.items() if n in keep}
        (work / "list.txt").write_text("".join(f"{work / 'lf' / n}.lf\n" for n in names))
    # The merged-binder list is in force on Init with format-4.3 data, from the export and from
    # its snapshot (batch 10, item 1: the count and digest prove that the tier's records are the
    # export's nodes), so lam_foldl and lam_head are accepted and w_lam_foldl and w_lam_head
    # stop at their Expect lines (500, 97), not at their Unmerged ones (133); with older data
    # the Unmerged stop is still the expected one.
    # The small fixtures of tests/front/merged-binders/ test the list itself.
    cases = add_cases(work, eqns_data(data), data_version(data) in ("4.3", "4.4"),
                      data_version(data) == "4.4")
    ran1 = phase1(export, data, work)
    ran = [n for n in names if ran1.get(n, (-3,))[0] == 0]
    # Every fixed case that ran goes on to the check, also one expected to stop: a run on the
    # export may read what the check from the snapshot cannot, and the check's stop is then
    # the one its Expect line names.
    ran += [n for n in cases if ran1.get(n, (-3,))[0] == 0]
    checked, stopped = phase2(names, ran, snapshot, data, work)
    report = collections.OrderedDict()
    k, bugs, other_statement, unwritten = [], [], [], collections.Counter()
    helpers_equal = 0
    unsupported, errors, not_accepted = collections.Counter(), collections.Counter(), []
    unsupported_names, rejections, refused = {}, {}, {}
    detail = {}
    for row in rows:
        if not row.get("lf"):
            unwritten[row.get("lf_why", "a harness error of the Lean run")] += 1
    for n, row in names.items():
        code, line, frames, step, simproc, unsup = ran1.get(n, NOT_RUN)
        by_simp = row["lf"].count("\n") - 1
        if n in checked:
            verdict = judged(row, helpers_named(n, checked[n]))
            if verdict == "not accepted":
                not_accepted.append(n)
                detail[n] = f"phase 2 verdict {checked[n][0]}"
            elif verdict == "unclosed":
                bugs.append(f"{n} {row['name']}: accepted where Lean's re-run fails ({row.get('why')})")
            elif verdict == "other statement":
                other_statement.append(n)
                detail[n] = "statement elaborated differently"
                bugs.append(f"{n} {row['name']}: accepted with a statement other than Lean's")
            elif verdict == "other term":
                bugs.append(f"{n} {row['name']}: accepted with a term other than Lean's")
            elif verdict == "other helper":
                bugs.append(f"{n} {row['name']}: accepted with a helper theorem other than Lean's")
            else:
                k.append(n)
                helpers_equal += len(lean_helpers(row))
            continue
        if n in stopped:
            code, line, unsup = stopped[n]
            frames = []
            detail[n] = f"phase 2 error {code}"
        if row.get("closed") and rejected(code, line, by_simp, unsup):
            rejections[n] = f"{row['name']}: error {code} at line {line}"
        if row.get("closed") and statement_refused(code, line, by_simp, unsup):
            refused[n] = f"{row['name']}: error {code} at line {line}"
        if code == 99 and line == by_simp:
            why = reason(frames, step, simproc)
            unsupported[why] += 1
            unsupported_names[n] = why
            detail[n] = why
        else:
            word = WORD.get(row["shape"], "by-simp")
            where = word if line == by_simp else "statement"
            errors[f"error {code} at the {where}"] += 1
            detail.setdefault(n, f"error {code} at the {where}")
    bugs += case_bugs(cases, ran1, checked, stopped)
    bugs += [f"simproc record {d}" for d in simprocs_listed(data)]
    allow = allowed(ALLOW.read_text(encoding="utf-8"))
    bugs += allow_bugs(rejections, refused, names, allow)
    lean_closed = sum(1 for r in rows if r.get("closed"))
    groups = collections.Counter()
    for why, count in unsupported.items():
        groups[group(why)] += count
    shapes = by_shape(rows, names, set(k), bugs, unsupported_names, rejections)
    report.update(N=len(rows), L=lean_closed, written=len(names), K=len(k), bugs=bugs,
                  rejected=rejections, statement_refused=refused,
                  shapes=shapes, unsupported=sum(unsupported.values()), unsupported_by_reason=dict(unsupported.most_common()),
                  unsupported_groups=dict(groups.most_common()), errors=dict(errors.most_common()),
                  statement_differs=len(other_statement), not_accepted=not_accepted,
                  helpers_equal=helpers_equal,
                  cases={n: ("accepted" if n in checked else ran1.get(n, (-3,))[0])
                         for n in cases},
                  unwritten=dict(unwritten.most_common()), accepted=k, detail=detail)
    (work / "report.json").write_text(json.dumps(report, indent=1, ensure_ascii=False) + "\n",
                                      encoding="utf-8")
    print(f"reference-simp-init: {len(k)} of {len(rows)} accepted with terms equal to pinned Lean's "
          f"re-run node for node (L = {lean_closed} closed by Lean's re-run); {len(names)} written, "
          f"{len(rows) - len(names)} cannot be written")
    for shape, c in shapes.items():
        print(f"  shape {shape}: N {c['N']}, written {c['written']}, equal {c['K']}, different "
              f"{c['different']}, rejected where Lean closes it {c['rejected']}, not supported "
              f"yet {c['unsupported']}")
        if shape in WORD:   # the few of the newer shapes by reason (all shapes' in report.json)
            for why, count in c["reasons"].items():
                print(f"    {count:4d}  {why}")
    print(f"  U = {sum(unsupported.values())} not supported yet (99) by reason group: "
          + ", ".join(f"{g} {c}" for g, c in groups.most_common()))
    for why, count in unsupported.most_common():
        print(f"    {count:4d}  {why}")
    for what, count in errors.most_common():
        print(f"  {count:4d}  {what}")
    print(f"  {len(other_statement)} accepted with a statement LeanForth elaborates differently "
          f"(a BUG); {len(not_accepted)} not accepted by the kernel")
    for why, count in unwritten.most_common():
        print(f"  {count:4d}  cannot be written: {why}")
    print(f"  {sum(1 for b in bugs if 'term other than' in b)} accepted with a different term; "
          f"{sum(1 for b in bugs if 'helper theorem other than' in b)} with a different helper "
          f"theorem ({helpers_equal} helpers equal to Lean's: universe parameters, type, value); "
          f"{sum(1 for b in bugs if 'fails' in b)} accepted where Lean's re-run fails")
    print_listed(rejections, "rejected where Lean closes it", names, allow)
    print_listed(refused, "statements refused where Lean reads them", names, allow)
    if bugs or not_accepted:
        for b in bugs + [f"{n}: not accepted by the kernel" for n in not_accepted]:
            print(f"BUG: {b}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main(sys.argv))
    except (Failure, subprocess.TimeoutExpired) as exc:
        print(f"reference-simp-init: {exc}", file=sys.stderr)
        sys.exit(1)
