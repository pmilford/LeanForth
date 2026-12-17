#!/usr/bin/env python3
"""The converter on the hand twins (converter slice 1b; make reference-convert-hand).

    python3 tests/convert/check_convert_hand.py SNAPSHOT DATA WORK [--syntax DATA]

Each tests/front/hand/NAME.lean and its wrong twin is converted by `bin/leanforth convert`
(the syntax data DATA, else made by scripts/export-syntax.sh, as tests/syntax/check_parse.py
does; SNAPSHOT and DATA, Init with its equation layer, as for make reference-hand-init). Then
tests/front/check_hand_init.py's compare runs on the converted texts in place of the hand
ones: each proof accepted by `bin/leanforth check` with pinned Lean's statement and term node
for node (K), each wrong twin refused by Lean and stopped by LeanForth with the error the hand
twin gives. A file in NOT_YET must not convert, for the reason given (a form or a fact the
data lacks; tests/convert/README.md); every other file must convert. Without SNAPSHOT or DATA
the run says SKIPPED, NOT RUN, as check_hand_init.py's.
"""
import json
import os
import pathlib
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor

ROOT = pathlib.Path(__file__).resolve().parent.parent.parent
sys.path.insert(0, str(ROOT / "tests/front"))
sys.path.insert(0, str(ROOT / "tests/syntax"))
import check_hand_init as hi  # noqa: E402  (pairs, compare, self_test)
import check_simp_init as si  # noqa: E402
import check_parse as cp  # noqa: E402  (syntax_data)

GFORTH = os.environ.get("GFORTH", "gforth")
JOBS = int(os.environ.get("CONVERT_JOBS", "4"))
# Not converted yet, and why, with elaboration data older than format 4.5: `max` is Lean's
# alias of Max.max (export Max (max)), which such data does not hold. findIdx_le_length and
# zipIdx are found by their short names inside namespace List, which Lean allows only for a
# constant that is not protected, a mark such data does not hold (Lean's ResolveName.lean
# resolveQualifiedName; docs/user/CONVERT.md). With format 4.5 (both held, converter batch 1e)
# only zipIdx_eq_append_iff stops: at dot notation on l₁', bound by ∃ with no type written.
# The hand proofs of prover batch A (main, 2026-12-17) use forms the table has no row for yet
# (cases, generalize .. at *, induction .. generalizing) or dot notation on (a :: as), whose
# type the text does not show; USize's parents come only with format 4.5's subobject tags.
# The hand proofs of batch O1 (by-omega) close by omega, which the table has no row for yet.
NOT_YET_ROWS = {"length_cons": "dot notation on a term whose type the text does not show "
                               "(Lean.Parser.Term.proj)",
                "length_set": "an option (token generalizing)",
                "pred_mul": "a form with no row (Lean.Parser.Tactic.cases)",
                "sub_le_succ_sub": "a form with no row (Lean.Parser.Tactic.cases)",
                "sub_one_mul": "a form with no row (Lean.Parser.Tactic.cases)",
                "zero_pow_of_pos": "a form with no row (Lean.Parser.Tactic.cases)",
                **{stem: "a form with no row (Lean.Parser.Tactic.omega)"
                   for stem in ("eq_of_le_of_le", "le_of_eq_1", "le_offset", "sub_sub_right")}}
# The hand proofs of prover batch C (split): the table has no row for split yet, nor for an
# `open .. in` before a command (mul_nonneg); with data older than format 4.5 the names none,
# some and true (Lean's export aliases) stop them first.
SPLIT_ROW = "a form with no row (Lean.Parser.Tactic.split)"
NOT_YET_SPLIT = {"mul_nonneg": "a command before in (Lean.Parser.Command.open)",
                 "insert_succ": SPLIT_ROW}
NOT_YET_SPLIT_OLD = {"getelem_take": "a name that is no local and no constant (identifier none)",
                     "filter_cons": "a name that is no local and no constant (identifier true)",
                     "countp_replicate": "a name that is no local and no constant "
                                         "(identifier true)",
                     "insert_zero": "a name that is no local and no constant (identifier some)"}
NOT_YET_SPLIT_45 = {stem: SPLIT_ROW for stem in NOT_YET_SPLIT_OLD}
# The hand proofs of prover batch B (ext, cases on an Iff, a chain of dot fields): no row for
# ext or cases yet; x.setWidth' stops at the structure's parents with data older than format
# 4.5, and with 4.5 at the binder of x, whose type may unfold to the head.
EXT_ROW = "a form with no row (Lean.Elab.Tactic.Ext.ext)"
NOT_YET_EXT = {"addnat_zero": EXT_ROW, "pow_zero_fin": EXT_ROW, "subnat_zero": EXT_ROW,
               "iff_symm_cases": "a form with no row (Lean.Parser.Tactic.cases)",
               "reverse_reverse_eq": "dot notation with several fields "
                                     "(identifier x.reverse.reverse)"}
NOT_YET_EXT_OLD = {"setwidth_prime_eq": "dot notation on a structure whose parents the data "
                                        "does not give (identifier x.setWidth')"}
NOT_YET_EXT_45 = {"setwidth_prime_eq": "dot notation past a binder whose type may unfold to "
                                       "the type's head (identifier x.setWidth')"}
NOT_YET_OLD = {"le_iff_toBitVec32_le": "dot notation on a structure whose parents the data does "
                                       "not give (identifier a.toBitVec32)",
               **NOT_YET_ROWS, **NOT_YET_SPLIT, **NOT_YET_SPLIT_OLD,
               **NOT_YET_EXT, **NOT_YET_EXT_OLD,
               "ofNat_max_zero": "a name that is no local and no constant (identifier max)",
               "zipidx_eq_append_iff": "a short name found through a namespace (protection unknown)",
               "findidx_lt_length": "a short name found through a namespace (protection unknown)"}
NOT_YET_45 = {"zipidx_eq_append_iff": "dot notation on a local whose type the text does not show "
                                      "(identifier l₁'.length)",
              "le_iff_toBitVec32_le": "a form with no row (Lean.Parser.Tactic.generalize)",
              **NOT_YET_ROWS, **NOT_YET_SPLIT, **NOT_YET_SPLIT_45,
              **NOT_YET_EXT, **NOT_YET_EXT_45}
NOT_YET = NOT_YET_OLD


def not_yet(data):
    """The files that stop with the elaboration data DATA, by its format version."""
    with open(data, encoding="utf-8") as lines:
        version = str(json.loads(lines.readline())["elab_data"]["format_version"])
    newer = version.startswith("4.") and int(version[2:]) >= 5
    return NOT_YET_45 if newer else NOT_YET_OLD


def convert(syntax, snapshot, data, lean, out):
    """bin/leanforth convert of one file: its exit status and stderr."""
    argv = ["bin/leanforth", "convert", "--syntax", str(syntax), "--snapshot", str(snapshot),
            "--elab-data", str(data), "-o", str(out), str(lean)]
    done = subprocess.run(argv, cwd=ROOT, capture_output=True, text=True, timeout=1800,
                          env=dict(os.environ, GFORTH=GFORTH))
    return done.returncode, done.stderr


def converted(syntax, snapshot, data, conv):
    """Every hand file converted into CONV: the report's lines and the failures."""
    lines, bugs = [], []
    stems = sorted(list(hi.pairs(False)) + list(hi.pairs(True)))
    with ThreadPoolExecutor(max_workers=JOBS) as pool:   # each run reads the snapshot, ~20 s
        runs = list(pool.map(lambda s: convert(syntax, snapshot, data, hi.HAND / f"{s}.lean",
                                               conv / f"{s}.lf"), stems))
    for stem, (code, err) in zip(stems, runs):
        base = stem[:-len("-wrong")] if stem.endswith("-wrong") else stem
        if base in NOT_YET:
            ok = code == 2 and NOT_YET[base] in err
            lines.append(f"{stem}: not converted ({NOT_YET[base]}), as expected" if ok else
                         f"{stem}: exit {code}, expected not converted: {err.strip()}")
        else:
            ok = code == 0
            lines.append(f"{stem}: converted" if ok else f"{stem}: exit {code}: {err.strip()}")
        if not ok:
            bugs.append(lines[-1])
    return lines, bugs


def main(argv):
    args = argv[1:]
    given = None
    if "--syntax" in args:
        i = args.index("--syntax")
        given = pathlib.Path(args[i + 1]).resolve()
        del args[i:i + 2]
    snapshot, data, work = (pathlib.Path(a).resolve() for a in args[:3])
    missing = [str(p) for p in (snapshot, data) if not p.exists()]
    if missing:
        print(f"check_convert_hand: SKIPPED, NOT RUN: no {', '.join(missing)}.")
        return 1 if os.environ.get("REQUIRE_INIT_SNAPSHOT") == "1" else 0
    conv = work / "conv"
    conv.mkdir(parents=True, exist_ok=True)
    global NOT_YET
    NOT_YET = not_yet(data)
    syntax = cp.syntax_data(work, given)
    hi.self_test(work)
    lines, bugs = converted(syntax, snapshot, data, conv)
    more, wrong = hi.compare(snapshot, data, work, source=conv, skip=set(NOT_YET))
    print("\n".join(lines + more))
    if bugs or wrong:
        print("check_convert_hand: FAILED: " + "; ".join(bugs + wrong), file=sys.stderr)
        return 1
    print(f"check_convert_hand: {len(more) // 2} of {len(hi.pairs(False))} hand proofs converted, "
          f"each K (pinned Lean's terms node for node), their wrong twins refused by both; "
          f"{len(NOT_YET)} not converted yet, for the reasons given")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main(sys.argv))
    except (hi.Failure, si.Failure) as e:
        print(f"check_convert_hand: FAILED: {e}", file=sys.stderr)
        sys.exit(1)
