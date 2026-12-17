#!/usr/bin/env python3
"""The hand-translated proofs' terms against pinned Lean's on Init (tests/front/hand/, gap 9 of its
README; batch 10, item 5; make reference-hand-init, which make daily runs).

    python3 tests/front/check_hand_init.py SNAPSHOT DATA WORK
    python3 tests/front/check_hand_init.py --self-test WORK

SNAPSHOT is the snapshot of Init with its equation layer and DATA its elaboration data, both
machine-local (tests/front/hand/README.md, "How to run"); without them a user's run says
SKIPPED, NOT RUN and exits 0, and a recorded run (REQUIRE_INIT_SNAPSHOT=1: make daily) fails.
Each proof is tests/front/hand/NAME.lf, its Lean text NAME.lean and its theorem hand_...:
1. pinned Lean ($LEAN) elaborates NAME.lean on Init alone (tests/front/hand-terms.lean after the
   shared printer tests/front/sx-print.lean, one run a file): the type with binder kinds, the
   value and the helper theorems, or "refused";
2. bin/leanforth's check of all the texts against SNAPSHOT and DATA, each declaration dumped
   as the kernel gets it (check_simp_init.py's check_part and dumped_entries);
3. each proof must be judged K by check_simp_init.py's judged: accepted, with Lean's statement,
   term and helper theorems node for node. Each wrong twin (NAME-wrong.lf, NAME-wrong.lean) must
   be refused by Lean and stopped by LeanForth with the definite error WRONG names (never "not
   supported yet").
A run starts with its self-test (also alone, --self-test): every .lf has its .lean with the same
theorem, and a one-line text through the Lean side prints the line the dump prints.
"""
import os
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent.parent
sys.path.insert(0, str(ROOT / "tests/front"))
import check_s2 as s2  # noqa: E402  (lean_binary, run_many, outcome)
import check_simp_init as si  # noqa: E402  (check_part, dumped_entries, lean_terms, judged)

HAND = ROOT / "tests/front/hand"
PRINTER = [ROOT / "tests/front/sx-print.lean", ROOT / "tests/front/hand-terms.lean"]
THEOREM = re.compile(r"^theorem (hand_\w+)", re.M)
# Each wrong twin's LeanForth error, as tests/front/hand/README.md gives it with Lean's message:
# 94 no binder to introduce, 222 "Application type mismatch", 500 "`simp` made no progress",
# 89 "unsolved goals", 215 "Tactic `rewrite` failed: Did not find an occurrence of the pattern",
# 660 "omega could not prove the goal" (batch O1's four, by-exfalso before by-omega).
# 90 "No goals to be solved", 96 exact's "Type mismatch", 206 "Invalid alternative name",
# 672 split's "Could not split an `if` or `match` expression in the goal".
WRONG = {"add_lt_of_lt_sub": 94, "add_sub_of_le": 222, "findidx_lt_length": 500,
         "le_sub_of_add_le": 89, "ofNat_max_zero": 215, "zipidx_eq_append_iff": 89,
         "zero_pow_of_pos": 207,
         "sub_le_succ_sub": 208,
         "pred_mul": 89,
         "sub_one_mul": 89,
         "length_set": 89,
         "length_cons": 647,
         "le_iff_toBitVec32_le": 500,
         "le_of_eq_1": 660, "eq_of_le_of_le": 660, "le_offset": 660, "sub_sub_right": 660,
         "setwidth_prime_eq": 89,
         "addnat_zero": 89,
         "pow_zero_fin": 96,
         "subnat_zero": 90,
         "iff_symm_cases": 206,
         "reverse_reverse_eq": 89,
         "getelem_take": 222,
         "mul_nonneg": 672,
         "filter_cons": 500,
         "countp_replicate": 89,
         "insert_zero": 500,
         "insert_succ": 500}


class Failure(Exception):
    pass


def theorem(path):
    """The one theorem a hand text states."""
    found = THEOREM.findall(path.read_text(encoding="utf-8"))
    if len(found) != 1:
        raise Failure(f"{path}: {len(found)} hand_ theorems, expected 1")
    return found[0]


def pairs(wrong):
    """{stem: theorem} of the proofs (wrong false) or of their wrong twins, each .lf beside its
    .lean, the two naming the same theorem."""
    found = {}
    for lf in sorted(HAND.glob("*.lf")):
        if lf.stem.endswith("-wrong") != wrong:
            continue
        lean = lf.with_suffix(".lean")
        if not lean.exists() or theorem(lean) != theorem(lf):
            raise Failure(f"{lf}: no {lean.name} stating {theorem(lf)}")
        found[lf.stem] = theorem(lf)
    return found


def lean_side(work, files):
    """Pinned Lean's lines of each (path, theorem): {theorem: row} as check_simp_init's lean_terms
    reads them, and the theorems Lean refused."""
    program = work / "hand-terms.lean"
    program.write_text("".join(p.read_text(encoding="utf-8") for p in PRINTER), encoding="utf-8")
    runs = s2.run_many([[s2.lean_binary(), "--run", str(program), str(p), n] for p, n in files])
    out = "".join(s2.outcome(next(runs))[1] for _ in files)
    refused = set(re.findall(r"^(hand_\w+) refused$", out, re.M))
    return si.lean_terms(out), refused


def leanforth_side(work, stems, snapshot, data, source=HAND):
    """LeanForth's check of the texts (SOURCE/STEM.lf: the hand texts, or the converter's,
    tests/convert/check_convert_hand.py) in one file: {theorem: entry} and {theorem: (code, line,
    unsupported)} for the ones that stopped."""
    (work / "lf").mkdir(parents=True, exist_ok=True)
    names = []
    for stem in stems:
        lf = source / f"{stem}.lf"
        names.append(theorem(lf))
        (work / "lf" / f"{names[-1]}.lf").write_text(lf.read_text(encoding="utf-8"), encoding="utf-8")
    stopped, left = {}, list(names)
    out = si.check_part(left, work / f"hand-{len(stems)}.lf", snapshot, data, work, stopped)
    return si.dumped_entries(out, left), stopped


def compare(snapshot, data, work, source=HAND, skip=()):
    """The lines of the report and the failures, for the texts in SOURCE but the stems SKIP."""
    proofs = {s: n for s, n in pairs(False).items() if s not in skip}
    twins = {s: n for s, n in pairs(True).items() if s[:-len("-wrong")] not in skip}
    files = [(HAND / f"{s}.lean", n) for s, n in list(proofs.items()) + list(twins.items())]
    rows, refused = lean_side(work, files)
    lines, bugs = [], []
    checked, stopped = leanforth_side(work, proofs, snapshot, data, source)
    for stem, n in proofs.items():
        if n in refused:
            verdict = "refused by Lean"
        elif n in stopped:
            verdict = f"stopped by LeanForth: error {stopped[n][0]} at line {stopped[n][1]}"
        else:
            verdict = si.judged(rows[n], si.helpers_named(n, checked[n]))
        lines.append(f"{stem}: {'K, terms node for node pinned Lean' if verdict == 'k' else verdict}")
        if verdict != "k":
            bugs.append(f"{stem}: {verdict}")
    _, stopped = leanforth_side(work / "wrong", twins, snapshot, data, source)
    for stem, n in twins.items():
        code, _, unsupported = stopped.get(n, ("not stopped", 0, False))
        lines.append(f"{stem}: LeanForth error {code}, Lean {'refuses' if n in refused else 'ACCEPTS'}")
        if n not in refused or unsupported or code != WRONG.get(stem[:-len("-wrong")]):
            bugs.append(f"{stem}: error {code}{' (not supported yet)' if unsupported else ''}, "
                        f"expected {WRONG.get(stem[:-len('-wrong')])}; Lean refused: {n in refused}")
    return lines, bugs


def self_test(work):
    """The texts paired, and pinned Lean's side on a one-line text of Init."""
    if sorted(pairs(True)) != sorted(f"{s}-wrong" for s in pairs(False)) or \
            sorted(WRONG) != sorted(pairs(False)):
        raise Failure("tests/front/hand: every proof needs its wrong twin and a WRONG entry")
    text = work / "hand_st.lean"
    text.write_text("theorem hand_st {a : Nat} (h : a = a) : a = a := by\n  have k := h\n  exact k\n",
                    encoding="utf-8")
    rows, refused = lean_side(work, [(text, "hand_st")])
    eq = "(app (app (app Eq.{1} Nat.{}) #%d) #%d)"
    want = {"closed": True, "type": f"(pi i Nat.{{}} (pi d {eq % (0, 0)} {eq % (1, 1)}))",
            "term": f"(lam Nat.{{}} (lam {eq % (0, 0)} (let-nd {eq % (1, 1)} #0 #0)))"}
    if refused or rows.get("hand_st") != want:
        raise Failure(f"self-test: pinned Lean's side printed {dict(rows)}, refused {refused}")


def main(argv):
    if argv[1:2] == ["--self-test"]:
        work = pathlib.Path(argv[2]).resolve()
        work.mkdir(parents=True, exist_ok=True)
        self_test(work)
        print("check_hand_init self-test: passed")
        return 0
    snapshot, data, work = (pathlib.Path(a).resolve() for a in argv[1:4])
    missing = [str(p) for p in (snapshot, data) if not p.exists()]
    if missing:
        if os.environ.get("REQUIRE_INIT_SNAPSHOT") == "1":
            print(f"check_hand_init: FAILED, NOT RUN: no {', '.join(missing)} (REQUIRE_INIT_SNAPSHOT=1)",
                  file=sys.stderr)
            return 1
        print(f"check_hand_init: SKIPPED, NOT RUN: no {', '.join(missing)}. Nothing was compared "
              f"against Init; make daily requires it (REQUIRE_INIT_SNAPSHOT=1).")
        return 0
    work.mkdir(parents=True, exist_ok=True)
    self_test(work)
    lines, bugs = compare(snapshot, data, work)
    print("\n".join(lines))
    if bugs:
        print("check_hand_init: FAILED: " + "; ".join(bugs), file=sys.stderr)
        return 1
    print(f"check_hand_init: {len(lines) // 2} proofs equal to pinned Lean's node for node, "
          f"their wrong twins refused by both")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main(sys.argv))
    except (Failure, si.Failure) as e:
        print(f"check_hand_init: FAILED: {e}", file=sys.stderr)
        sys.exit(1)
