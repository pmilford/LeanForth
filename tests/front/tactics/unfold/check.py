#!/usr/bin/env python3
"""by-unfold and by-unfold[ ] end to end against pinned Lean (simp family slice 2, plan row
9.4.8z19: src/front/tactics/unfold.fs over src/front/meta-tactic/unfold.fs, delta.fs and
src/front/transform.fs). The harness and its usage are tests/front/tactics/tactic_check.py's,
against the equation slice (tests/front/eqns-slice.ndjson and its format-4.2 data), with this
directory's own Lean twins (unfold.lean, unfold-wrong.lean) and golden (unfold.golden).
UNSUPPORTED are the texts LeanForth answers 99 (not supported yet) for, which Lean accepts."""
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT / "tests/front/tactics"))
import tactic_check  # noqa: E402

D = "tests/front/tactics/unfold/"
ENV = tactic_check.Env("tests/front/eqns-slice.ndjson", "tests/front/eqns-slice.elab.ndjson",
                       "eqns-dump")
FILES = [(D + "unfold.lf", ["dbl", "tpl", "uf_target", "uf_at", "uf_two", "uf_lib", "uf_intro", "uf_rec",
                            "uf_rec_at", "uf_let", "uf_let_at", "uf_eq_def", "uf_dsimp"]),
         # The helper counter after realizations (review simp-family-2 B4): each helper is
         # checked and dumped like a theorem, its name equal to Lean's.
         (D + "counter.lf", ["uf2h", "cnt2h._simp_1_2=propext", "cnt2h=propext",
                             "cnt1._simp_1_2=propext", "cnt1=propext",
                             "cnt1_again._simp_1_2=propext", "cnt1_again=propext",
                             "cnt3._simp_1_4=propext", "cnt3=propext",
                             "cnt6._simp_1_2=propext", "cnt6=propext",
                             "cnt6_again._simp_1_3=propext", "cnt6_again=propext",
                             "cnt8._simp_1_4=propext", "cnt8=propext",
                             "cnt9._simp_1_2=propext", "cnt9=propext",
                             # The moves the data names (re-check R1, 2026-12-04).
                             "cnt4._simp_1_4=propext", "cnt4=propext",
                             "brought._simp_1_4=propext", "brought=propext",
                             "pred2._simp_1_4=propext", "pred2=propext",
                             "pred_first._simp_1_7=propext", "pred_first=propext",
                             # Two definitions, both orders (second re-check, 2026-12-04).
                             "pow_pred._simp_1_6=propext", "pow_pred=propext",
                             "pred_pow._simp_1_7=propext", "pred_pow=propext"])]
FAILED = "Tactic `unfold` failed to unfold"
WRONG = [(D + "w-same.lf", 507, FAILED + " `dbl` in", "  n + n = n + n"),
         (D + "w-two.lf", 507, FAILED + " `dbl` in", "  n + n = n + n + n"),
         (D + "w-not-let.lf", 508, "Tactic `unfold` failed: Local variable `n` has no definition",
          ""),
         (D + "w-let-same.lf", 507, FAILED + " `k` in", "  n = m"),
         (D + "w-ctor.lf", 507, FAILED + " `Nat.zero` in", "  Nat.zero = Nat.zero"),
         (D + "w-rec-same.lf", 507, FAILED + " `Nat.add` in", "  n = n"),
         (D + "w-intro.lf", 507, FAILED + " `dbl` in", "  m = n"),
         (D + "w-have.lf", 508, "Tactic `unfold` failed: Local variable `k` has no definition",
          "")]
NOT_YET = "not supported yet: this case of the tactic"
NOT_KNOWN = "not supported yet: a type inference, reduction"
UNSUPPORTED = [(D + "x-left.lf", 93, NOT_KNOWN),
               (D + "x-not-const.lf", 99, NOT_YET), (D + "x-symm.lf", 99, NOT_YET)]

if __name__ == "__main__":
    tactic_check.main("unfold", FILES, WRONG, UNSUPPORTED, env=ENV, lean=D + "unfold.lean",
                      lean_wrong=D + "unfold-wrong.lean", golden=ROOT / D / "unfold.golden")
