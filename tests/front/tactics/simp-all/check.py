#!/usr/bin/env python3
"""simp_all end to end against pinned Lean (simp family slice 4b, plan row 9.4.8z19:
src/front/tactics/simp-all.fs's by-simp-all, by-simp-all[ ] and by-simp-all-only[ ], and
src/front/simp/simp-all.fs's lf-goal-simp-all, Lean's SimpAll.main). The harness and its usage
are tests/front/tactics/tactic_check.py's, against simp's slice of Init
(tests/front/simp-slice.ndjson and its data), with this directory's own Lean twins
(simp-all.lean, simp-all-wrong.lean) and golden (simp-all.golden). The context each unsolved
goal prints is Lean's, so the hypotheses' order after simp_all (#2334) is compared too.
UNSUPPORTED are the texts LeanForth answers 99 (not supported yet) for, which Lean accepts."""
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT / "tests/front/tactics"))
import tactic_check  # noqa: E402

D = "tests/front/tactics/simp-all/"
ENV = tactic_check.Env("tests/front/simp-slice.ndjson", "tests/front/simp-slice.elab.ndjson",
                       "simp-dump")
FILES = [(D + "simp-all.lf", ["sa_hyp=propext", "sa_p2=propext", "sa_rules=propext",
                              "sa_false=propext", "sa_false_hyp", "sa_true", "sa_each=propext",
                              "sa_named=propext", "sa_and=propext", "sa_after=propext",
                              "sa_default=propext", "sa_default_rules=propext",
                              "sa_late=propext", "sa_rhs=propext", "sa_stale_close=propext"])]
NO_PROGRESS = "simp_all made no progress"
UNSOLVED = "unsolved goals"
WRONG = [(D + "w-no-progress.lf", 509, NO_PROGRESS, ""),
         (D + "w-erase.lf", 509, NO_PROGRESS, ""),
         (D + "w-erase-entry.lf", 509, NO_PROGRESS, ""),
         (D + "w-order.lf", 89, UNSOLVED, "a b : Nat\np : Prop\nh1 : a = 1\nh2 : b = 1\n⊢ p"),
         (D + "w-true.lf", 89, UNSOLVED, "a : Nat\np : Prop\n⊢ p"),
         (D + "w-p2.lf", 89, UNSOLVED, "a b : Nat\nh1 : a = 3\nh2 : b = 3\n⊢ 3 = 4"),
         (D + "w-false.lf", 89, UNSOLVED, "a : Nat\np : Prop\nh : ¬a = 1\n⊢ p"),
         (D + "w-star.lf", 515, "unexpected token '*'; expected ']'", ""),
         (D + "w-named.lf", 89, UNSOLVED, "a b : Nat\nh : a = b\np : Prop\nhq : b + 1 = 3\n⊢ p"),
         (D + "w-stale.lf", 89, UNSOLVED, "a b c : Nat\np q : Prop\nh2 : b = c\n⊢ q")]
NOT_YET = "not supported yet: this case of the tactic"
UNSUPPORTED = [(D + "u-arrow.lf", 99, NOT_YET)]

if __name__ == "__main__":
    tactic_check.main("simp-all", FILES, WRONG, UNSUPPORTED, env=ENV, lean=D + "simp-all.lean",
                      lean_wrong=D + "simp-all-wrong.lean", golden=ROOT / D / "simp-all.golden")
