#!/usr/bin/env python3
"""Prover batch C end to end against pinned Lean: split on an if-then-else (by-split,
by-split at[ h ]: ite and dite, the condition's own first, ¬¬c discharged by c, at a
hypothesis, <;> over the two goals, a ∀'s domain before its body, the newest hypothesis that
fits, a later dsimp as Lean's), split's errors (672 none in the goal, an implicit argument not
visited, the conjunction's cases hint, True's none, a domain simp leaves; 673 none in a
hypothesis) and what is not supported yet (at[ * ], several locations, a match, an
if-then-else applied to more arguments, a structure's cases hint); the harness and its usage
are tests/front/tactics/tactic_check.py's, against simp's slice of Init
(tests/front/simp-slice.ndjson, which holds split's four simp lemmas and not_not_intro), with
this batch's own Lean twins (split.lean, split-wrong.lean) and golden (split.golden)."""
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT / "tests/front/tactics"))
import tactic_check  # noqa: E402

D = "tests/front/tactics/split/"
ENV = tactic_check.Env("tests/front/simp-slice.ndjson", "tests/front/simp-slice.elab.ndjson",
                       "simp-dump")
FILES = [(D + "split.lf", ["sp_ite", "sp_dite", "sp_nested", "sp_notnot", "sp_at", "sp_then", "sp_over",
                           "sp_dsimp", "sp_dsimp_hyp", "sp_domain", "sp_newest"])]
FAILED = "Tactic `split` failed: Could not split an `if` or `match` expression in the "
TRACE = "Hint: Use `set_option trace.split.failure true` to display additional diagnostic information"
WRONG = [(D + "w-none.lf", 672, FAILED + "goal", f"\n{TRACE}\n\na : Nat\n⊢ a = a"),
         (D + "w-hyp.lf", 673, FAILED + "type `a = 1` of `h`",
          f"\n{TRACE}\n\na : Nat\nh : a = 1\n⊢ a = 1"),
         # (LeanForth prints x's type as @ite Type p inst Nat Nat: no if-then-else notation)
         (D + "w-implicit.lf", 672, FAILED + "goal", f"\n{TRACE}\n\np : Prop\ninst : Decidable p\nx : "),
         (D + "w-and.lf", 672, FAILED + "goal",
          "\nHint: If you meant to destruct this conjunction, use the `cases` tactic instead\n\n"
          f"{TRACE}\n\np q : Prop\nhp : p\nhq : q\n⊢ p ∧ q"),
         (D + "w-true.lf", 672, FAILED + "goal", f"\n{TRACE}\n\n⊢ True"),
         (D + "w-domain.lf", 672, FAILED + "goal", f"\n{TRACE}\n\np : Prop\ninst : Decidable p\n⊢ ")]
UNSUPPORTED = [(D + "u-star.lf", 99, "not supported yet"),
               (D + "u-two.lf", 99, "not supported yet"),
               (D + "u-match.lf", 99, "not supported yet"),
               (D + "u-over.lf", 99, "not supported yet"),
               (D + "u-iff.lf", 99, "not supported yet")]

if __name__ == "__main__":
    tactic_check.main("split", FILES, WRONG, UNSUPPORTED, env=ENV, lean=D + "split.lean",
                      lean_wrong=D + "split-wrong.lean", golden=ROOT / D / "split.golden")
