#!/usr/bin/env python3
"""dsimp end to end against pinned Lean (simp family slice 4, plan row 9.4.8z19:
src/front/tactics/dsimp.fs's by-dsimp, by-dsimp[ ] and by-dsimp-only[ ], src/front/simp/goal.fs's
lf-goal-dsimp (dsimpGoal) and src/front/simp/dsimp.fs's lf-dsimp (dsimpImpl)). The harness and
its usage are tests/front/tactics/tactic_check.py's, against simp's slice of Init
(tests/front/simp-slice.ndjson and its data), with this directory's own Lean twins (dsimp.lean,
dsimp-wrong.lean) and golden (dsimp.golden). UNSUPPORTED are the texts LeanForth answers 99 (not
supported yet) for, which Lean accepts."""
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT / "tests/front/tactics"))
import tactic_check  # noqa: E402

D = "tests/front/tactics/dsimp/"
ENV = tactic_check.Env("tests/front/simp-slice.ndjson", "tests/front/simp-slice.elab.ndjson",
                       "simp-dump")
FILES = [(D + "dsimp.lf", ["ds_rfl", "ds_eq_refl", "ds_at", "ds_at_both", "ds_target", "ds_false",
                           "ds_true", "ds_proj", "ds_unfold", "ds_eta", "ds_default",
                           "ds_rules"])]
NO_PROGRESS = "`dsimp` made no progress"
UNSOLVED = "unsolved goals"
WRONG = [(D + "w-no-progress.lf", 514, NO_PROGRESS, ""),
         (D + "w-non-rfl.lf", 514, NO_PROGRESS, ""),
         (D + "w-at.lf", 514, NO_PROGRESS, ""),
         (D + "w-unsolved.lf", 89, UNSOLVED, "a : Nat\n⊢ a = 1"),
         (D + "w-false.lf", 514, NO_PROGRESS, ""),
         (D + "w-true.lf", 514, NO_PROGRESS, ""),
         (D + "w-proj.lf", 89, UNSOLVED, "a : Nat\n⊢ a = 0"),
         (D + "w-unfold.lf", 89, UNSOLVED, "a : Nat\n⊢ a = a + 1"),
         (D + "w-eta.lf", 514, NO_PROGRESS, ""),
         (D + "w-default.lf", 514, NO_PROGRESS, ""),
         (D + "w-star.lf", 515, "unexpected token '*'; expected ']'", "")]
NOT_YET = "not supported yet: this case of the tactic"
UNSUPPORTED = [(D + "u-default-eq.lf", 99, NOT_YET)]

if __name__ == "__main__":
    tactic_check.main("dsimp", FILES, WRONG, UNSUPPORTED, env=ENV, lean=D + "dsimp.lean",
                      lean_wrong=D + "dsimp-wrong.lean", golden=ROOT / D / "dsimp.golden")
