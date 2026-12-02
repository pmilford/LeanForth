-- Pinned Lean's wrong twins of tests/front/tactics/binders/w-*.lf (statement slice B):
-- each must fail with the first line and detail LeanForth's file prints
-- (tactic_check.py --lean).
set_option autoImplicit false

theorem w_binder_class : ∀ [i : Nat], i = i := by sorry
theorem w_local_instance : ∀ (p : Prop) [d : Nat → Decidable p], p = p := by sorry
