-- Pinned Lean's errors for the wrong twins of tests/front/tactics/prover-b/w-*.lf (prover
-- batch B): tactic_check.py --lean checks that each message the LeanForth file must print is
-- Lean's.
set_option linter.unusedVariables false

theorem w_rw_side (n m : Nat) (h : m ≤ n) : n - m + m = n := by
  rw [Nat.sub_add_cancel]
theorem w_ext_not_eq (p : Prop) : p ↔ p := by
  ext
theorem w_ext_none (n : Nat) : n = n := by
  ext
-- u-ext-rfl.lf's twin (LeanForth: not supported yet, 99): ext's pattern rfl substitutes.
theorem w_ext_rfl (f g : Nat → Nat) (h : ∀ x, f x = g x) : f = g := by
  ext rfl
  exact h rfl
