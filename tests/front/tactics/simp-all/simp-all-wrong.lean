-- Pinned Lean's errors for the wrong twins of tests/front/tactics/simp-all/w-*.lf (plan row
-- 9.4.8z19, simp family slice 4: simp_all): tactic_check.py --lean checks that each message the
-- LeanForth file must print is Lean's.
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

theorem w_no_progress (p q : Prop) (h : p) : q := by simp_all only
theorem w_erase (a b : Nat) (h : a = b) : a = b := by simp_all only [-h]
theorem w_erase_entry (a b : Nat) (h : a + 0 = b) (p : Prop) : p := by
  simp_all only [Nat.add_zero, -h]
theorem w_order (a b : Nat) (h1 : a + 0 = b) (h2 : b = 1) (p : Prop) : p := by
  simp_all only [Nat.add_zero]
theorem w_true (a : Nat) (h : a + 0 = a) (p : Prop) : p := by simp_all only [Nat.add_zero]
theorem w_p2 (a b : Nat) (h1 : a = b) (h2 : b = 3) : a = 4 := by simp_all only
theorem w_false (a : Nat) (p : Prop) (h : ¬(a + 0 = 1)) : p := by
  simp_all only [Nat.add_zero, not_true_eq_false]
theorem w_star (a b : Nat) (h : a = b) : b = a := by simp_all only [*]
theorem w_named (a b : Nat) (h : a = b) (hq : a + 1 = 3) (p : Prop) : p := by
  simp_all only [h]
theorem w_stale (a b c : Nat) (p q : Prop) (h1 : p ∧ a + 0 = b) (h2 : b + 0 = c) : q := by
  simp_all only [Nat.add_zero, true_and]
