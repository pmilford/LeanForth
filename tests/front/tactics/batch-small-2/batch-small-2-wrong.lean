-- Pinned Lean's errors for the wrong twins of tests/front/tactics/batch-small-2/w-*.lf (plan
-- row 9.4.8z12, small tactics 2): tactic_check.py --lean checks that each message the
-- LeanForth file must print is Lean's. The u_* theorems are u-*.lf texts LeanForth answers
-- not supported yet for, which Lean rejects too (u_calc_target: throwCalcFailure's sides;
-- u_calc_hole: (_ : Nat) is no type); u-calc-odd.lf has no Lean twin (a first step written
-- alone has no LeanForth form).
set_option linter.unusedVariables false

theorem w_calc_lhs (a b c : Nat) (h1 : a = b) (h2 : a = c) : a = c := by
  calc a = b := h1
    a = c := h2
theorem w_calc_trans (a b c : Nat) (h1 : a = b ∧ b = c) (h2 : b = c ∧ c = a) :
    a = b ∧ c = a := by
  calc a = b ∧ b = c := h1
    _ ∧ c = a := h2
theorem w_calc_relation (a b : Nat) (h : a = b) : a = b := by
  calc True := trivial
theorem u_calc_target (a b c : Nat) (h1 : a = b) (h2 : b = c) : c = a := by
  calc a = b := h1
    _ = c := h2
theorem u_calc_hole (a b : Nat) (h1 : a = b) : a = b := by
  calc a = b := h1
    _ := h1
theorem w_wr_exact (a b : Nat) (h : Nat.pred (Nat.succ a) = b) : a = b := by
  with_reducible exact h
theorem w_wr_not_iff (a c : Nat) : ¬ a ≤ c := by
  with_reducible exact Iff.rfl
theorem w_wr_not_true (a c : Nat) (h : True) : ¬ a ≤ c := by
  with_reducible exact h
theorem w_wr_rfl (a : Nat) : a + 0 = a := by
  with_reducible rfl
-- simp batch 5 B: isDefEqProjInst unfolds a + b to Nat.add a b, not Nat.add b a.
theorem w_wr_inst (a b c : Nat) (h : a + b = c) : Nat.add b a = c := by
  with_reducible_and_instances exact h
-- simp batch 5 C: l[?j + 1]? against l[0]?, no ?j makes the indices equal.
theorem w_getelem_exact (l : List Nat) (o : Option Nat)
    (h : ∀ j : Nat, l[j + 1]? = o) : l[0]? = o := by exact h _
theorem w_calc_order (a b c : Nat) (h1 : a = b) (h2 : c = c) : a = b ∧ c = c := by
  constructor
  calc a = b := ?_;
  exact h2
  exact h1
theorem w_calc_tagged (a b c : Nat) (h1 : a = b) (h2 : b = c) : a = c ∧ a = c := by
  constructor
  calc a = b := ?_
    _ = c := ?_;
  calc a = b := h1
    _ = c := h2
  case left.calc_2 => exact h2
  exact h1
theorem w_calc_natural (a b c : Nat) (h1 : a = b) (h2 : b = c) : a = c := by
  calc a = b := _
    _ = c := h2;
  exact h1
theorem w_rw_iff (a b : Nat) (h : a = b) : Nat.pred (Nat.succ a) = b ↔ b = b := by
  rw [h]
theorem w_rw_all (a b : Nat) (h : a = b) : Nat.pred (Nat.succ a) = b ↔ b = b := by
  with_unfolding_all rw [h]
