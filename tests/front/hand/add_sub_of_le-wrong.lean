-- The wrong twin of add_sub_of_le.lean (plan row 9.4.8z20): the last rewrite applies ih to
-- h (a + 1 ≤ b) instead of this (a ≤ b).
-- Pinned Lean refuses it: lean tests/front/hand/add_sub_of_le-wrong.lean (exit 1,
-- "Application type mismatch: The argument h has type a + 1 ≤ b but is expected to have
-- type a ≤ b").
theorem hand_add_sub_of_le_wrong {a b : Nat} (h : a ≤ b) : a + (b - a) = b := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hne : b - a ≠ 0 := by
      apply Nat.sub_ne_zero_of_lt; exact h
    have : a ≤ b := Nat.le_of_succ_le h
    rw [Nat.sub_succ, Nat.succ_add, ← Nat.add_succ, Nat.succ_pred hne, ih h]
