-- The Lean text beside tests/front/hand/add_sub_of_le.lf (plan row 9.4.8z20): Lean 4.35.0's
-- Nat.add_sub_of_le (src/lean/Init/Data/Nat/Basic.lean:980), under a name of its own, with
-- Init's names written in full (the source is inside `namespace Nat`). One spelling changed,
-- accepted by Lean (README.md says why): `have hne : b - a ≠ 0 := Nat.sub_ne_zero_of_lt h`
-- is proved by `apply` and `exact`. Since batch 10 the induction is Lean's own again (it
-- generalizes h; no revert h before it, no intro h in each case).
-- Pinned Lean accepts it: lean tests/front/hand/add_sub_of_le.lean (exit 0).
theorem hand_add_sub_of_le {a b : Nat} (h : a ≤ b) : a + (b - a) = b := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hne : b - a ≠ 0 := by
      apply Nat.sub_ne_zero_of_lt; exact h
    have : a ≤ b := Nat.le_of_succ_le h
    rw [Nat.sub_succ, Nat.succ_add, ← Nat.add_succ, Nat.succ_pred hne, ih this]

-- The statement is Init's: the kernel finds the two theorems' types equal.
example : @hand_add_sub_of_le = @Nat.add_sub_of_le := rfl
