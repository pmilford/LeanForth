-- The Lean text beside tests/front/hand/sub_le_succ_sub.lf (prover batch A's fix round): Lean
-- 4.35.0's Nat.sub_le_succ_sub (src/lean/Init/Data/Nat/Basic.lean:952), under a name of its
-- own, with Init's names written in full (the source is inside `namespace Nat`).
-- Pinned Lean accepts it: lean tests/front/hand/sub_le_succ_sub.lean (exit 0).
theorem hand_sub_le_succ_sub (a i : Nat) : a - i ≤ a.succ - i := by
  cases i with
  | zero => apply Nat.le_of_lt; apply Nat.lt_succ_self
  | succ i => rw [Nat.sub_succ, Nat.succ_sub_succ]; apply Nat.pred_le

-- The statement is Init's: the kernel finds the two theorems' types equal.
example : @hand_sub_le_succ_sub = @Nat.sub_le_succ_sub := rfl
