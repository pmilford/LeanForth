-- The wrong twin of sub_le_succ_sub.lean (prover batch A's fix round): the succ alternative
-- names two variables where its constructor has one field.
-- Pinned Lean refuses it: lean tests/front/hand/sub_le_succ_sub-wrong.lean (exit 1,
-- "Too many variable names provided at alternative `succ`: 2 provided, but 1 expected").
theorem hand_sub_le_succ_sub_wrong (a i : Nat) : a - i ≤ a.succ - i := by
  cases i with
  | zero => apply Nat.le_of_lt; apply Nat.lt_succ_self
  | succ i j => rw [Nat.sub_succ, Nat.succ_sub_succ]; apply Nat.pred_le
