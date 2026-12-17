-- The wrong twin of pred_mul.lean (prover batch A's fix round): the last rewrite,
-- Nat.add_sub_cancel, is left out, so n * m + m - m = n * m stays.
-- Pinned Lean refuses it: lean tests/front/hand/pred_mul-wrong.lean (exit 1, "unsolved goals").
theorem hand_pred_mul_wrong (n m : Nat) : Nat.pred n * m = n * m - m := by
  cases n with
  | zero   => simp
  | succ n => rw [Nat.pred_succ, Nat.succ_mul]
