-- The wrong twin of sub_one_mul.lean (prover batch A's fix round): the block's last rewrite,
-- Nat.add_sub_cancel, is left out, so n * m + m - m = n * m stays.
-- Pinned Lean refuses it: lean tests/front/hand/sub_one_mul-wrong.lean (exit 1, "unsolved
-- goals").
theorem hand_sub_one_mul_wrong (n m : Nat) : (n - 1) * m = n * m - m := by
  cases n with
  | zero   => simp
  | succ n =>
    (rw [Nat.add_sub_cancel]; rw [Nat.add_one_mul])
