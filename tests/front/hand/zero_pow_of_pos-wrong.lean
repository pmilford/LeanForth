-- The wrong twin of zero_pow_of_pos.lean (prover batch A's fix round): the zero alternative is
-- left out.
-- Pinned Lean refuses it: lean tests/front/hand/zero_pow_of_pos-wrong.lean (exit 1,
-- "Alternative `zero` has not been provided").
theorem hand_zero_pow_of_pos_wrong (n : Nat) (h : 0 < n) : 0 ^ n = 0 := by
  cases n with
  | succ n => simp [Nat.pow_succ]
