-- The wrong twin of pow_zero_fin.lean (prover batch B): exact's term swaps Nat.powMod_zero's
-- base and modulus, proving powMod n 0 a.val = 1 % a.val.
-- Pinned Lean refuses it: lean tests/front/hand/pow_zero_fin-wrong.lean (exit 1, "Type
-- mismatch").
theorem hand_fin_pow_zero_wrong {n : Nat} [NeZero n] (a : Fin n) : a ^ 0 = 1 := by
  ext; exact Nat.powMod_zero n a.val
