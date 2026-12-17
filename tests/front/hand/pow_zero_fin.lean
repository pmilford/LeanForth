-- The Lean text beside tests/front/hand/pow_zero_fin.lf (prover batch B): Lean 4.35.0's
-- Fin.pow_zero (src/lean/Init/Data/Fin/Lemmas.lean:1235), under a name of its own, with
-- Init's names written in full (the source is inside `namespace Fin`) and its auto-bound n
-- written as Lean elaborates it, {n : Nat}.
-- Pinned Lean accepts it: lean tests/front/hand/pow_zero_fin.lean (exit 0).
theorem hand_fin_pow_zero {n : Nat} [NeZero n] (a : Fin n) : a ^ 0 = 1 := by
  ext; exact Nat.powMod_zero a.val n

-- The statement is Init's: the kernel finds the two theorems' types equal.
example : @hand_fin_pow_zero = @Fin.pow_zero := rfl
