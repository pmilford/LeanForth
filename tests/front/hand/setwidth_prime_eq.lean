-- The Lean text beside tests/front/hand/setwidth_prime_eq.lf (prover batch B): Lean 4.35.0's
-- BitVec.setWidth'_eq (src/lean/Init/Data/BitVec/Lemmas.lean:995), under a name of its own,
-- with Init's names written in full (the source is inside `namespace BitVec`) and its
-- auto-bound w and v written as Lean elaborates them, {w v : Nat}.
-- Pinned Lean accepts it: lean tests/front/hand/setwidth_prime_eq.lean (exit 0).
theorem hand_setWidth_prime_eq {w v : Nat} {x : BitVec w} (h : w ≤ v) :
    x.setWidth' h = x.setWidth v := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth']
  rw [Nat.mod_eq_of_lt]
  exact Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (Nat.zero_lt_two) h)

-- The statement is Init's: the kernel finds the two theorems' types equal.
example : @hand_setWidth_prime_eq = @BitVec.setWidth'_eq := rfl
