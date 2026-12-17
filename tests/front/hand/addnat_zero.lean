-- The Lean text beside tests/front/hand/addnat_zero.lf (prover batch B): Lean 4.35.0's
-- Fin.addNat_zero (src/lean/Init/Data/Fin/Lemmas.lean:659), under a name of its own, with
-- Init's names written in full (the source is inside `namespace Fin`).
-- Pinned Lean accepts it: lean tests/front/hand/addnat_zero.lean (exit 0).
theorem hand_addNat_zero (n : Nat) (i : Fin n) : Fin.addNat i 0 = i := by
  ext
  simp

-- The statement is Init's: the kernel finds the two theorems' types equal.
example : @hand_addNat_zero = @Fin.addNat_zero := rfl
