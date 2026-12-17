-- The Lean text beside tests/front/hand/subnat_zero.lf (prover batch B): Lean 4.35.0's
-- Fin.subNat_zero (src/lean/Init/Data/Fin/Lemmas.lean:828), under a name of its own, with its
-- auto-bound n written as Lean elaborates it, {n : Nat}.
-- Pinned Lean accepts it: lean tests/front/hand/subnat_zero.lean (exit 0).
theorem hand_subNat_zero {n : Nat} (i : Fin n) (h : 0 ≤ (i : Nat)) : Fin.subNat 0 i h = i := by
  ext
  simp

-- The statement is Init's: the kernel finds the two theorems' types equal.
example : @hand_subNat_zero = @Fin.subNat_zero := rfl
