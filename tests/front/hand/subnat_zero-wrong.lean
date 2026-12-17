-- The wrong twin of subnat_zero.lean (prover batch B): a second ext after simp has proved
-- the goal.
-- Pinned Lean refuses it: lean tests/front/hand/subnat_zero-wrong.lean (exit 1, "No goals to
-- be solved").
theorem hand_subNat_zero_wrong {n : Nat} (i : Fin n) (h : 0 ≤ (i : Nat)) :
    Fin.subNat 0 i h = i := by
  ext
  simp
  ext
