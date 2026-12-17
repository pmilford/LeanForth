-- The wrong twin of addnat_zero.lean (prover batch B): simp is left out, so ext's goal,
-- ↑(i.addNat 0) = ↑i, stays open.
-- Pinned Lean refuses it: lean tests/front/hand/addnat_zero-wrong.lean (exit 1, "unsolved
-- goals").
theorem hand_addNat_zero_wrong (n : Nat) (i : Fin n) : Fin.addNat i 0 = i := by
  ext
