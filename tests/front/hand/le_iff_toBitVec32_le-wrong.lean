-- The wrong twin of le_iff_toBitVec32_le.lean (prover batch A's fix round): subst h is left
-- out, so the casts' equation is h : System.Platform.numBits = x, not rfl, and BitVec.cast_eq
-- does not apply.
-- Pinned Lean refuses it: lean tests/front/hand/le_iff_toBitVec32_le-wrong.lean (exit 1,
-- "`simp` made no progress").
theorem hand_le_iff_toBitVec32_le_wrong {a b : USize} (h : System.Platform.numBits = 32) :
    a ≤ b ↔ a.toBitVec32 h ≤ b.toBitVec32 h := by
  simp only [USize.le_iff_toBitVec_le, USize.toBitVec32_eq_toBitVec]
  generalize 32 = x at *
  simp only [BitVec.cast_eq]
