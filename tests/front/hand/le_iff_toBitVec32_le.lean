-- The Lean text beside tests/front/hand/le_iff_toBitVec32_le.lf (prover batch A's fix round):
-- Lean 4.35.0's USize.le_iff_toBitVec32_le (src/lean/Init/Data/UInt/IntToBitVec.lean:23),
-- under a name of its own: a simp only, then generalize 32 = x at * (the goal and h) and
-- subst. One step changed, accepted by Lean: the last, rfl, is simp only [BitVec.cast_eq]
-- (README.md, gaps: LeanForth's rfl does not yet see BitVec.cast rfl x defeq x, 93).
-- Pinned Lean accepts it: lean tests/front/hand/le_iff_toBitVec32_le.lean (exit 0).
theorem hand_le_iff_toBitVec32_le {a b : USize} (h : System.Platform.numBits = 32) :
    a ≤ b ↔ a.toBitVec32 h ≤ b.toBitVec32 h := by
  simp only [USize.le_iff_toBitVec_le, USize.toBitVec32_eq_toBitVec]
  generalize 32 = x at *
  subst h
  simp only [BitVec.cast_eq]

-- The statement is Init's: the kernel finds the two theorems' types equal.
example : @hand_le_iff_toBitVec32_le = @USize.le_iff_toBitVec32_le := rfl
