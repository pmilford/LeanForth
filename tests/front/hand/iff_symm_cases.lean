-- The Lean text beside tests/front/hand/iff_symm_cases.lf (prover batch B): the statement of
-- Lean 4.35.0's Iff.symm (src/lean/Init/Core.lean:1059, under `variable {a b c d : Prop}`),
-- whose own proof is the term Iff.intro h.mpr h.mp, proved by cases on the Iff hypothesis.
-- Pinned Lean accepts it: lean tests/front/hand/iff_symm_cases.lean (exit 0).
theorem hand_iff_symm {a b : Prop} (h : a ↔ b) : b ↔ a := by
  cases h with
  | intro mp mpr => exact Iff.intro mpr mp

-- The statement is Init's: the kernel finds the two theorems' types equal.
example : @hand_iff_symm = @Iff.symm := rfl
