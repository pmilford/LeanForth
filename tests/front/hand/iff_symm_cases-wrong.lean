-- The wrong twin of iff_symm_cases.lean (prover batch B): the alternative is named mk, which
-- is no constructor of Iff (its one constructor is intro).
-- Pinned Lean refuses it: lean tests/front/hand/iff_symm_cases-wrong.lean (exit 1, "Invalid
-- alternative name `mk`: Expected `intro`").
theorem hand_iff_symm_wrong {a b : Prop} (h : a ↔ b) : b ↔ a := by
  cases h with
  | mk mp mpr => exact Iff.intro mpr mp
