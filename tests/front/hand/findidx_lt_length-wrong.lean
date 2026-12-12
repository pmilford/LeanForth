-- The wrong twin of findidx_lt_length.lean (plan row 9.4.8z20): the last simp only lacks the
-- rule not_and, and Bool.not_eq_true alone finds nothing to rewrite (its ¬(b = true) sits
-- under ¬(x ∈ xs ∧ ..)).
-- Pinned Lean refuses it: lean tests/front/hand/findidx_lt_length-wrong.lean (exit 1, at
-- 14:2 "`simp` made no progress").
open List

theorem hand_findIdx_lt_length_wrong {α : Type u_1} {p : α → Bool} {xs : List α} :
    xs.findIdx p < xs.length ↔ ∃ x ∈ xs, p x := by
  rw [← propext (@Decidable.not_iff_not _ _ _ (Classical.propDecidable _)), propext Nat.not_lt]
  have := @Nat.le_antisymm_iff (xs.findIdx p) xs.length
  simp only [findIdx_le_length, true_and] at this
  rw [← propext this, propext findIdx_eq_length, propext not_exists]
  simp only [Bool.not_eq_true]
