-- The Lean text beside tests/front/hand/findidx_lt_length.lf (plan row 9.4.8z20): Lean 4.35.0's
-- List.findIdx_lt_length (src/lean/Init/Data/List/Find.lean:615), under a name of its own.
-- Lean's source leaves α to an auto-bound implicit; it is written here as Lean elaborates it
-- (#check @List.findIdx_lt_length): {α : Type u_1}. One spelling changed, accepted by Lean
-- (README.md says why): each rewrite rule that is an `↔` is given as `propext` of it, which is
-- the equation Lean's rewrite makes of it (Meta/Tactic/Rewrite.lean:96-100).
-- Pinned Lean accepts it: lean tests/front/hand/findidx_lt_length.lean (exit 0).
open List

theorem hand_findIdx_lt_length {α : Type u_1} {p : α → Bool} {xs : List α} :
    xs.findIdx p < xs.length ↔ ∃ x ∈ xs, p x := by
  rw [← propext (@Decidable.not_iff_not _ _ _ (Classical.propDecidable _)), propext Nat.not_lt]
  have := @Nat.le_antisymm_iff (xs.findIdx p) xs.length
  simp only [findIdx_le_length, true_and] at this
  rw [← propext this, propext findIdx_eq_length, propext not_exists]
  simp only [Bool.not_eq_true, not_and]

-- The statement is Init's: the kernel finds the two theorems' types equal.
example : @hand_findIdx_lt_length = @List.findIdx_lt_length := rfl
