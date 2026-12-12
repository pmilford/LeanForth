-- The Lean text beside tests/front/hand/findidx_lt_length.lf (plan row 9.4.8z20): Lean 4.35.0's
-- List.findIdx_lt_length (src/lean/Init/Data/List/Find.lean:615), under a name of its own.
-- Lean's source leaves α to an auto-bound implicit; it is written here as Lean elaborates it
-- (#check @List.findIdx_lt_length): {α : Type u_1}. One spelling changed, accepted by Lean
-- (README.md says why): `← Decidable.not_iff_not` is given its second instance,
-- `Classical.propDecidable _`.
-- Pinned Lean accepts it: lean tests/front/hand/findidx_lt_length.lean (exit 0).
open List

theorem hand_findIdx_lt_length {α : Type u_1} {p : α → Bool} {xs : List α} :
    xs.findIdx p < xs.length ↔ ∃ x ∈ xs, p x := by
  rw [← @Decidable.not_iff_not _ _ _ (Classical.propDecidable _), Nat.not_lt]
  have := @Nat.le_antisymm_iff (xs.findIdx p) xs.length
  simp only [findIdx_le_length, true_and] at this
  rw [← this, findIdx_eq_length, not_exists]
  simp only [Bool.not_eq_true, not_and]

-- The statement is Init's: the kernel finds the two theorems' types equal.
example : @hand_findIdx_lt_length = @List.findIdx_lt_length := rfl
