-- The Lean text beside tests/front/hand/zipidx_eq_append_iff.lf (plan row 9.4.8z20): Lean
-- 4.35.0's List.zipIdx_eq_append_iff (src/lean/Init/Data/List/Nat/Range.lean:399), under a
-- name of its own so that it does not clash with Init's. Lean's source leaves α, l₁ and l₂ to
-- auto-bound implicits; they are written here as Lean elaborates them
-- (#check @List.zipIdx_eq_append_iff): {α : Type u_1} {l₁ l₂ : List (α × Nat)}. One spelling
-- changed (2026-12-12; README.md says why): the two `↔` rewrite rules are given as `propext` of
-- them, the equation Lean's rewrite makes of them (Meta/Tactic/Rewrite.lean:96-100).
-- Pinned Lean accepts it: lean tests/front/hand/zipidx_eq_append_iff.lean (exit 0).
open List

theorem hand_zipIdx_eq_append_iff {α : Type u_1} {l₁ l₂ : List (α × Nat)} {l : List α}
    {k : Nat} :
    zipIdx l k = l₁ ++ l₂ ↔
      ∃ l₁' l₂', l = l₁' ++ l₂' ∧ l₁ = zipIdx l₁' k ∧ l₂ = zipIdx l₂' (k + l₁'.length) := by
  rw [zipIdx_eq_zip_range', propext zip_eq_append_iff]
  constructor
  · rintro ⟨ws, xs, ys, zs, h, rfl, h', rfl, rfl⟩
    rw [propext range'_eq_append_iff] at h'
    obtain ⟨k, -, rfl, rfl⟩ := h'
    simp only [length_range'] at h
    obtain rfl := h
    refine ⟨ws, xs, rfl, ?_⟩
    simp [zipIdx_eq_zip_range', length_append]
  · rintro ⟨l₁', l₂', rfl, rfl, rfl⟩
    simp only [zipIdx_eq_zip_range']
    refine ⟨l₁', l₂', range' k l₁'.length, range' (k + l₁'.length) l₂'.length, ?_⟩
    simp

-- The statement is Init's: the kernel finds the two theorems' types equal.
example : @hand_zipIdx_eq_append_iff = @List.zipIdx_eq_append_iff := rfl
