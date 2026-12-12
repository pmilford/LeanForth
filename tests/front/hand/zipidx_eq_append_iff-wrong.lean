-- The wrong twin of zipidx_eq_append_iff.lean (plan row 9.4.8z20): in the second case the
-- third witness is `range' k l₂'.length` where the proof has `range' k l₁'.length`, so the
-- last simp cannot close the goal.
-- Pinned Lean refuses it: lean tests/front/hand/zipidx_eq_append_iff-wrong.lean (exit 1, at
-- 21:2 "unsolved goals", case mpr, the goal left l₁'.length = l₂'.length ∧ ..).
open List

theorem hand_zipIdx_eq_append_iff_wrong {α : Type u_1} {l₁ l₂ : List (α × Nat)} {l : List α}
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
    refine ⟨l₁', l₂', range' k l₂'.length, range' (k + l₁'.length) l₂'.length, ?_⟩
    simp
