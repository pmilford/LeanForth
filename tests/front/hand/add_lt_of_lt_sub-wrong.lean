-- The wrong twin of add_lt_of_lt_sub.lean (plan row 9.4.8z20): the first step of the inner
-- `have` is `apply Nat.le_of_lt` where the proof has `apply Nat.ge_of_not_lt`, so the goal is
-- b < c, which whnf unfolds to Nat.le (b + 1) c: no binder for the `intro` that follows.
-- Pinned Lean refuses it: lean tests/front/hand/add_lt_of_lt_sub-wrong.lean (exit 1, at 10:10
-- "Tactic `introN` failed: There are no additional binders or `let` bindings in the goal to
-- introduce").
theorem hand_add_lt_of_lt_sub_wrong {a b c : Nat} (h : a < c - b) : a + b < c := by
  have hle : b ≤ c := by
    apply Nat.le_of_lt
    intro hgt
    apply Nat.not_lt_zero
    rewrite [Nat.sub_eq_zero_of_le (Nat.le_of_lt hgt)] at h
    exact h
  have : a.succ + b ≤ c := Nat.add_le_of_le_sub hle h
  simp [Nat.succ_add] at this
  exact this
