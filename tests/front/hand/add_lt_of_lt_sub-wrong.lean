-- The wrong twin of add_lt_of_lt_sub.lean (plan row 9.4.8z20): the first step of the inner
-- `have` is `apply Nat.le_of_lt` where the proof has `apply Nat.ge_of_not_lt`, so the goal is
-- b < c and the `show` that follows does not fit it.
-- Pinned Lean refuses it: lean tests/front/hand/add_lt_of_lt_sub-wrong.lean (exit 1, at 9:4
-- "'show' tactic failed, pattern c < b → False is not definitionally equal to target b < c").
theorem hand_add_lt_of_lt_sub_wrong {a b c : Nat} (h : a < c - b) : a + b < c := by
  have hle : b ≤ c := by
    apply Nat.le_of_lt
    show c < b → False
    intro hgt
    apply Nat.not_lt_zero
    rewrite [Nat.sub_eq_zero_of_le (Nat.le_of_lt hgt)] at h
    exact h
  have : a.succ + b ≤ c := Nat.add_le_of_le_sub hle h
  simp [Nat.succ_add] at this
  exact this
