-- The wrong twin of le_sub_of_add_le.lean (plan row 9.4.8z20): the simp of the first `have`
-- lacks the rule `← hd`, so it cannot close a + d + b = c.
-- Pinned Lean refuses it: lean tests/front/hand/le_sub_of_add_le-wrong.lean (exit 1,
-- "unsolved goals" at 8:29, the goal left ⊢ a + (b + d) = c).
theorem hand_le_sub_of_add_le_wrong {a b c : Nat} (h : a + b ≤ c) : a ≤ c - b := by
  obtain ⟨d, hd⟩ := Nat.le.dest h
  apply Nat.le.intro
  have hd : a + d + b = c := by simp [Nat.add_comm, Nat.add_left_comm]
  have hd : c - b = a + d := Nat.sub_eq_of_eq_add hd.symm
  exact hd.symm
