-- Wrong twins of tests/front/tactics/simp-5/w-*.lf (plan row FE9, simp family slice 1):
-- pinned Lean must refuse each with the message check.py names.
theorem w_rev_not (a : Nat) : ¬a < a := by simp only [← Nat.lt_irrefl]
theorem w_rev_true (a : Nat) : a ≤ a := by simp only [← Nat.le_refl]
theorem refl_n (n : Nat) : n = n := rfl
theorem w_bad (a : Nat) : a = a := by simp only [refl_n]
theorem w_erase_inv (a b : Nat) (h : ¬a < b) : b ≤ a := by
  simp only [← Nat.not_lt, -Nat.not_lt]; assumption
theorem w_star_at_self (a b : Nat) (h : a = b) : a = b := by simp only [*] at h
