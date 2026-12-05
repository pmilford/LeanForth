-- Wrong twins of tests/front/tactics/simp-disch/w-*.lf (plan row 9.4.8z19, simp family
-- slice 3a): pinned Lean must refuse each with the message check.py names.
set_option linter.unusedVariables false
theorem w_ctx (a b : Nat) (h : b ≤ a) : a - b + b = a := by simp only [Nat.sub_add_cancel]
theorem w_nested (a b c : Nat) : a + c - b + b = a + c := by
  simp only [Nat.sub_add_cancel, Nat.le_add_right]
theorem w_rfl (x y : Nat) (hc : ∀ a b : Nat, a = b → a + b = b) : x + y = y := by
  simp only [hc]
theorem w_depth3 (p q r s : Prop) (h1 : p → q) (h2 : r → p) (h3 : s → r) (hs : s) : q := by
  simp only [h1, h2, h3, hs]
