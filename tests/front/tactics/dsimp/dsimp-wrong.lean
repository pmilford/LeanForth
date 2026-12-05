-- Pinned Lean's errors for the wrong twins of tests/front/tactics/dsimp/w-*.lf (plan row
-- 9.4.8z19, simp family slice 4: dsimp): tactic_check.py --lean checks that each message the
-- LeanForth file must print is Lean's.
set_option linter.unusedVariables false

theorem w_no_progress (a : Nat) : a = 1 + 1 := by dsimp only
theorem w_non_rfl (a : Nat) : 0 + a = a := by dsimp only [Nat.zero_add]
theorem w_at (a : Nat) (h : a = 0) : a = 0 := by dsimp only [Nat.add_zero] at h ⊢
theorem w_unsolved (a : Nat) : a + 0 = 1 := by dsimp only [Nat.add_zero]
theorem w_false (p q : Prop) (h : q) : p := by dsimp only at h
theorem w_true : False := by dsimp only
theorem w_proj (a : Nat) : (a, 0).1 = 0 := by dsimp only
theorem w_unfold (a : Nat) : Nat.pred (a + 1) = a + 1 := by dsimp only [Nat.pred]
theorem w_eta : (fun x => Nat.succ x) = Nat.pred := by dsimp only
theorem w_default (x : Fin 5) : True := by dsimp at x
theorem w_star (a b : Nat) (h : a = b) : a = b := by dsimp only [Nat.add_zero, *]
