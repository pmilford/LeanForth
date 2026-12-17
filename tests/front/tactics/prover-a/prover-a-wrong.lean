-- Pinned Lean's errors for the wrong twins of tests/front/tactics/prover-a/w-*.lf (prover
-- batch A): tactic_check.py --lean checks that each message the LeanForth file must print is
-- Lean's.
set_option linter.unusedVariables false

theorem w_missing (p q : Prop) (h : p ∨ q) : q ∨ p := by
  cases h with
  | inl hp => exact Or.inr hp
theorem w_unneeded (a : Nat) (h : 0 = a + 1) : False := by
  cases h with
  | refl => rfl
theorem w_not_ind (f : Nat → Nat) : True := by
  cases f
theorem w_dep (f : Nat → Nat) (a b : Nat) (h : f a = f b) : True := by
  cases h
  trivial
theorem w_gen_dep (α : Type) (l : List α) : l = l := by
  induction l generalizing α
  rfl
  rfl
theorem w_gen_auto (n m : Nat) (h : m = n) : n = m := by
  induction n generalizing h
  case zero => exact Eq.symm h
  case succ k ih => exact Eq.symm h
