-- Pinned Lean's errors for the wrong twins of tests/front/tactics/split/w-*.lf (prover
-- batch C): tactic_check.py --lean checks that each message the LeanForth file must print is
-- Lean's.
set_option linter.unusedVariables false

theorem w_none (a : Nat) : a = a := by
  split
theorem w_hyp (a : Nat) (h : a = 1) : a = 1 := by
  split at h
theorem w_implicit (p : Prop) [inst : Decidable p] (x : if p then Nat else Nat) : x = x := by
  split
theorem w_and (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  split
-- u-*.lf's twins (LeanForth: not supported yet, 99).
theorem u_star (p : Prop) [Decidable p] (a : Nat) (h : (if p then a else a) = a) : a = a := by
  split at *
theorem u_two (p : Prop) [Decidable p] (a : Nat) (h : (if p then a else a) = a) :
    (if p then a else a) = a := by
  split at h ⊢
theorem w_true : True := by
  split
theorem w_domain (p : Prop) [inst : Decidable p] : ∀ x : (if p then Nat else Nat), x = x := by
  split
