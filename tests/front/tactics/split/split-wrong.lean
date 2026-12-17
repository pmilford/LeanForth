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
theorem u_match (n : Nat) (h : Nat.pred n = 0) : True := by
  dsimp only [Nat.pred] at h
  split at h <;> exact True.intro
theorem u_over (p : Prop) [Decidable p] (q : Prop) [Decidable q] (f g : Nat → Nat) (a : Nat) :
    (if p then f else g) (if q then a else a) = (if p then f else g) a := by
  split <;> split <;> rfl
theorem u_iff (p : Prop) : p ↔ p := by
  split
theorem w_true : True := by
  split
theorem w_domain (p : Prop) [inst : Decidable p] : ∀ x : (if p then Nat else Nat), x = x := by
  split
