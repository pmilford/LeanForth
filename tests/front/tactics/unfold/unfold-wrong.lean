-- Pinned Lean's errors for the wrong twins of tests/front/tactics/unfold/w-*.lf (simp family
-- slice 2): tactic_check.py --lean checks that each message the LeanForth file must print is
-- Lean's.
set_option linter.unusedVariables false

def dbl (n : Nat) : Nat := n + n
def tpl (n : Nat) : Nat := n + n + n
theorem w_same (n : Nat) : n + n = n + n := by
  unfold dbl
  rfl
theorem w_two (n : Nat) (k : dbl n = tpl n) : n + n = n + n + n := by
  unfold dbl tpl at k ⊢
  exact k
theorem w_not_let (n : Nat) : n = n := by
  unfold n
  rfl
theorem w_let_same (n m : Nat) (k : n = m) : n = m := by
  let x : Nat := n + m
  unfold x at k
  exact k
theorem w_ctor : Nat.zero = Nat.zero := by
  unfold Nat.zero
  rfl
theorem w_intro (n : Nat) : ∀ m : Nat, m = n → True := by
  intro m k
  unfold dbl at k
  trivial
theorem w_rec_same (n : Nat) : n = n := by
  unfold Nat.add
  rfl
theorem w_have (n : Nat) (h : n = n) : n = n := by
  have k : n = n := h
  unfold k
  exact k
