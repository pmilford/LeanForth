-- Pinned Lean's errors for the wrong twins of tests/front/tactics/simp-unfold/w-*.lf (simp
-- family slice 2): tactic_check.py --lean checks that each message the LeanForth file must
-- print is Lean's.
set_option linter.unusedVariables false

def dbl (n : Nat) : Nat := Nat.add n n
theorem w_symm_def (n : Nat) : Nat.add n n = dbl n := by
  simp only [← dbl]
theorem w_erased_both (n : Nat) : Nat.add n (Nat.succ n) = Nat.succ (Nat.add n n) := by
  simp only [Nat.add, -Nat.add, -Nat.add.eq_2]
