-- Pinned Lean's errors for the wrong twin of tests/front/tactics/prover-a-vec/w-vec.lf
-- (prover batch A): tactic_check.py --lean checks that the message the LeanForth file must
-- print is Lean's.
set_option linter.unusedVariables false

universe u
inductive Vec (α : Type u) : Nat → Type u where
  | nil : Vec α 0
  | cons {n : Nat} : α → Vec α n → Vec α (n + 1)

theorem w_vec {α : Type} {n : Nat} (a b : α) (v w : Vec α n)
    (h : Vec.cons a v = Vec.cons b w) : v = w := by
  cases h
