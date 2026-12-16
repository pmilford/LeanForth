-- Pinned Lean's error for the wrong twin of tests/front/tactics/rw-eqns/w-rw.lf.
theorem w_rw (a b : Nat) : Nat.add a b = Nat.add b a := by
  rw [Nat.pow]
