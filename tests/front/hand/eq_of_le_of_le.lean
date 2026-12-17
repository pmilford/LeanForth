-- The Lean text beside tests/front/hand/eq_of_le_of_le.lf (plan row 9.4.8z20; batch O1): Lean
-- 4.35.0's Lean.Grind.Nat.eq_of_le_of_le (src/lean/Init/Grind/Offset.lean:93), under a name of
-- its own.
-- Pinned Lean accepts it: lean tests/front/hand/eq_of_le_of_le.lean (exit 0).
theorem hand_eq_of_le_of_le (u v : Nat) : u ≤ v → v ≤ u → u = v := by
  omega

-- The statement is Init's: the kernel finds the two theorems' types equal.
example : @hand_eq_of_le_of_le = @Lean.Grind.Nat.eq_of_le_of_le := rfl
