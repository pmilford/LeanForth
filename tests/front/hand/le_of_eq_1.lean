-- The Lean text beside tests/front/hand/le_of_eq_1.lf (plan row 9.4.8z20; batch O1): Lean
-- 4.35.0's Lean.Grind.Nat.le_of_eq_1 (src/lean/Init/Grind/Offset.lean:91), under a name of its own.
-- Pinned Lean accepts it: lean tests/front/hand/le_of_eq_1.lean (exit 0).
theorem hand_le_of_eq_1 (u v : Nat) : u = v → u ≤ v := by
  omega

-- The statement is Init's: the kernel finds the two theorems' types equal.
example : @hand_le_of_eq_1 = @Lean.Grind.Nat.le_of_eq_1 := rfl
