-- The Lean text beside tests/front/hand/le_offset.lf (plan row 9.4.8z20; batch O1): Lean
-- 4.35.0's Lean.Grind.Nat.le_offset (src/lean/Init/Grind/Offset.lean:94), under a name of its own.
-- Pinned Lean accepts it: lean tests/front/hand/le_offset.lean (exit 0).
theorem hand_le_offset (a k : Nat) : k ≤ a + k := by
  omega

-- The statement is Init's: the kernel finds the two theorems' types equal.
example : @hand_le_offset = @Lean.Grind.Nat.le_offset := rfl
