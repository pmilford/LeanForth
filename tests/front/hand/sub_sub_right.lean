-- The Lean text beside tests/front/hand/sub_sub_right.lf (plan row 9.4.8z20; batch O1): Lean
-- 4.35.0's Nat.sub_sub_right (src/lean/Init/GrindInstances/Ring/Fin.lean:67), under a name of its own.
-- Pinned Lean accepts it: lean tests/front/hand/sub_sub_right.lean (exit 0).
theorem hand_sub_sub_right (a : Nat) {b c : Nat} (h : c ≤ b) : a - (b - c) = a + c - b := by
  omega

-- The statement is Init's: the kernel finds the two theorems' types equal.
example : @hand_sub_sub_right = @Nat.sub_sub_right := rfl
