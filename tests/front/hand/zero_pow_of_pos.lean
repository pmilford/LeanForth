-- The Lean text beside tests/front/hand/zero_pow_of_pos.lf (prover batch A's fix round): Lean
-- 4.35.0's Nat.zero_pow_of_pos (src/lean/Init/Data/Nat/Basic.lean:820), under a name of its
-- own, with Init's names written in full (the source is inside `namespace Nat`): cases with
-- alternatives, and a cases on 0 < 0 whose index equations close it.
-- Pinned Lean accepts it: lean tests/front/hand/zero_pow_of_pos.lean (exit 0).
theorem hand_zero_pow_of_pos (n : Nat) (h : 0 < n) : 0 ^ n = 0 := by
  cases n with
  | zero => cases h
  | succ n => simp [Nat.pow_succ]

-- The statement is Init's: the kernel finds the two theorems' types equal.
example : @hand_zero_pow_of_pos = @Nat.zero_pow_of_pos := rfl
