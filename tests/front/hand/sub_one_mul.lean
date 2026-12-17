-- The Lean text beside tests/front/hand/sub_one_mul.lf (prover batch A's fix round): Lean
-- 4.35.0's Nat.sub_one_mul (src/lean/Init/Data/Nat/Basic.lean:1189), under a name of its own,
-- with Init's names written in full (the source is inside `namespace Nat`). One spelling
-- changed, accepted by Lean: the succ alternative's rw [Nat.add_sub_cancel, add_one_mul,
-- Nat.add_sub_cancel] is written as the two-step block (rw [..]; rw [.., ..]), (t; t').
-- Pinned Lean accepts it: lean tests/front/hand/sub_one_mul.lean (exit 0).
theorem hand_sub_one_mul (n m : Nat) : (n - 1) * m = n * m - m := by
  cases n with
  | zero   => simp
  | succ n =>
    (rw [Nat.add_sub_cancel]; rw [Nat.add_one_mul, Nat.add_sub_cancel])

-- The statement is Init's: the kernel finds the two theorems' types equal.
example : @hand_sub_one_mul = @Nat.sub_one_mul := rfl
