-- The Lean text beside tests/front/hand/pred_mul.lf (prover batch A's fix round): Lean 4.35.0's
-- Nat.pred_mul (src/lean/Init/Data/Nat/Basic.lean:1184), under a name of its own, with Init's
-- names written in full (the source is inside `namespace Nat`).
-- Pinned Lean accepts it: lean tests/front/hand/pred_mul.lean (exit 0).
theorem hand_pred_mul (n m : Nat) : Nat.pred n * m = n * m - m := by
  cases n with
  | zero   => simp
  | succ n => rw [Nat.pred_succ, Nat.succ_mul, Nat.add_sub_cancel]

-- The statement is Init's: the kernel finds the two theorems' types equal.
example : @hand_pred_mul = @Nat.pred_mul := rfl
