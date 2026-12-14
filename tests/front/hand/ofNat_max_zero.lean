-- The Lean text beside tests/front/hand/ofNat_max_zero.lf (plan row 9.4.8z20, batch 13): Lean
-- 4.35.0's Int.ofNat_max_zero (src/lean/Init/Data/Int/Order.lean:508), under a name of its own,
-- with Init's names written in full (the source is inside `namespace Int`). Both sides of = are
-- coerced: (n : Int) by its ascription, the right side n by binrel%'s analysis.
-- Pinned Lean accepts it: lean tests/front/hand/ofNat_max_zero.lean (exit 0).
theorem hand_ofNat_max_zero (n : Nat) : (max (n : Int) 0) = n := by
  rw [Int.max_eq_left (Int.natCast_nonneg n)]

-- The statement is Init's: the kernel finds the two theorems' types equal.
example : @hand_ofNat_max_zero = @Int.ofNat_max_zero := rfl
