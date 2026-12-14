-- The wrong twin of ofNat_max_zero.lean (plan row 9.4.8z20, batch 13): the rule is
-- Int.max_eq_right, whose left side max 0 ↑n the goal does not hold.
-- Pinned Lean refuses it: lean tests/front/hand/ofNat_max_zero-wrong.lean (exit 1, "Tactic
-- `rewrite` failed: Did not find an occurrence of the pattern" at 6:6).
theorem hand_ofNat_max_zero_wrong (n : Nat) : (max (n : Int) 0) = n := by
  rw [Int.max_eq_right (Int.natCast_nonneg n)]
