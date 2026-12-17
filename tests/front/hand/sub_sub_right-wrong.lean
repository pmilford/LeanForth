-- The wrong twin of sub_sub_right.lean (plan row 9.4.8z20; batch O1): `exfalso` before `omega`,
-- and h cleared, so the goal is False and no hypothesis is a fact omega reads. Pinned Lean refuses it:
-- lean tests/front/hand/sub_sub_right-wrong.lean (exit 1, at `omega`: "omega could not prove the
-- goal: No usable constraints found ...").
theorem hand_sub_sub_right_wrong (a : Nat) {b c : Nat} (h : c ≤ b) : a - (b - c) = a + c - b := by
  exfalso
  clear h
  omega
