-- The wrong twin of le_offset.lean (plan row 9.4.8z20; batch O1): `exfalso` before `omega`,
-- so the goal is False and no hypothesis is a fact omega reads. Pinned Lean refuses it:
-- lean tests/front/hand/le_offset-wrong.lean (exit 1, at `omega`: "omega could not prove the
-- goal: No usable constraints found ...").
theorem hand_le_offset_wrong (a k : Nat) : k ≤ a + k := by
  exfalso
  omega
