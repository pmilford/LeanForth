-- The wrong twin of eq_of_le_of_le.lean (plan row 9.4.8z20; batch O1): `exfalso` before `omega`,
-- so the goal is False and no hypothesis is a fact omega reads. Pinned Lean refuses it:
-- lean tests/front/hand/eq_of_le_of_le-wrong.lean (exit 1, at `omega`: "omega could not prove the
-- goal: No usable constraints found ...").
theorem hand_eq_of_le_of_le_wrong (u v : Nat) : u ≤ v → v ≤ u → u = v := by
  exfalso
  omega
