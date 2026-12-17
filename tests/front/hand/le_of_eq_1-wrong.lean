-- The wrong twin of le_of_eq_1.lean (plan row 9.4.8z20; batch O1): `exfalso` before `omega`,
-- so the goal is False and no hypothesis is a fact omega reads. Pinned Lean refuses it:
-- lean tests/front/hand/le_of_eq_1-wrong.lean (exit 1, at `omega`: "omega could not prove the
-- goal: No usable constraints found ...").
theorem hand_le_of_eq_1_wrong (u v : Nat) : u = v → u ≤ v := by
  exfalso
  omega
