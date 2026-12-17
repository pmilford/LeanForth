-- The wrong twin of setwidth_prime_eq.lean (prover batch B): the last step, exact, is left
-- out, so the second rewrite's side goal, x.toNat < 2 ^ v, stays open.
-- Pinned Lean refuses it: lean tests/front/hand/setwidth_prime_eq-wrong.lean (exit 1,
-- "unsolved goals").
theorem hand_setWidth_prime_eq_wrong {w v : Nat} {x : BitVec w} (h : w ≤ v) :
    x.setWidth' h = x.setWidth v := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth']
  rw [Nat.mod_eq_of_lt]
