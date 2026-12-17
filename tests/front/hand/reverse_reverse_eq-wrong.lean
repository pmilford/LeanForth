-- The wrong twin of reverse_reverse_eq.lean (prover batch B): the last rewrite,
-- getLsbD_eq_getElem, is left out, so x.getLsbD k = x[k] stays.
-- Pinned Lean refuses it: lean tests/front/hand/reverse_reverse_eq-wrong.lean (exit 1,
-- "unsolved goals").
theorem hand_reverse_reverse_eq_wrong {w : Nat} {x : BitVec w} :
    x.reverse.reverse = x := by
  ext k hk
  rw [BitVec.getElem_reverse, BitVec.getMsbD_reverse]
