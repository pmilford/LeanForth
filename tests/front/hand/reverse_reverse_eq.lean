-- The Lean text beside tests/front/hand/reverse_reverse_eq.lf (prover batch B): Lean 4.35.0's
-- BitVec.reverse_reverse_eq (src/lean/Init/Data/BitVec/Lemmas.lean:6228), under a name of its
-- own, with Init's names written in full (the source is inside `namespace BitVec`) and its
-- auto-bound w written as Lean elaborates it, {w : Nat}.
-- Pinned Lean accepts it: lean tests/front/hand/reverse_reverse_eq.lean (exit 0).
theorem hand_reverse_reverse_eq {w : Nat} {x : BitVec w} :
    x.reverse.reverse = x := by
  ext k hk
  rw [BitVec.getElem_reverse, BitVec.getMsbD_reverse, BitVec.getLsbD_eq_getElem]

-- The statement is Init's: the kernel finds the two theorems' types equal.
example : @hand_reverse_reverse_eq = @BitVec.reverse_reverse_eq := rfl
