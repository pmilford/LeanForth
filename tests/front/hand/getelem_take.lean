-- The Lean text beside tests/front/hand/getelem_take.lf (prover batch C): Lean 4.35.0's
-- List.getElem?_take (src/lean/Init/Data/List/Nat/TakeDrop.lean:68), under a name of its own, with Init's names written in full.
-- Pinned Lean accepts it: lean tests/front/hand/getelem_take.lean (exit 0).
universe u_1
theorem hand_getelem_take {α : Type u_1} {l : List α} {i j : Nat} :
    (l.take i)[j]? = if j < i then l[j]? else none := by
  split
  next h => exact List.getElem?_take_of_lt h
  next h => exact List.getElem?_take_eq_none (Nat.le_of_not_lt h)

-- The statement is Init's: the kernel finds the two theorems' types equal.
example : @hand_getelem_take = @List.getElem?_take := rfl
