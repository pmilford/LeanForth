-- The wrong twin of getelem_take.lean: the two cases' proofs swapped: the first gets h : j < i, which Nat.le_of_not_lt does not take.
universe u_1
theorem hand_getelem_take_wrong {α : Type u_1} {l : List α} {i j : Nat} :
    (l.take i)[j]? = if j < i then l[j]? else none := by
  split
  next h => exact List.getElem?_take_eq_none (Nat.le_of_not_lt h)
  next h => exact List.getElem?_take_of_lt h
