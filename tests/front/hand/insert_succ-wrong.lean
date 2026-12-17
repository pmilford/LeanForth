-- The wrong twin of insert_succ.lean: the two branches of the statement swapped.
universe u_1
theorem hand_insert_succ_wrong {α : Type u_1} [inst : BEq α] [inst_1 : LawfulBEq α] {l : List α} {a : α} {i : Nat} :
    (List.insert a l)[i+1]? = if a ∈ l then l[i]? else l[i+1]? := by
  simp only [List.insert_eq]
  split <;> simp
