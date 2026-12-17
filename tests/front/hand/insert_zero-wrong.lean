-- The wrong twin of insert_zero.lean: the two branches of the statement swapped.
universe u_1
theorem hand_insert_zero_wrong {α : Type u_1} [inst : BEq α] [inst_1 : LawfulBEq α] {l : List α} {a : α} :
    (List.insert a l)[0]? = if a ∈ l then some a else l[0]? := by
  simp only [List.insert_eq]
  split <;> simp
