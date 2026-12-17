-- The Lean text beside tests/front/hand/insert_zero.lf (prover batch C): Lean 4.35.0's
-- List.getElem?_insert_zero (src/lean/Init/Data/List/Lemmas.lean:3583), under a name of its own, with Init's names written in full.
-- Pinned Lean accepts it: lean tests/front/hand/insert_zero.lean (exit 0).
universe u_1
theorem hand_insert_zero {α : Type u_1} [inst : BEq α] [inst_1 : LawfulBEq α] {l : List α} {a : α} :
    (List.insert a l)[0]? = if a ∈ l then l[0]? else some a := by
  simp only [List.insert_eq]
  split <;> simp

-- The statement is Init's: the kernel finds the two theorems' types equal.
example : @hand_insert_zero = @List.getElem?_insert_zero := rfl
