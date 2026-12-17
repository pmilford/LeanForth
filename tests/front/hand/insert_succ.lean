-- The Lean text beside tests/front/hand/insert_succ.lf (prover batch C): Lean 4.35.0's
-- List.getElem?_insert_succ (src/lean/Init/Data/List/Lemmas.lean:3588), under a name of its own, with Init's names written in full.
-- Pinned Lean accepts it: lean tests/front/hand/insert_succ.lean (exit 0).
universe u_1
theorem hand_insert_succ {α : Type u_1} [inst : BEq α] [inst_1 : LawfulBEq α] {l : List α} {a : α} {i : Nat} :
    (List.insert a l)[i+1]? = if a ∈ l then l[i+1]? else l[i]? := by
  simp only [List.insert_eq]
  split <;> simp

-- The statement is Init's: the kernel finds the two theorems' types equal.
example : @hand_insert_succ = @List.getElem?_insert_succ := rfl
