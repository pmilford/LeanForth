-- The Lean text beside tests/front/hand/filter_cons.lf (prover batch C): Lean 4.35.0's
-- List.filter_cons (src/lean/Init/Data/List/Lemmas.lean:1267), under a name of its own, with Init's names written in full.
-- Pinned Lean accepts it: lean tests/front/hand/filter_cons.lean (exit 0).
universe u_1
theorem hand_filter_cons {α : Type u_1} {x : α} {xs : List α} {p : α → Bool} :
    List.filter p (x :: xs) = if p x = true then x :: List.filter p xs else List.filter p xs := by
  split <;> simp [*]

-- The statement is Init's: the kernel finds the two theorems' types equal.
example : @hand_filter_cons = @List.filter_cons := rfl
