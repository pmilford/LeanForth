-- The Lean text beside tests/front/hand/length_cons.lf (prover batch A's fix round): the
-- statement of Lean 4.35.0's List.length_cons (src/lean/Init/Data/List/Basic.lean), whose own
-- proof is rfl, proved by a rewrite with List.length's equation theorems (rw with a
-- definition's name: Lean tries length.eq_1, then length.eq_2, which applies), then rw's rfl.
-- Lean's auto-bound α is written as Lean elaborates it: {α : Type u_1}.
-- Pinned Lean accepts it: lean tests/front/hand/length_cons.lean (exit 0).
theorem hand_length_cons {α : Type u_1} (a : α) (as : List α) :
    (a :: as).length = as.length + 1 := by
  rw [List.length]

-- The statement is Init's: the kernel finds the two theorems' types equal.
example : @hand_length_cons = @List.length_cons := rfl
