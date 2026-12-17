-- The wrong twin of length_cons.lean (prover batch A's fix round): the rewrite names
-- List.reverse, none of whose equation theorems applies.
-- Pinned Lean refuses it: lean tests/front/hand/length_cons-wrong.lean (exit 1, "Failed to
-- rewrite using equation theorems for `List.reverse`").
theorem hand_length_cons_wrong {α : Type u_1} (a : α) (as : List α) :
    (a :: as).length = as.length + 1 := by
  rw [List.reverse]
