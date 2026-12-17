-- The Lean text beside tests/front/hand/countp_replicate.lf (prover batch C): Lean 4.35.0's
-- List.countP_replicate (src/lean/Init/Data/List/Count.lean:124), under a name of its own, with Init's names written in full.
-- Pinned Lean accepts it: lean tests/front/hand/countp_replicate.lean (exit 0).
universe u_1
theorem hand_countp_replicate {α : Type u_1} {p : α → Bool} {a : α} {n : Nat} :
    List.countP p (List.replicate n a) = if p a = true then n else 0 := by
  simp only [List.countP_eq_length_filter, List.filter_replicate]
  split <;> simp

-- The statement is Init's: the kernel finds the two theorems' types equal.
example : @hand_countp_replicate = @List.countP_replicate := rfl
