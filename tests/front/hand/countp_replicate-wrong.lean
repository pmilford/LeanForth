-- The wrong twin of countp_replicate.lean: the statement's two branches swapped: the case p a = true leaves n = 0.
universe u_1
theorem hand_countp_replicate_wrong {α : Type u_1} {p : α → Bool} {a : α} {n : Nat} :
    List.countP p (List.replicate n a) = if p a = true then 0 else n := by
  simp only [List.countP_eq_length_filter, List.filter_replicate]
  split <;> simp
