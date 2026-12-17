-- The wrong twin of countp_replicate.lean: the statement claims every element counts: the case p a = false leaves 0 = n.
universe u_1
theorem hand_countp_replicate_wrong {α : Type u_1} {p : α → Bool} {a : α} {n : Nat} :
    List.countP p (List.replicate n a) = n := by
  simp only [List.countP_eq_length_filter, List.filter_replicate]
  split <;> simp
