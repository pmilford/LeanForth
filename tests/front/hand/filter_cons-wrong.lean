-- The wrong twin of filter_cons.lean: simp without the hypothesis split made, so neither case's if-then-else is decided.
universe u_1
theorem hand_filter_cons_wrong {α : Type u_1} {x : α} {xs : List α} {p : α → Bool} :
    List.filter p (x :: xs) = if p x = true then x :: List.filter p xs else List.filter p xs := by
  split <;> simp
