-- The wrong twin of length_set.lean (prover batch A's fix round): the nil case is closed by a
-- cases on i, which leaves both of its goals open.
-- Pinned Lean refuses it: lean tests/front/hand/length_set-wrong.lean (exit 1, "unsolved
-- goals").
theorem hand_length_set_wrong {α : Type u_1} {as : List α} {i : Nat} {a : α} :
    (as.set i a).length = as.length := by
  induction as generalizing i with
  | nil => cases i
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => simp [List.set, ih]
