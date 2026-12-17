-- The Lean text beside tests/front/hand/length_set.lf (prover batch A's fix round): Lean
-- 4.35.0's List.length_set (src/lean/Init/Data/List/Basic.lean:94), under a name of its own,
-- with Init's names written in full (the source is inside `namespace List`): induction
-- generalizing i, a cases with alternatives in its step. Lean's source leaves α to an
-- auto-bound implicit; it is written here as Lean elaborates it: {α : Type u_1}.
-- Pinned Lean accepts it: lean tests/front/hand/length_set.lean (exit 0).
theorem hand_length_set {α : Type u_1} {as : List α} {i : Nat} {a : α} :
    (as.set i a).length = as.length := by
  induction as generalizing i with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => simp [List.set, ih]

-- The statement is Init's: the kernel finds the two theorems' types equal.
example : @hand_length_set = @List.length_set := rfl
