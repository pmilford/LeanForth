-- The Lean text beside tests/front/hand/le_sub_of_add_le.lf (plan row 9.4.8z20): Lean 4.35.0's
-- Nat.le_sub_of_add_le (src/lean/Init/Data/Nat/Basic.lean:1079), under a name of its own, with
-- Init's names written in full (the source is inside `namespace Nat`). Three spellings changed,
-- each accepted by Lean (README.md says why): the tactic `match le.dest h with | ⟨d, hd⟩ => ...`
-- is `obtain ⟨d, hd⟩ := Nat.le.dest h`; `apply @le.intro _ _ d` is `apply Nat.le.intro`, its k
-- left to the last `exact`; and `have hd := e` states its type.
-- Pinned Lean accepts it: lean tests/front/hand/le_sub_of_add_le.lean (exit 0).
theorem hand_le_sub_of_add_le {a b c : Nat} (h : a + b ≤ c) : a ≤ c - b := by
  obtain ⟨d, hd⟩ := Nat.le.dest h
  apply Nat.le.intro
  have hd : a + d + b = c := by simp [← hd, Nat.add_comm, Nat.add_left_comm]
  have hd : c - b = a + d := Nat.sub_eq_of_eq_add hd.symm
  exact hd.symm

-- The statement is Init's: the kernel finds the two theorems' types equal.
example : @hand_le_sub_of_add_le = @Nat.le_sub_of_add_le := rfl
