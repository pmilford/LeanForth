-- The Lean text beside tests/front/hand/add_lt_of_lt_sub.lf (plan row 9.4.8z20): Lean 4.35.0's
-- Nat.add_lt_of_lt_sub (src/lean/Init/Data/Nat/Basic.lean:1087), under a name of its own, with
-- Init's names written in full (the source is inside `namespace Nat`). Three spellings changed,
-- each accepted by Lean (README.md says why): `show c < b → False` added before `intro hgt`;
-- `apply Nat.not_lt_zero a` is `apply Nat.not_lt_zero`, its n left to `exact h`; and
-- `rw [..] at h` is `rewrite [..] at h`.
-- Pinned Lean accepts it: lean tests/front/hand/add_lt_of_lt_sub.lean (exit 0).
theorem hand_add_lt_of_lt_sub {a b c : Nat} (h : a < c - b) : a + b < c := by
  have hle : b ≤ c := by
    apply Nat.ge_of_not_lt
    show c < b → False
    intro hgt
    apply Nat.not_lt_zero
    rewrite [Nat.sub_eq_zero_of_le (Nat.le_of_lt hgt)] at h
    exact h
  have : a.succ + b ≤ c := Nat.add_le_of_le_sub hle h
  simp [Nat.succ_add] at this
  exact this

-- The statement is Init's: the kernel finds the two theorems' types equal.
example : @hand_add_lt_of_lt_sub = @Nat.add_lt_of_lt_sub := rfl
