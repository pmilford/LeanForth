theorem t1 (a b : Nat) (h : a = b) : b = a := by
  symm at h
  exact h

theorem t2 (p q : Prop) (h : p ∧ q) : q ∧ p := by
  obtain ⟨hp, hq⟩ := h
  constructor
  · exact hq
  · -- the other
    have h2 : p := hp
    exact h2

theorem t3 (n : Nat) : 0 + n = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← Nat.add_assoc, ih]

theorem t4 (p q : Prop) (h : p ∨ q) : q ∨ p := by
  rcases h with (h | h); exact Or.inr h
  exact .inl h

theorem t5 (a b c : Nat) (h : a = b) (h' : b = c) : a = c ∧ True := by
  have h3 : a = c := by
    calc a = b := h
      _ = c := by rw [h']
  refine ⟨?_, by simp⟩
  first
    | exact h3
    | simp
example : ∀ x : Nat, x = x ∧ (x = 0 ∨ True) := by
  intro x
  constructor <;> simp only [or_true, *]

example (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  cases (⟨hp, hq⟩ : p ∧ q) with
  | intro a b =>
    simp [a]
    assumption
example (p : Prop) : ¬¬ p → p := by
  intro h
  by_cases hp : p
  · exact hp
  · exact absurd hp h
example (p q r : Prop) (h : p → q) (hr : q → r) (hp : p) : r := by
  apply_rules [h, hr]
example (p q r : Prop) (h : p → q) (hp : p) (hr : r) : q := by
  solve_by_elim only [*, id h, -hr]
