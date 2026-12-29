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
example (s : Nat × Nat) : ∀ p : Nat × Nat, p = s → s.1 = p.1 := by
  intro (a, b) h
  rw [← h]
theorem defaults (n : Nat) (h : ∀ m : Nat, m = m := by exact fun _ ↦ rfl) (k : n = n := by rfl) :
    n = n ∧ n = n := ⟨h n, k⟩
example (p : Prop) (h : True → p → p ∧ True) (hp : p) : True ∧ p :=
  let ⟨a, b⟩ := h (by trivial) hp
  ⟨b, a⟩
example (p : Prop) (hp : p) : p ∧ (p ∨ False) :=
  ⟨hp, by
    refine Or.inl ?_
    exact hp
    ⟩
