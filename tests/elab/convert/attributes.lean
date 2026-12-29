/-! Attributes with arguments. Names, numbers, texts and the attribute's own words are arguments of a word; a term or a step
is Lean text, so its command is mixed. -/
macro "noted " "(" &"with" " := " term ")" (ident)? : attr => `(attr| simp)
macro "stepped " tactic : attr => `(attr| simp)

@[deprecated Nat.add_comm (since := "2025-01-01"), simp high]
theorem one (a : Nat) : a + 0 = a := rfl

@[noted (with := .refl) one]
theorem two (a : Nat) : 0 + a = a := Nat.zero_add a

@[noted (with := 100)]
theorem three (a : Nat) : a * 1 = a := Nat.mul_one a

@[noted (with := 1 + 2)]
theorem four (a : Nat) : 1 * a = a := Nat.one_mul a

@[stepped rfl]
theorem five (a : Nat) : a * 0 = 0 := rfl

attribute [noted (with := fun x => x)] five
