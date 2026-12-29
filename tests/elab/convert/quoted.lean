/-! A sign of this file only, whose meaning is a variable: Lean's helper for it holds the variable's
made-up name as data. There are two variables r: the sign means the second. -/
variable {α : Type} {r : α → α → Prop}
variable {r : α → α → Prop}

local infixl:50 " ≼ " => r

theorem all_of (h : ∀ x : α, x ≼ x) : ∀ x : α, x ≼ x := h

theorem both_ways (h : ∀ x y : α, x ≼ y → r y x) : ∀ x y : α, x ≼ y → r y x := h

/-! Names like that in a value and in a statement: there each number counts. -/
def which : Lean.Name := Lean.Name.mkNum (Lean.Name.mkStr Lean.Name.anonymous "_hyg") 1

theorem named : ∃ n : Lean.Name, n = Lean.Name.mkNum (Lean.Name.mkStr Lean.Name.anonymous "_hyg") 1 := ⟨_, rfl⟩
