/-! A sign of this file only, whose meaning is a variable: Lean's helper for it holds the variable's
made-up name as data. -/
variable {α : Type} {r : α → α → Prop}

local infixl:50 " ≼ " => r

theorem all_of (h : ∀ x : α, x ≼ x) : ∀ x, r x x := h
