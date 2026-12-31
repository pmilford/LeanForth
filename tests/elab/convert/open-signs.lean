/-! Signs for all files whose helpers hold the made-up name of a variable. There are two variables r:
the sign means the second. -/
variable {α : Type} {r : α → α → Prop}
variable {r : α → α → Prop}

set_option quotPrecheck false in
infixl:50 " ≼ " => r

theorem all_of (h : ∀ x : α, x ≼ x) : ∀ x : α, x ≼ x := h

theorem both_ways (h : ∀ x y : α, x ≼ y → r y x) : ∀ x y : α, x ≼ y → r y x := h

/-! The name of an argument that is a variable's too, in a namespace. -/
def twice (α : Type) (x : α) : α × α := (x, x)

namespace Pairs

scoped notation "⟪" x "⟫" => twice (α := Nat) x

theorem of_two : ⟪2⟫ = (2, 2) := rfl

end Pairs
