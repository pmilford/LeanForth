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

/-! One sign with two meanings: which one groups what is behind `open ... in` is asked of the opened namespace. -/
namespace Tight

scoped infixl:70 " ⊹ " => Nat.mul

theorem one : 1 = 1 := rfl

end Tight

infixl:50 " ⊹ " => or

open scoped Tight in
theorem by_sign : ((1 + 2) ⊹ 3) = 9 := rfl

open Tight in
theorem by_name : ((1 + 2) ⊹ 3) = 9 := rfl
