/-- Twice a number. -/
def double (n : Nat) : Nat := n + n

def swap (α : Type) (β : Type) (p : α × β) : β × α := Prod.mk (Prod.snd p) (Prod.fst p)

/-! Statements, and proofs by names alone. -/

theorem double_pos (a : Nat) (h : 0 < a) : 0 < double a := Nat.lt_of_lt_of_le h (Nat.le_add_left a a)

theorem apart (a b c : Nat) : (a + b) * c = a * c + b * c := Nat.right_distrib a b c

theorem right_first (a b c : Nat) : a + (b + c) = a + b + c := Eq.symm (Nat.add_assoc a b c)

theorem implies (p q : Prop) (f : p → q) : (q → p) → (p ↔ q) := Iff.intro f

theorem nested (p q r : Prop) : (p → q) → r → p → q := by
  intro h _
  exact h

theorem powers (a b : Nat) : (a ^ b) ^ 2 = a ^ (b * 2) := Eq.symm (Nat.pow_mul a b 2)

theorem pairs (p q : Prop) (h : p ∧ q ∨ q ∧ p) : q ∧ p :=
  Or.elim h And.symm id

theorem moved (x y : Nat) (h : x + y = 0) : y + x = 0 := Nat.add_comm x y ▸ h

theorem lists (l : List Nat) : (1 :: 2 :: l).length = l.length + 2 := rfl

theorem untyped (x y) : x + y = Nat.add x y := rfl

namespace Deep

def base : Nat := 3

theorem own (n : Nat) : n + base = base + n := Nat.add_comm n base

end Deep

theorem outside : Deep.base = 3 := Eq.refl Deep.base

theorem again (n : Nat) (h : n = double n) : double n = n := h.symm
