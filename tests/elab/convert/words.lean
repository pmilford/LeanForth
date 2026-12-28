/-! What stands in words: headers, terms, variables, notations. -/
universe u v
namespace Box
open Nat List

variable {α : Type u} (f : α → α)

/-- A doc. -/
@[simp] protected theorem pos (n : Nat) (h : 0 < n) : 0 < n + n := by
  -- inside
  omega
theorem two (a b : Nat) : (a + b) * 2 = a * 2 + b * 2 := Nat.add_mul a b 2 -- behind
def twice (x : α) : α := f (f x)
def inj {β : Type} (g : β → β) : Prop := @Function.Injective β β g

-- Variables that a word closes.
theorem all : ∀ x : Nat, ∃ y, x < y := fun x => ⟨x + 1, Nat.lt_succ_self x⟩
theorem below (x : Nat) (s : List Nat) : (∀ y ∈ s, y ≤ x) → ∀ (a b : Nat) {c : Nat}, a = b ∨ True := fun _ _ _ _ ↦ .inr trivial
theorem apart2 : Nat → Nat → True := fun _ => fun _ => trivial
def Sub (p : Nat → Prop) := {x // p x} × {x : Nat // x = 1}
def dep : (a : Nat) → {b : Nat} → Fin (a + b + 1) := fun a b => ⟨a, by omega⟩

/- Signs and notations. -/
section signs
  notation "‖" x "‖" => Int.natAbs x
  postfix:max "‡" => Nat.succ
  theorem norm (x : Int) (y : Nat) (h : ‖x‖ = 0) : ‖x + -x‖ + y‡ = ((y‡)) ∧ ‖x‖ = 0 :=
    ⟨by simp [Int.add_right_neg], h⟩
  def cond (c : Nat) [Decidable (c = 1)] : Nat := (if c = 1 then 1 else c + 1) * 2
  def cast (g : Nat → Fin 3) (x : Nat) : Int := ↑(g x) + (-3) * -1
end signs
example : ([1, 2] : List Nat) = 1 :: [2] := rfl
instance : Inhabited Nat := ⟨0⟩
theorem named (x y : Nat) (h : x = y) : x + 0 = y + 0 := congrArg (f := fun z => z + 0) h

-- By cases, a function of an open place, and an attribute with arguments.
def cases : Nat → Nat
  | 0 => 1
  | n + 1 => n
theorem dots (x y : Nat) (h : x = y) : x + 0 = y + 0 := congrArg (· + 0) h
attribute [local simp] two
end Box
