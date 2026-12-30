import Init.Data.Nat.Basic
import Init.Grind
/-! Spellings that Mathlib's Order folder asked for: Lean text had stood there before. -/
namespace Spellings
class Marked (α : Type) where
  mark : α
structure Walk (α : Type) where
  first : α
  (last : α)
  {middle : α}
  [marked : Marked α]
  steps (n : Nat) : Nat := n
  /-- In brackets, and with a value where none is given. -/
  (long wide : Nat := 3)
  same : first = last
  (none : wide = wide := by rfl)
  kept : steps long = steps long := by simp
class Small (α : Type) where
  (zero one : α)
  apart : zero = zero

/-! `@fun`. -/
def total : Nat → Nat → Nat := @fun a b => a + b
def own : ∀ {α : Type}, α → α := @fun α (a : α) => a
def twice : Nat → Nat → Nat := @fun a => @fun b => a + b
def mixed : Nat → Nat → Nat := @fun a => fun b => a + b

/-! Rules of `grind`, and its patterns. -/
def f (n : Nat) : Nat := n + 1
def le (a b : Nat) : Prop := a ≤ b
theorem f_eq (n : Nat) : f n = n + 1 := rfl
theorem f_pos (n : Nat) (h : 0 < n) : 0 < f n := Nat.succ_pos n
theorem le_trans {a b c : Nat} (h : le a b) (h' : le b c) : le a c := Nat.le_trans h h'
grind_pattern le_trans => le a b, le b c
example (a b c d : Nat) (h : le a b) (h' : le b c) (h'' : le c d) : le a d := by grind
example (a : Nat) : f (f a) = a + 2 := by grind [= f_eq]
example (a : Nat) (h : 0 < a) : 0 < f a := by grind only [→ f_pos, f_eq]
example (a : Nat) : f a = a + 1 := by grind [f]
section
local grind_pattern f_pos =>
  f n
example (a : Nat) (h : 0 < a) : 0 < f a := by grind
end

/-! `if` as a step. -/
theorem halves (p q : Prop) [Decidable p] (hq : p → q) (hr : ¬ p → q) : q := by
  if h : p then
    have h' := hq h
    exact h'
  else exact hr h
theorem halves' (p : Prop) [Decidable p] : p ∨ ¬ p := by
  if p then
    refine Or.inl ?_
    assumption
  else
    if _ : p then exact Or.inl (by assumption) else exact Or.inr (by assumption)

/-! Patterns with all arguments, a field alone, and the rest of a structure. -/
theorem taken (p q : Prop) (h : p ∧ q) : q ∧ p := by
  rcases h with @⟨hp, hq⟩
  exact ⟨hq, hp⟩
structure Two where
  one : Nat
  two : Nat := 2
def one := 1
def pair : Two where
  one
def pair' : Two where
  two := 3
  one
theorem of_two (t : Two) (h : t = { one := 1, .. }) : t.one = 1 := by
  rcases h with rfl
  rfl

/-! Commands in Lean's order. -/
deprecated_module "It has moved." (since := "2026-05-28")
/-- As `Nat.le`. -/
recommended_spelling "le" for "≤" in [Spellings.le, f]
recommended_spelling "f" for "f" in [f]
macro "to_dual_insert_cast" n:ident " := " v:term : command => `(theorem $n : 1 = 1 := $v)
macro "to_dual_for" n:ident " := " v:term : command => `(theorem $n : 2 = 2 := $v)
macro "to_dual_name_hint" (ident ident),* : command => `(example : True := trivial)
syntax "extend_docs" ident (colGt &"before " str)? (colGt &"after " str)? : command
macro_rules | `(extend_docs $_ $[before $_]? $[after $_]?) => `(example : True := trivial)
to_dual_insert_cast cast_one := Eq.refl 1
to_dual_for for_two :=
  (fun (n : Nat) => Eq.refl n) 2
to_dual_name_hint Top Bot, Max Min
to_dual_name_hint Le Ge
extend_docs Two before "Two numbers."
extend_docs Two before "Now" after "Then"

/-! A pair in a set, with its type. -/
def Within (α : Type) : Type := α → Prop
macro (name := macroPattSetBuilder) (priority := low - 1)
  "{" pat:term " : " t:term " | " p:term "}" : term =>
  `((fun x : $t => match x with | $pat => $p : Within $t))
def below : Within (Nat × Nat) := {(a, b) : Nat × Nat | a < b}
theorem below_one : below (0, 1) := Nat.zero_lt_one
end Spellings
