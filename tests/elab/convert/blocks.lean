/-! Structures, inductive types and the steps that hold others (words of 2026-12-28). -/

/-- Two of one type. -/
structure Two (α : Type) where
  /-- one -/
  one : α
  other : α := one
  deriving DecidableEq

class Named (α : Type) extends Inhabited α where
  name : α → String

instance (priority := low) : Named Nat := { default := 0, name := fun _ => "n" }

/-- A tree. -/
inductive Tree (α : Type) : Type
  /-- nothing in it -/
  | leaf : Tree α
  | node (l : Tree α) (a : α) (r : Tree α) : Tree α

inductive Light where
  | red | green
  deriving DecidableEq, Repr

inductive Even : Nat → Prop
  | zero : Even 0
  | step {n : Nat} (h : Even n) : Even (n + 2)

def Tree.size {α : Type} : Tree α → Nat
  | leaf => 0
  | node l _ r => l.size + 1 + r.size

def next (n : Nat) (by_ : Nat := 1) : Nat := n + by_

theorem matched (n : Nat) (h : n < 3) : n = 0 ∨ n = 1 ∨ n = 2 := by
  match hn : n, h with
  | 0, _ => simp
  | 1, _ | 2, _ => simp

theorem firsts (n : Nat) (h : n = 1) : 1 = n := by
  first
  | exact h
  | rw [h]
  | simp (maxSteps := 100) [h]

theorem converted (n m : Nat) (h : n + 0 = m) : m = n := by
  conv at h => lhs; rw [Nat.add_zero]
  conv => enter [2]; rw [h]

theorem either (p q r : Prop) (h : (p ∨ q) ∨ r) : r ∨ q ∨ p := by
  rcases h with (h | h) | h
  · exact .inr (.inr h)
  · exact .inr (.inl h)
  · exact .inl h

theorem pairs (x : Nat × Nat) : x = (x.1, x.2) := by
  cases x with | mk a b
  rfl

theorem both (x : Nat ⊕ Nat) : x = x := by
  cases x with
  | inl a | inr a => rfl

theorem local_ (n : Nat) : n + 0 = n := by
  let f (k : Nat) : Nat := k + 0
  have g (k : Nat) : f k = k := rfl
  generalize hm : n + 0 = m
  simp (disch := assumption) only [← hm, Nat.add_zero, ↓reduceIte]

theorem lines (n : Nat) : n + 0 = n :=
  have h : n = n := by rfl
  have h2 : n + 0 = n := by
    simp
  show n + 0 = n from h2

theorem again (n : Nat) : n + 0 = n ∧ n = n := by
  constructor
  repeat' simp

theorem depth (f g : Nat → Nat → Nat) (h : ∀ x, f x = g x) : f = g := by
  ext x : 1
  with_reducible exact h x
