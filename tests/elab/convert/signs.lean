/-! Commands that define a sign, and what came with them. Lean's own library alone. -/

/-- Twice the sum. -/
local notation:max "⟪" x ", " y "⟫" => (x + y) * 2
theorem doubled : ⟪1, 2⟫ = 6 := rfl

namespace Signs
@[inherit_doc] infixl:65 " ⊹ " => Nat.add
scoped prefix:max "√√" => Nat.succ
theorem joined (n : Nat) : √√n ⊹ 3 = Nat.succ n + 3 := rfl
end Signs

section
-- a sign that looks as a name does, up to the section's end
local notation "const" => Nat.succ
theorem const_one : const 1 = 2 := rfl
end
def const (n : Nat) := n
theorem const_two : const 2 = 2 := rfl
section
local notation "const" => Nat.pred   -- the second one, Lean's termConst_1
theorem const_three : const 3 = 2 := rfl
end

local postfix:max "!" => fun n : Nat => n + 1
theorem apart (n : Nat) : n ! = n + 1 := rfl

universe w
structure Pair.{u, v} (α : Type u) (β : Type v) where
  /-- the first -/
  fst : α
  protected snd : β
theorem mk_fst.{u, v} {α : Type u} {β : Type v} (a : α) (b : β) : (Pair.mk.{u, v} a b).fst = a := rfl

def halves (n : Nat) : Nat := if n < 2 then 0 else halves (n / 2) + 1
termination_by n
decreasing_by
  -- n is not below 2 here
  omega

def ack : Nat → Nat → Nat
  | 0, n => n + 1
  | m + 1, 0 => ack m 1
  | m + 1, n + 1 => ack m (ack (m + 1) n)
termination_by m n => (m, n)

open Nat renaming add_comm → plus_comm
open Nat hiding add_comm mul_comm
export Nat (succ_le_of_lt)

theorem typeless : ∃ (k : _), k = 2 := ⟨2, rfl⟩
def swap : Nat × Nat → Nat × Nat := fun (a, b) => (b, a)
theorem steps (p : Prop) (h : p) : p := show p by exact h
theorem steps_from (p : Prop) (h : p) : p := show p from by exact h
theorem twice (f : (1 = 1) → 1 = 1) : 1 = 1 := f ((by rfl))
theorem named (α : Type) (a : α) : (Eq.refl (a := a)).symm = Eq.symm (Eq.refl (a := a)) := rfl
theorem universes_field.{u} (α : Type u) (a b : α) (h : Eq.{u + 1} a b) : b = a := h.symm
def always : Unit → Nat := fun () => 1
theorem piped (p q : Prop) (h : p ∧ q → q) (k : p ∧ q) : q := id <| h <| k |> id
theorem had (n : Nat) (h : n = 1) : n = 1 := by
  have : n = 1 :=
    have : 1 = n := h.symm
    this.symm
  exact this

structure Marked.{u, v} (α : Type u) (β : Type v) : Type max u v where
  -- the way to make one
  mark ::
  one : α
  two : β
def chosen (b : Bool) : Nat := bif b then 1 else 2
theorem by_type (n : Nat) (h : n = 1) : n = 1 := by exact (h :)
theorem taken_alone (p q : Prop) (h : p ∧ q) : p := by
  rcases h
  assumption
theorem extended (f g : Nat → Nat → Nat) (h : ∀ a, f a = g a) : f = g := by
  ext a : 1
  exact h a
theorem extended_all (f g : Nat → Nat) (h : ∀ a, f a = g a) : f = g := by
  ext : 1
  exact h _
theorem asked (f : Nat → Nat) (h : ∀ n, n = n → f n = 0) : f 1 = 0 ∧ f 2 = 0 := by
  constructor
  · simp (disch := rfl) [h]
  · simp (discharger := rfl) [h]
class Pointed (α : Type) where
  point : α
  same : point = point
instance pointed : Pointed Nat where
  point := 3
  same := private by rfl
instance : Pointed Bool where
  point := true
  same := private (rfl)
theorem left_open (n : Nat) (h : n = n) : n = n := by
  replace h (m : Nat) : m = m := by rfl
  cases n with
  | zero => ?_
  | succ m => rfl
  exact h _
def types.{u, v} : List (Type (max (u + 1) (v + 1))) := [Type u × Type v]
def second : Type 1 := Type
theorem chain (a b c : Nat) (h : a = b) (k : b = c) : a = c := by
  calc a
    _ = b := h
    _ = c := k

-- a sign directly behind a value, by its pattern
def shifted (X : Nat) (n : Int) : Nat := X + n.natAbs
notation X "⟦" n "⟧" => shifted X n
notation f "⟦" n "⟧'" => shifted f (n + 1)
theorem shifts (K : Nat) (n : Int) : (K + 1)⟦n⟧ + K⟦(1 : Int)⟧' = (K + 1)⟦n⟧ + K⟦(1 : Int)⟧' := rfl

-- still Lean: an own word for steps, two theorems at once (and `open … renaming` above)
macro "done_by " t:term : tactic => `(tactic| exact $t)
mutual
theorem even_one : True := trivial
theorem even_two : True := trivial
end
