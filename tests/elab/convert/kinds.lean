import Init.Data.List.Basic
-- Every kind of command that a file of Mathlib is made of goes into a LeanForth text and back.
/-! # A comment on the module, with `]lean` spoken of nowhere -/

/- a plain comment /- with one inside -/ -/
universe u v
set_option autoImplicit false
open Nat (succ_le_of_lt) in
/-- Documentation, "with a string's sign and -- a dash. -/
@[simp] theorem Kinds.double_pos {n : Nat} (h : 0 < n) : 0 < n + n := by   -- a comment inside
  have two : 0 < n := h
  · calc 0 < n := h
      _ ≤ n + n := Nat.le_add_left n n
namespace Kinds
section
variable {α : Type u} [DecidableEq α] (xs : List α)
  /-- A command that is not at the left edge. -/
  def shifted (x : α) : Bool :=
    match xs with
    | [] => false
    | y :: _ => if x = y then true else false
end
inductive Tree (β : Type v) where
  | leaf : Tree β
  | node (l : Tree β) (x : β) (r : Tree β) : Tree β
structure Pair where
  one : Nat := 1   -- its default
  two : Nat
deriving Repr, DecidableEq
class Marked (β : Type v) where mark : β
instance : Marked Nat := ⟨7⟩
mutual
def even : Nat → Bool | 0 => true | n + 1 => odd n
def odd : Nat → Bool | 0 => false | n + 1 => even n
end
notation:65 a " +++ " b => Nat.add a (Nat.succ b)
macro "seven" : term => `(7)
theorem six : (3 +++ 2) = 6 := rfl
example : seven = 7 := rfl   -- hygiene: its made-up names hold a hash of the command's text
abbrev «odd name» := "\\ -- /- lean[" ++ s!"{1 + 1}"
attribute [local simp] six in
theorem use_six : (3 +++ 2) = 6 ∧ True := by simp
end Kinds
#check Kinds.six
--last
