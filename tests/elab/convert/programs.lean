import Lean
open Lean

/-! Data for a program, and commands that define grammar (docs/design/LEANFORTH_PROGRAMS.md, branch A). -/

/-- Texts keep their blanks, their escapes and their lines. -/
def texts := ["a  b", "", "\"q\"", "one \
  two
  three", "] end texts"]
def characters := ('c', ' ', '\n', '\'', '"')
def names := (`a.b, ``Nat.add, `texts)
def numbers := #[1, 2 + 1, Nat.succ 3]
def none' : Array Nat := #[]
def raw : Nat := Nat.succ (nat_lit 3) ^ nat_lit 1
def face := Char.ofNat 0x1F600
theorem raw_eq : raw = 4 := rfl

/-- What Mathlib's Q( ) and q( ) look like; here they are the value itself. -/
syntax "Q(" term Parser.Term.optType ")" : term
syntax "q(" term Parser.Term.optType ")" : term
macro_rules
  | `(Q($t)) => `($t)
  | `(q($t)) => `($t)
  | `(q($t : $T)) => `(($t : $T))
def quoted (n : Q(Nat)) : Q(Nat) := q(n + 1) + q((n : Nat)) * q(2 : Nat)

/-- A step with a part that can be missing. -/
syntax (name := settle) "settle_it" (" with " ident)? "!"? : tactic
macro_rules
  | `(tactic| settle_it) => `(tactic| rfl)
theorem by_settling : 2 + 2 = 4 := by settle_it
@[inherit_doc settle] syntax "settle_all" : tactic
local syntax:65 (priority := low) term:66 " <+> " term:65 : term
syntax pair := ident ", " ident
syntax "pairs " sepBy1(pair, " | ", " | ", allowTrailingSep) : command
declare_syntax_cat shape
declare_syntax_cat shape2 (behavior := both)
syntax "round" num : shape

opaque hidden (n : Nat) : Nat
/-- With a value. -/
opaque hidden2 : Nat := 3
deriving instance Repr for Except
#check hidden

namespace Shapes
def twice (n : Nat) : Nat := n + n
theorem twice_eq (n : Nat) (h : n = n) : twice n = n + n := rfl
end Shapes
def firstOr (d : Nat) : List Nat → Nat × List Nat
  | [] => (d, [])
  | whole@(a :: _) => (a, whole)

open Shapes in
theorem four : twice 2 = 4 := twice_eq 2 rfl
open Shapes in open Nat in
theorem five : succ (twice 2) = 5 := rfl
open Shapes hiding twice_eq in
theorem six : twice 3 = 6 := rfl
open Shapes (twice) in
theorem eight : twice 4 = 8 := rfl
def actions := StateRefT (Array Nat) MetaM Unit
def here := decl_name%
def after (twice : Nat) : Nat := Shapes.twice twice
