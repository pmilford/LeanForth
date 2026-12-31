import Lean
open Lean Meta Elab

/-! Values that choose, and how a function is seen to end (docs/user/LF_PROGRAMS.md). -/

def nameOf (e : Expr) : Name :=
  if let .const n _ := e.getAppFn then n else if let some k := e.find? (·.isConst) then k.constName! else `none
def careful (x : MetaM Nat) : MetaM Nat :=
  try x catch e => do logInfo e.toMessageData; return 0
def careful' (x : MetaM Nat) : MetaM Nat := (try x catch _ => pure 1) >>= fun n => pure (n + 1)
unsafe def fastImpl (n : Nat) : Nat := n
def fast (n : Nat) : Nat := unsafe fastImpl n
def len : List Nat → Nat
  | [] => 0
  | _ :: l => len l + 1
termination_by structural l => l
def len' (l : List Nat) : Nat := match l with
  | [] => 0
  | _ :: l => len' l + 1
termination_by structural l
def depends (l : List Nat) : MetaM Nat := do
  match (dependent := true) l with
  | [] => return 0
  | a :: _ => return a
def outer (some : Nat) (x : Option Nat) : Nat := if let .some some := x then some else some
-- the parts of a structure by their names
structure Pt where
  px : Nat
  py : Nat
  pz : Nat := 0
def sumOf (p : Pt) : Nat :=
  let { px, py, .. } := p
  px + py
def allOf : Pt → Nat := fun { px := a, py := b, pz } => a + b + pz
def partsOf (p : Pt) (ps : List Pt) : MetaM Nat := do
  let { px, py, pz } := p
  let { env, .. } ← getThe Core.State
  let mut { px := q, .. } := p
  for { px, .. } in ps do
    q := q + px + env.constants.map₁.size
  return px + py + pz + q
-- a type behind an arrow, a field of a word that ends in a sign, universes behind @, a priority's name
def typedParts (x : MetaM Nat) (xs : List Nat) : MetaM Nat := do
  Core.checkSystem decl_name%.toString
  let (a : Nat) ← x
  let mut n := a
  for (k : Nat) in xs do n := n + k
  return n + eval_prio default + eval_prio low
def differ.{u} {α : Type u} (a b : α) : Prop := @Ne.{u+1} α a b
