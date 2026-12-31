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
