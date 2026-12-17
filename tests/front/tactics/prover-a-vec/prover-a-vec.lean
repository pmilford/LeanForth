-- The Lean twins of tests/front/tactics/prover-a-vec/*.lf (prover batch A: cases on an
-- indexed family's constructors): the families of tests/reference/prover-vec.lean (the
-- source of tests/front/vec-slice.ndjson), restated here, then each theorem's type and value
-- as S-expressions (batch-b.lean's printer), which tactic_check.py compares with LeanForth's
-- and keeps in prover-a-vec.golden.
import Lean
open Lean Meta
set_option linter.unusedVariables false

universe u
inductive Vec (α : Type u) : Nat → Type u where
  | nil : Vec α 0
  | cons {n : Nat} : α → Vec α n → Vec α (n + 1)
inductive Tri : (n : Nat) → Vec Nat n → Type where
  | mk {n : Nat} (v : Vec Nat n) (x z : Nat) : Tri (n + 1) (Vec.cons x v)

theorem vc_head {α : Type} {n : Nat} (a b : α) (v w : Vec α n)
    (h : Vec.cons a v = Vec.cons b w) : a = b := by
  cases h
  rfl
theorem tri_mk {n : Nat} (v : Vec Nat n) (x y z : Nat) (h : Tri.mk v x y = Tri.mk v x z) :
    y = z := by
  cases h
  rfl

def pl (l : Level) : String := match l.toNat with
  | some n => toString n
  | none => "?l"

partial def sx : Expr → MetaM String
  | .bvar i => return s!"#{i}"
  | .const n us => return n.toString ++ ".{" ++ String.intercalate "," (us.map pl) ++ "}"
  | .app f a => return s!"(app {← sx f} {← sx a})"
  | .lam _ t b _ => return s!"(lam {← sx t} {← sx b})"
  | .forallE _ t b _ => return s!"(pi {← sx t} {← sx b})"
  | .letE _ t v b nd => return s!"({if nd then "let-nd" else "let"} {← sx t} {← sx v} {← sx b})"
  | .sort l => return "Sort " ++ pl l
  | .lit (.natVal n) => return toString n
  | .mdata _ e => sx e
  | e => return s!"?? {e}"

def dump (n : Name) : MetaM Unit := do
  let some (.thmInfo i) := (← getEnv).find? n | IO.println s!"{n} ??"
  IO.println s!"{n} type {← sx i.type}"
  IO.println s!"{n} value {← sx i.value}"

#eval do
  for n in [``vc_head, ``tri_mk] do
    dump n
