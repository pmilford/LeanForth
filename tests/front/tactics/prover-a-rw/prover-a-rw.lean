-- The Lean twins of tests/front/tactics/prover-a-rw/*.lf (prover batch A: rw with a
-- definition's equation theorems): each theorem's type and value as S-expressions
-- (batch-b.lean's printer), compared by tactic_check.py and kept in prover-a-rw.golden.
import Lean
open Lean Meta
set_option linter.unusedVariables false

theorem rw_one (a : Nat) : Nat.pow a Nat.zero = Nat.succ Nat.zero := by
  rw [Nat.pow]
theorem rw_succ (a b : Nat) : Nat.pow a (Nat.succ b) = Nat.mul (Nat.pow a b) a := by
  rw [Nat.pow]
theorem rw_local (a : Nat) (h : Nat.pow a Nat.zero = a) : Nat.succ Nat.zero = a := by
  rw [Nat.pow] at h
  exact h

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
  for n in [``rw_one, ``rw_succ, ``rw_local] do
    dump n
