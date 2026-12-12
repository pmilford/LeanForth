-- The Lean twins of tests/front/tactics/name-args/*.lf (batch 9 item 2: a library name whose
-- conclusion is headed by a definition takes the arguments its type shows): each accepted
-- theorem's type and value as S-expressions (batch-d.lean's printer), which tactic_check.py
-- compares with LeanForth's (tests/front/elab-dump.fs's decide-dump) and keeps in
-- names.golden. The x_ theorems, which LeanForth does not support yet, are accepted here.
import Lean
open Lean Meta Elab Tactic
set_option linter.unusedVariables false

-- names.lf
theorem na_le_of_lt (a b : Nat) (h : a < b) : a ≤ b := Nat.le_of_lt h
theorem na_le_of_lt_at (a b : Nat) (h : a < b) : a ≤ b := @Nat.le_of_lt a b h
theorem na_lt_of_le_of_lt (a b c : Nat) (h : a ≤ b) (k : b < c) : a < c :=
  Nat.lt_of_le_of_lt h k
theorem na_exact (a b c : Nat) (h : a ≤ b) (k : b < c) : a ≤ c := by
  exact Nat.le_of_lt (Nat.lt_of_le_of_lt h k)
theorem na_binder (a b : Nat) (h : a ≤ b) : a ≤ b := h

-- x-not-lt-zero.lf, x-lt-irrefl.lf, x-not-binder.lf
theorem x_not_lt_zero (a : Nat) (h : a < 0) : False := Nat.not_lt_zero a h
theorem x_lt_irrefl (a : Nat) : ¬a < a := Nat.lt_irrefl a
theorem x_not_binder (p : Prop) (h : ¬p) : ¬p := h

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
  for n in [``na_le_of_lt, ``na_le_of_lt_at, ``na_lt_of_le_of_lt, ``na_exact, ``na_binder] do
    dump n
