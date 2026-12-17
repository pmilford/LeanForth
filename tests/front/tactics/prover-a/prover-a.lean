-- The Lean twins of tests/front/tactics/prover-a/*.lf (prover batch A: cases, generalize at *,
-- (t; t'), induction .. generalizing): each theorem's type and value as S-expressions (batch-b.lean's printer), which
-- tactic_check.py compares with LeanForth's and keeps in prover-a.golden.
import Lean
open Lean Meta
set_option linter.unusedVariables false

theorem cs_or (p q : Prop) (h : p ∨ q) : q ∨ p := by
  cases h with
  | inl hp => exact Or.inr hp
  | inr hq => exact Or.inl hq
theorem cs_or_plain (p q : Prop) (h : p ∨ q) : q ∨ p := by
  cases h
  right; assumption
  left; assumption
theorem cs_nat (n : Nat) : n = 0 ∨ 0 < n := by
  cases n with
  | zero => left; rfl
  | succ m => right; exact Nat.succ_pos m
theorem cs_eq (a b : Nat) (h : a = b) : b = a := by
  cases h
  rfl
theorem cs_le (a b : Nat) (h : a ≤ b) : a ≤ b + 1 := by
  cases h with
  | refl => exact Nat.le_succ a
  | step k => exact Nat.le.step (Nat.le.step k)
theorem cs_list (x y : Nat) (l : List Nat) (h : List.Mem x (y :: l)) :
    x = y ∨ List.Mem x l := by
  cases h with
  | head as => left; rfl
  | tail b h' => right; exact h'
theorem cs_succ (a b : Nat) (h : a + 1 = b + 1) : a = b := by
  cases h
  rfl
theorem cs_zero (a : Nat) (h : 0 = a + 1) : False := by
  cases h
theorem s_red (a b : Nat) (h : id (Nat.succ a) = Nat.succ b) : a = b := by
  cases h
  rfl
theorem ge_all (a : Nat) (h : a = 32) : 32 = a := by
  generalize 32 = x at *
  exact Eq.symm h
theorem pa_two (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  constructor
  (exact hp; exact hq)
theorem pa_then (p q : Prop) (h : p ∨ q) : q ∨ p := by
  cases h <;> (first | right; assumption | left; assumption)

theorem gi_with (n m : Nat) (h : m = n) : n = m := by
  induction n generalizing m with
  | zero => exact Eq.symm h
  | succ k ih => exact Eq.symm h
theorem gi_plain (n m : Nat) (h : m = n) : n = m := by
  induction n generalizing m
  case zero => exact Eq.symm h
  case succ k ih => exact Eq.symm h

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
  for n in [``cs_or, ``cs_or_plain, ``cs_nat, ``cs_eq, ``cs_le, ``cs_list, ``cs_succ, ``cs_zero, ``s_red,
            ``ge_all, ``pa_two, ``pa_then, ``gi_with, ``gi_plain] do
    dump n
