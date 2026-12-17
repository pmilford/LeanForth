-- The Lean twins of tests/front/tactics/split/*.lf (prover batch C: split on an
-- if-then-else): each theorem's type and value as S-expressions (prover-a.lean's printer),
-- which tactic_check.py compares with LeanForth's and keeps in split.golden.
import Lean
open Lean Meta
set_option linter.unusedVariables false

theorem sp_ite (p : Prop) [Decidable p] (a b : Nat) (ha : p → a = 1)
    (hb : b = 1) : (if p then a else b) = 1 := by
  split
  next h => exact ha h
  next h => exact hb
theorem sp_dite (p : Prop) [Decidable p] (f : p → Nat) (b : Nat)
    (hf : ∀ h, f h = 1) (hb : b = 1) : (if h : p then f h else b) = 1 := by
  split
  next h => exact hf h
  next => exact hb
theorem sp_nested (n m : Nat) :
    (if (if n = 0 then m else n) = 0 then 1 else 1) = 1 := by
  split
  next h => split <;> rfl
  next h => rfl
theorem sp_notnot (q : Prop) [Decidable q] (a b c d : Nat) (h1 : a + d = 1)
    (h2 : b + c = 1) : (if q then a else b) + (if ¬q then c else d) = 1 := by
  split
  next => exact h1
  next => exact h2
theorem sp_at (p : Prop) [Decidable p] (a b : Nat) (hb : b = a)
    (h : (if p then a else b) = 1) : a = 1 := by
  split at h
  next => exact h
  next => rw [← hb]; exact h
theorem sp_then (p : Prop) [Decidable p] (a : Nat) : (if p then a else a) = a := by
  split <;> rfl
theorem sp_over (g : Nat → Nat) (n a b : Nat) (hg : ∀ x, g x = 1) :
    id g (if n = 0 then a else b) = 1 := by
  split
  next => exact hg a
  next => exact hg b
theorem sp_dsimp (p : Prop) [Decidable p] (a b : Nat) :
    (if p then (a, b).1 + 0 else a) = a := by
  split
  next => dsimp only [Nat.add_zero]
  next => rfl
theorem sp_dsimp_hyp (p : Prop) [Decidable p] (a b : Nat) (h : a = b) :
    (if p then (a, b).1 else b) = b := by
  split
  next => dsimp only; exact h
  next => rfl
theorem sp_domain (p : Prop) [Decidable p] (q : Prop) [Decidable q] (a : Nat) :
    (if p then a else a) = a → (if q then a else a) = a := by
  split <;> intro _ <;> split <;> rfl
theorem sp_newest (p : Prop) [Decidable p] (a : Nat) (hp : p) : (if p then a else a) = a := by
  split <;> rfl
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
  for n in [``sp_ite, ``sp_dite, ``sp_nested, ``sp_notnot, ``sp_at, ``sp_then, ``sp_over,
            ``sp_dsimp, ``sp_dsimp_hyp, ``sp_domain, ``sp_newest] do
    dump n
