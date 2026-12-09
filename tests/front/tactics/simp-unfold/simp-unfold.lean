-- The Lean twins of tests/front/tactics/simp-unfold/simp-unfold.lf (simp family slice 2, plan
-- row 9.4.8z19): each declaration's type and value as S-expressions (tests/front/tactics/
-- goal-layer.lean's printer), which tactic_check.py compares with LeanForth's
-- (tests/front/elab-dump.fs's eqns-dump) and keeps in simp-unfold.golden.
import Lean
open Lean Meta Elab Tactic
set_option linter.unusedVariables false

theorem s_add (n m : Nat) : Nat.add n (Nat.succ m) = Nat.succ (Nat.add n m) := by
  simp only [Nat.add]
theorem s_add_hyp (n m : Nat) (h : Nat.add n Nat.zero = m) : n = m := by
  simp only [Nat.add] at h
  exact h
theorem s_pow (n m : Nat) : Nat.pow n (Nat.succ m) = Nat.mul (Nat.pow n m) n := by
  simp only [Nat.pow]
theorem s_pred (n : Nat) : Nat.pred (Nat.succ n) = n := by
  simp only [Nat.pred]
theorem s_erased (n : Nat) : Nat.pred (Nat.succ n) = n := by
  simp only [Nat.pred, -Nat.pred]
theorem s_bne {α : Type} [i : BEq α] (a b : α) : bne a b = !(a == b) := by
  simp only [bne]
theorem s_bne_hyp {α : Type} [i : BEq α] (a b : α) (h : bne a b = true) :
    (!(a == b)) = true := by
  simp only [bne] at h
  exact h
-- text-def.lf: simp only [f] of a definition of the text (simp batch 2, task A).
def dbl (n : Nat) : Nat := Nat.add n n
theorem s_text (n : Nat) : dbl n = Nat.add n n := by
  simp only [dbl]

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
  let some i := (← getEnv).find? n | IO.println s!"{n} ??"
  IO.println s!"{n} type {← sx i.type}"
  let some v := i.value? (allowOpaque := true) | IO.println s!"{n} value ??"
  IO.println s!"{n} value {← sx v}"

#eval do
  for n in [``s_add, ``s_add_hyp, ``s_pow, ``s_pred, ``s_erased, ``s_bne, ``s_bne_hyp, ``dbl,
      ``s_text, `dbl.eq_1] do
    dump n
