-- Pinned Lean twins of tests/front/tactics/dsimp/dsimp.lf (plan row 9.4.8z19, simp family
-- slice 4: dsimp): tactic_check.py --lean writes dsimp.golden from this file's terms, which
-- LeanForth's must equal node for node. The file imports Lean for its printer, so its
-- default set is Lean's, not Init's alone: each goal here is one whose lemmas are Init's.
import Lean
open Lean Meta Elab Tactic
set_option linter.unusedVariables false

theorem ds_rfl (a : Nat) : a + 0 = a := by dsimp only [Nat.add_zero]
theorem ds_eq_refl (a : Nat) : a = a := by dsimp only
theorem ds_at (a b : Nat) (h : a + 0 = b) : a = b := by
  dsimp only [Nat.add_zero] at h
  exact h
theorem ds_at_both (a b : Nat) (h : a + 0 = b) : a + 0 = b := by
  dsimp only [Nat.add_zero] at h ⊢
  exact h
theorem ds_target (a b : Nat) (h : a = b) : a + 0 = b := by
  dsimp only [Nat.add_zero]
  exact h
theorem ds_false (p : Prop) (h : False) : p := by dsimp only at h
theorem ds_true : True := by dsimp only
theorem ds_proj (a b : Nat) : (a, b).1 = a := by dsimp only
theorem ds_unfold (a : Nat) : Nat.pred (a + 1) = a := by dsimp only [Nat.pred]
theorem ds_eta : (fun x => Nat.succ x) = Nat.succ := by dsimp only
theorem ds_default (x : Fin (2 + 3)) : True := by
  dsimp at x
  exact True.intro
theorem ds_rules (a : Nat) (x : Fin (a + 0)) : True := by
  dsimp [Nat.add_zero] at x
  exact True.intro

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
  | .proj s i e => return s!"(proj {s} {i} {← sx e})"
  | e => return s!"?? {e}"

def dump (n : Name) : MetaM Unit := do
  let some (.thmInfo i) := (← getEnv).find? n | IO.println s!"{n} ??"
  IO.println s!"{n} type {← sx i.type}"
  IO.println s!"{n} value {← sx i.value}"

#eval do
  for n in [``ds_rfl, ``ds_eq_refl, ``ds_at, ``ds_at_both, ``ds_target, ``ds_false, ``ds_true,
      ``ds_proj, ``ds_unfold, ``ds_eta, ``ds_default, ``ds_rules] do
    dump n
