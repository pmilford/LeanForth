-- Pinned Lean twins of tests/front/tactics/simpa/simpa.lf (plan row 9.4.8z19, simp family
-- slice 3c: simpa, src/front/tactics/simpa.fs): tactic_check.py --lean writes simpa.golden
-- from this file's terms, which LeanForth's must equal node for node. Every lemma here is in
-- Init and in tests/front/simp-slice.ndjson. The unnecessarySimpa linter's warnings (simp
-- alone closes sa_closed's goal) change no term.
import Lean
open Lean Meta Elab Tactic
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
theorem sa_and_true (p : Prop) (h : p ∧ True) : p := by simpa using h
theorem sa_rfl_hyp (a b : Nat) (h : a + 0 = b) : a = b := by
  simpa only [Nat.add_zero] using h
theorem sa_rfl_target (a b : Nat) (h : a = b) : a + 0 = b := by
  simpa only [Nat.add_zero] using h
theorem sa_rules (p q : Prop) (hq : q = p) (h : q) : p := by simpa [hq] using h
theorem sa_only (p : Prop) (h : p ∧ True) : p := by simpa only [and_true] using h
theorem sa_assumption (p : Prop) (hp : p) : p ∧ True := by simpa
theorem sa_this (p : Prop) (this : p ∧ True) : p := by simpa
theorem sa_closed (a : Nat) (h : False) : a = a := by simpa using h
theorem sa_false (p q : Prop) (h : p ∧ False) : q := by simpa using h
theorem sa_this_false (p q : Prop) (this : p ∧ False) : q := by simpa
theorem sa_term (p : Prop) (hp : p) : p := by simpa using And.intro hp True.intro
theorem sa_rules_assume (p q : Prop) (hq : q = p) (h : p) : q := by simpa [hq]
theorem sa_only_assume (p : Prop) (h : p) : p ∧ True := by simpa only [and_true]
theorem sa_symm (p q : Prop) (h : q = (p ∧ True)) : p = q := by simpa using h.symm
theorem sa_app (p q : Prop) (h : p ↔ q ∧ True) (hp : p) : q := by simpa using Iff.mp h hp
theorem sa_proj (p q : Prop) (h : (p ∧ True) ∧ q) : p := by simpa using h.1
theorem sa_try (p q : Prop) (hp : p) (h : q) : p := by
  try simpa using h
  exact hp
-- hint.lf: binderNameHint resolved in simp's and rw's results (Init's binderNameHint; the
-- LeanForth file declares the same one, which the simp slice lacks).
theorem hint_simp (p q : Prop) (h : p = binderNameHint p p q) (hq : q) : p := by
  simp only [h, hq]
theorem hint_rw (p q : Prop) (h : p = binderNameHint p p q) (hq : q) : p := by
  rw [h]
  simp only [hq]
theorem hint_simpa (p q : Prop) (h : p = binderNameHint p p q) (hq : q) : p := by
  simpa only [h] using hq
-- Levels and universe parameters as tests/front/tactics/universes/universes.lean prints them
-- (binderNameHint's).
def pl (l : Level) : String := match l.toNat with
  | some n => toString n
  | none => match l with
    | .param n => n.toString
    | .succ x => s!"(succ {pl x})"
    | .max a b => s!"(max {pl a} {pl b})"
    | .imax a b => s!"(imax {pl a} {pl b})"
    | _ => "?l"

def univs (ls : List Name) : String :=
  if ls.isEmpty then "" else ".{" ++ ",".intercalate (ls.map toString) ++ "} "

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

-- A theorem's, or a definition's (binderNameHint, which hint.lf declares), type and value.
def typeValue : Option ConstantInfo → Option (List Name × Expr × Expr)
  | some (.thmInfo i) => some (i.levelParams, i.type, i.value)
  | some (.defnInfo i) => some (i.levelParams, i.type, i.value)
  | _ => none

def dump (n : Name) : MetaM Unit := do
  let some (ls, t, v) := typeValue ((← getEnv).find? n) | IO.println s!"{n} ??"
  IO.println s!"{n} type {univs ls}{← sx t}"
  IO.println s!"{n} value {← sx v}"

#eval do
  for n in ([``sa_and_true, ``sa_rfl_hyp, ``sa_rfl_target, ``sa_rules, ``sa_only,
      ``sa_assumption, ``sa_this, ``sa_closed, ``sa_false, ``sa_this_false, ``sa_term,
      ``sa_rules_assume, ``sa_only_assume, ``sa_symm, ``sa_app, ``sa_proj, ``sa_try,
      ``binderNameHint, ``hint_simp, ``hint_rw, ``hint_simpa]
      : List Name) do
    for k in [1, 2, 3] do
      let h := Name.str n s!"_simp_1_{k}"
      if (← getEnv).contains h then dump h
    dump n
