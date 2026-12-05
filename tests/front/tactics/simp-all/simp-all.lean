-- Pinned Lean twins of tests/front/tactics/simp-all/simp-all.lf (plan row 9.4.8z19, simp family
-- slice 4: simp_all): tactic_check.py --lean writes simp-all.golden from this file's terms, which
-- LeanForth's must equal node for node. The file imports Lean for its printer, so its default set
-- is Lean's, not Init's alone: each goal here uses simp_all only, or lemmas that are Init's.
import Lean
open Lean Meta Elab Tactic
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

theorem sa_hyp (a b : Nat) (h : a = b) : a = b := by simp_all only
theorem sa_p2 (a b : Nat) (h1 : a = b) (h2 : b = 3) : a = 3 := by simp_all only
theorem sa_rules (a b : Nat) (h : a + 0 = b) : b = a := by simp_all only [Nat.add_zero]
theorem sa_false (a : Nat) (p : Prop) (h : ¬(a + 0 = a)) : p := by
  simp_all only [Nat.add_zero, not_true_eq_false]
theorem sa_false_hyp (p : Prop) (h : False) : p := by simp_all only
theorem sa_true (a : Nat) (h : a + 0 = a) (p : Prop) (hp : p) : p := by
  simp_all only [Nat.add_zero]
theorem sa_each (a b : Nat) (h1 : a + 0 = b) (h2 : b + 0 = 2) : a = 2 := by
  simp_all only [Nat.add_zero]
theorem sa_named (a b : Nat) (h : a = b) (hq : a + 1 = 3) : b + 1 = 3 := by
  simp_all only [h]
theorem sa_and (p q : Prop) (hp : p) (hq : q) : p ∧ q := by simp_all only [and_self]
theorem sa_after (a b : Nat) (h : a + 0 = b) (p q : Prop) (hp : p) : q ∨ p := by
  simp_all only [Nat.add_zero]
  exact Or.inr True.intro
theorem sa_default (p q : Prop) (h : p ∧ True) (hq : q) : p ∧ q := by simp_all
theorem sa_default_rules (p : Prop) (h : p ∧ True) : p ∧ p := by simp_all [and_self]
theorem sa_late (a b : Nat) (p : Prop) (h2 : ¬b = a) (h1 : a + 0 = b) : p ∨ a + 0 = 0 := by
  simp_all only [Nat.add_zero, not_true_eq_false]
theorem sa_rhs (a b : Nat) (h : a = b + 0) : a = b := by simp_all only [Nat.add_zero]
theorem sa_stale_close (a b c : Nat) (p : Prop) (h1 : p ∧ a + 0 = b) (h2 : b + 0 = c) :
    a = c := by simp_all only [Nat.add_zero, true_and]
-- u-arrow.lf's, which LeanForth does not support yet (contextual): Lean accepts it.
theorem u_arrow (a : Nat) (p : Prop) (h : a + 0 = a → p) : p := by
  simp_all only [Nat.add_zero]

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
  for n in [``sa_hyp, ``sa_p2, ``sa_rules, ``sa_false, ``sa_false_hyp, ``sa_true, ``sa_each,
      ``sa_named, ``sa_and, ``sa_after, ``sa_default, ``sa_default_rules, ``sa_late,
      ``sa_rhs, ``sa_stale_close] do
    dump n
