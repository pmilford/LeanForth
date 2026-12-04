-- Pinned Lean twins of tests/front/tactics/simp-5/simp-5.lf (plan row FE9, simp family
-- slice 1): tactic_check.py --lean writes simp-5.golden from this file's terms, the helper
-- theorems (THM._simp_1_k, Lean's mkAuxLemma) included, which LeanForth's must equal node
-- for node. Every lemma here is in Init and in tests/front/simp-slice.ndjson.
import Lean
open Lean Meta Elab Tactic
set_option linter.unusedVariables false
theorem simp_rev_iff (a b : Nat) (h : ¬a < b) : b ≤ a := by simp only [← Nat.not_lt]; assumption
theorem simp_iff (a b c : Nat) (h : b = c) : a + b = a + c := by
  simp only [Nat.add_left_cancel_iff]; assumption
theorem simp_iff_twice (a b c : Nat) (h : b = c) : a + b = a + c := by
  simp only [Nat.add_left_cancel_iff, Nat.add_left_cancel_iff]; assumption
theorem simp_not_at (a : Nat) (h : a < a) : False := by simp only [Nat.lt_irrefl] at h
theorem simp_ne_at (n : Nat) (h : n.succ = 0) : False := by simp only [Nat.succ_ne_zero] at h
theorem simp_bool_hyp (b : Bool) (h : ¬b = true) : b = false := by simp only [h]
theorem simp_and_hyp (p q : Prop) (hpq : p ∧ q) : q := by simp only [hpq]
theorem simp_star (p : Prop) (h : p) : p := by simp only [*]
theorem simp_star_erase (p : Prop) (hq : p) (hp : p) : p := by simp only [*, -hq]
theorem simp_star_at (p q : Prop) (hq : q) (h : p ∧ q) : p ∧ True := by
  simp only [*] at h; exact h
theorem simp_two_helpers (a b c d : Nat) (h : ¬a < b) (k : c = d) : b ≤ a ∧ a + c = a + d := by
  simp only [← Nat.not_lt, Nat.add_left_cancel_iff]; constructor; assumption; assumption
theorem simp_restore (a b : Nat) (h : ¬a < b) : b ≤ a := by
  first | (simp only [← Nat.not_lt]; done) | (simp only [← Nat.not_lt]; assumption)
theorem simp_unerase (a b : Nat) (h : a = b) : a + 0 = b := by
  simp only [-Nat.add_zero, Nat.add_zero]; exact h
theorem simp_unerase2 (a b : Nat) (h : a = b) : a + 0 = b := by
  simp only [Nat.add_zero, -Nat.add_zero, Nat.add_zero]; exact h
theorem simp_rev_defeq (a b : Nat) (h : a + Nat.succ b = 7) : Nat.succ (a + b) = 7 := by
  simp only [← Nat.add_succ]; exact h
theorem simp_fwd_bwd (a b : Nat) (h : ¬a < b) : b ≤ a := by
  simp only [← Nat.not_lt, Nat.not_lt] at h; assumption
theorem simp_erase_missing (a b : Nat) (h : a = b) : a = b := by simp only [-Nat.add_zero, h]
theorem simp_erase_default (a b : Nat) (h : a + 0 = b) : a + 0 = b := by simp [-Nat.add_zero, h]
theorem simp_star_tgt (p : Prop) (h : p) : p := by simp only [*] at h ⊢
theorem simp_star_two (p q r : Prop) (h1 : p ∧ q) (h2 : q ∧ r) : True ∧ r := by
  simp only [*] at h1 h2; exact h2
theorem simp_star_wild (p q : Prop) (hq : q) (h : p ∧ q) : p := by simp only [*] at *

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

-- Each theorem's helpers first (THM._simp_1_1, _1_2, ...), then the theorem.
#eval do
  for n in ([``simp_rev_iff, ``simp_iff, ``simp_iff_twice, ``simp_not_at, ``simp_ne_at,
      ``simp_bool_hyp, ``simp_and_hyp, ``simp_star, ``simp_star_erase, ``simp_star_at, ``simp_two_helpers,
      ``simp_restore, ``simp_unerase, ``simp_unerase2, ``simp_rev_defeq, ``simp_fwd_bwd,
      ``simp_erase_missing,
      ``simp_erase_default, ``simp_star_tgt, ``simp_star_two, ``simp_star_wild] : List Name) do
    for k in [1, 2, 3] do
      let h := Name.str n s!"_simp_1_{k}"
      if (← getEnv).contains h then dump h
    dump n
