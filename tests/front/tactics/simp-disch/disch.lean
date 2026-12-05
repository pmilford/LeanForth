-- Pinned Lean twins of tests/front/tactics/simp-disch/disch.lf (plan row 9.4.8z19, simp
-- family slice 3a: simp's default discharger, src/front/simp/discharge.fs):
-- tactic_check.py --lean writes disch.golden from this file's terms, the helper theorems
-- (THM._simp_1_k) included, which LeanForth's must equal node for node. Every lemma here
-- is in Init and in tests/front/simp-slice.ndjson.
import Lean
open Lean Meta Elab Tactic
set_option linter.unusedVariables false
theorem d_hyp (a b : Nat) (h : b ≤ a) : a - b + b = a := by simp only [Nat.sub_add_cancel, h]
theorem d_nested (a c : Nat) : a + c - a + a = a + c := by
  simp only [Nat.sub_add_cancel, Nat.le_add_right]
theorem d_rfl (x : Nat) (hr : ∀ a b : Nat, a = b → a + 0 = b) : x + 0 = x := by
  simp only [hr]
theorem d_skip (a b : Nat) : a - b + b + 0 = a - b + b := by
  simp only [Nat.sub_add_cancel, Nat.add_zero]
theorem d_depth2 (p q r : Prop) (h1 : p → q) (h2 : r → p) (hr : r) : q := by
  simp only [h1, h2, hr]
theorem d_assume (x : Nat) (p : Prop) (h0 : x = 0 → False) (h1 : (x = 0 → False) → p) : p := by
  simp only [h1]
theorem d_assume2 (x : Nat) (p : Prop) (h0 : ∀ n, x = n + 1 → False)
    (h1 : (∀ n, x = n + 1 → False) → p) : p := by
  simp only [h1]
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
  for n in ([``d_hyp, ``d_nested, ``d_rfl, ``d_skip, ``d_depth2, ``d_assume, ``d_assume2]
      : List Name) do
    for k in [1, 2, 3] do
      let h := Name.str n s!"_simp_1_{k}"
      if (← getEnv).contains h then dump h
    dump n
