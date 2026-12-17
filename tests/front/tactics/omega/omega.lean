-- The Lean twins of tests/front/tactics/omega/cases.lf (batch O1): each theorem's
-- type and value, and omega's helper theorem's, as S-expressions (batch-b.lean's printer),
-- which tactic_check.py compares with LeanForth's and keeps in omega.golden.
import Lean
open Lean Meta
set_option linter.unusedVariables false

theorem om_lt (a b : Nat) (h : a < b) : a + 2 ≤ b + 1 := by omega
theorem om_false (a : Nat) (h1 : a < 3) (h2 : 5 < a) : False := by omega
theorem om_odd (a : Nat) (h : 2 * a = 7) : False := by omega
theorem om_int (x y : Int) (h1 : x + y = 10) (h2 : x - y = 2) : x = 6 := by omega
theorem om_sub (a b : Nat) : a - b ≤ a := by omega
theorem om_two (a : Nat) (h : a < 2) : a = 0 ∨ a = 1 := by omega
theorem om_ne (a b : Nat) (h : a < b ∨ b < a) : a ≠ b := by omega
theorem om_mod (n : Nat) : n % 2 < 2 := by omega
theorem om_div (n : Nat) : n / 3 * 3 ≤ n := by omega
theorem om_and (a b : Nat) (h : a ≤ b ∧ b ≤ a) : a = b := by omega
theorem om_split2 (a b : Nat) (h1 : a = 1 ∨ a = 2) (h2 : b = 1 ∨ b = 2) : a + b ≤ 4 := by omega
theorem om_eqs (x y : Int) (h1 : x + y = 5) (h2 : 2 * x + 3 * y = 12) : x = 3 := by omega
theorem om_hyp (a : Nat) (h : a < 3) : a < 3 := by omega
theorem om_univ.{v, u} {β : Sort v} {α : Sort u} (g : β → Nat) (y : β) (f : α → Nat) (x : α)
    (h : f x + g y < 1) : f x = 0 := by omega
theorem om_mul (a b : Nat) (h : a * b + a < 1) (h2 : 1 ≤ a) : False := by omega
theorem om_sel (x y z : Int) (h1 : x + 3 * y + z ≥ 8) (h2 : 3 * y + z ≤ 7)
    (h3 : x + y + z ≥ 4) (h4 : y + z ≤ 3) (h5 : x = 1) (h6 : y ≥ 3) : False := by omega
theorem om_least (x y z : Int) (h1 : x + 2 * y + 3 * z ≥ 13) (h2 : 2 * y + 3 * z ≤ 12)
    (h3 : x + 2 * y + 5 * z ≥ 17) (h4 : 2 * y + 5 * z ≤ 16) (h5 : x + y + z ≥ 6)
    (h6 : y + z ≤ 5) (h7 : x = 1) (h8 : z ≥ 3) : False := by omega

partial def pl (l : Level) : String := match l.toNat with
  | some n => toString n
  | none => match l with
    | .param n => n.toString
    | .succ a => s!"(succ {pl a})"
    | .max a b => s!"(max {pl a} {pl b})"
    | .imax a b => s!"(imax {pl a} {pl b})"
    | _ => "?l"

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

-- A declaration's universe parameters before its type, as universes.lean prints them.
def univs (ls : List Name) : String :=
  if ls.isEmpty then "" else ".{" ++ ",".intercalate (ls.map toString) ++ "} "

def dump (n : Name) : MetaM Unit := do
  let some (.thmInfo i) := (← getEnv).find? n | IO.println s!"{n} ??"
  IO.println s!"{n} type {univs i.levelParams}{← sx i.type}"
  IO.println s!"{n} value {← sx i.value}"

#eval do
  for n in ([``om_lt, ``om_false, ``om_odd, ``om_int, ``om_sub, ``om_two, ``om_ne, ``om_mod, ``om_div, ``om_and, ``om_split2, ``om_eqs, ``om_hyp, ``om_univ, ``om_mul, ``om_sel, ``om_least] : List Name) do
    for k in [1, 2, 3] do
      let h := Name.str n s!"_proof_1_{k}"
      if (← getEnv).contains h then dump h
    dump n
