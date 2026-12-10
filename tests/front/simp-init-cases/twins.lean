-- Pinned Lean's terms of the accepted fixed cases of the Init harness
-- (tests/front/check_simp_init.py, item 5): regenerate lean-terms.txt with
--   LEAN tests/front/simp-init-cases/twins.lean > tests/front/simp-init-cases/lean-terms.txt
-- (LEAN the pinned binary). The wrong twins are in twins-wrong.lean.
import Lean
open Lean Meta
set_option linter.unusedVariables false

theorem case_u8_add : (255 : UInt8) + 1 = 0 := by simp
theorem case_u8_lt : (3 : UInt8) < 200 := by simp
theorem case_u8_le_f : ¬ ((200 : UInt8) ≤ 3) := by simp
theorem case_i8_add : (127 : Int8) + 1 = -128 := by simp
theorem case_u8_lit300 : (300 : UInt8) = 44 := by simp
theorem case_i8_lit200 : (200 : Int8) = -56 := by simp
theorem case_int_bmod : Int.bmod 7 4 = -1 := by simp
theorem case_isize_toint : (5 : ISize).toInt = 5 := by simp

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
  | e => return s!"?? {e}"
def dump (n : Name) : MetaM Unit := do
  let some (.thmInfo i) := (← getEnv).find? n | IO.println s!"{n} ??"
  IO.println s!"{n} type {univs i.levelParams}{← sx i.type}"
  IO.println s!"{n} value {← sx i.value}"
#eval do
  for n in [`case_u8_add, `case_u8_lt, `case_u8_le_f, `case_i8_add, `case_u8_lit300, `case_i8_lit200, `case_int_bmod, `case_isize_toint] do
    dump n
