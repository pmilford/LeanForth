-- Pinned Lean twins of tests/front/tactics/ascription/*.lf (statement slice C: type
-- ascription (e : T) and string literals): tactic_check.py --lean writes ascription.golden
-- from this file's terms, which LeanForth's must equal node for node. A string literal is
-- printed as its text between quotes, raw (the LeanForth texts hold no character JSON or
-- Lean would escape).
import Lean
open Lean Meta Elab Tactic
set_option linter.unusedVariables false
set_option autoImplicit false

theorem as_int : (0 : Int) = 0 := rfl
theorem as_var (n : Nat) : (n : Nat) = n := rfl
theorem as_hole_type : (0 : _) = 0 := rfl
theorem as_nested : ((0 : Nat) : Nat) = 0 := rfl
theorem as_prop (p : Prop) (h : p) : (h : p) = h := rfl
theorem as_binder_type (x : (Nat : Type)) : x = x := rfl
theorem as_holes_sum : 0 + 0 = 0 := (rfl : _ + _ = _)

theorem as_str : "ab" = "ab" := rfl
theorem as_str_unicode : "∀α β" = "∀α β" := rfl
theorem as_str_ascribed : ("a" : String) = "a" := rfl
theorem as_str_empty : "" = "" := rfl
theorem as_str_long : "xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx" = "xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx" := rfl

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
  | .sort l => return "Sort " ++ pl l
  | .lit (.natVal n) => return toString n
  | .lit (.strVal s) => return "\"" ++ s ++ "\""
  | .mdata _ e => sx e
  | e => return s!"?? {e}"

def dump (n : Name) : MetaM Unit := do
  let some (.thmInfo i) := (← getEnv).find? n | IO.println s!"{n} ??"
  IO.println s!"{n} type {univs i.levelParams}{← sx i.type}"
  IO.println s!"{n} value {← sx i.value}"

#eval do
  for n in [``as_int, ``as_var, ``as_hole_type, ``as_nested, ``as_prop, ``as_binder_type,
            ``as_holes_sum, ``as_str, ``as_str_unicode, ``as_str_ascribed, ``as_str_empty,
            ``as_str_long] do
    dump n
