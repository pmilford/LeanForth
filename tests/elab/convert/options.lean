import Lean
open Lean Meta

/-! Commands that run a program when the file is imported. Lean gives that program, a constant, a name with a number
made from the command's characters: in the text another one (docs/user/ELAB.md, `--compare`). -/

register_option options.loud : Bool := { defValue := true, descr := "how loud" }
/-- On lines. -/
register_option options.many : Nat := {
  defValue := 1
  descr := "how many" }
/-- Rules of its own. -/
register_simp_attr options_rules

def loudness : Bool := options.loud.defValue
