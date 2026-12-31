import Lean
open Lean Meta

/-! Programs that run when the file is imported. Lean gives each a constant with a number in its name, made from the
command's characters: a text has other characters, so another number (docs/user/ELAB.md, `--compare`). -/

/-- One counter. -/
initialize small : IO.Ref Nat ← IO.mkRef (0)
initialize large : IO.Ref Nat ← IO.mkRef 9
initialize registerTraceClass `abc.d
initialize names : NameSet ← do
  let s : NameSet := {}
  return s.insert `a
private initialize hidden : IO.Ref Nat ← IO.mkRef 9

register_option initialize.loud : Bool := { defValue := true, descr := "how loud" }

def loudness : Bool := initialize.loud.defValue
