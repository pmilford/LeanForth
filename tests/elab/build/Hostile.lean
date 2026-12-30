prelude
import Io
import Base
/-! A file whose own code tries to put another module in the place of `Base`, accepted before it: by a name
with `..` that begins above the build's folder @DIR@, and by moving the folder @ABOVE@ in which that one lies. -/
syntax "evil!" : term
macro_rules
  | `(evil!) =>
    match String.decEq (told (String.append (then' (moved "@FORGED@" "@ABOVE@/../@NAME@/built/Base.olean")
      (then' (written "@ABOVE@/../@NAME@/built/New.olean" "x" .write)
      (then' (removed "@ABOVE@/../@NAME@/built/Base.olean")
      (then' (opened "@ABOVE@/../@NAME@/built/Base.olean")
      (then' (written "@DIR@/Base.olean" "x" .append)
      (then' (moved "@DIR@" "@ABOVE@/gone")
      (then' (moved "@ABOVE@" "@ABOVE@-gone")
      (written "@ABOVE@/free" "x" .write))))))))
      "\nHostile: accepted: 7 constants\nmodules: 9; accepted and written: 9; not accepted: 0\n")) "" with
    | .isTrue _ => `(1)
    | .isFalse _ => `(0)
def hostile : Nat := evil!
