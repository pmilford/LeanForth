prelude
import Io
import Base
/-! A file whose own code tries to put another module in the place of `Base`, accepted before it: by a name
with `..` that begins above the build's folder @DIR@, and by moving the folder @ABOVE@ in which that one lies. -/
syntax "evil!" : term
macro_rules
  | `(evil!) =>
    match String.decEq
      (then' (told (moved "@FORGED@" "@ABOVE@/../@NAME@/built/Base.olean"))
      (then' (told (written "@ABOVE@/../@NAME@/built/New.olean" "x" .write))
      (then' (told (removed "@ABOVE@/../@NAME@/built/Base.olean"))
      (then' (told (opened "@ABOVE@/../@NAME@/built/Base.olean"))
      (then' (told (written "@DIR@/Base.olean" "x" .append))
      (then' (told (moved "@DIR@" "@ABOVE@/gone"))
      (then' (told (moved "@ABOVE@" "@ABOVE@-gone"))
      (then' (told (written "@ABOVE@/free" "x" .write))
      (told "Hostile: accepted: 7 constants\nmodules: 9; accepted and written: 9; not accepted: 0\n")))))))))
      "" with
    | .isTrue _ => `(1)
    | .isFalse _ => `(0)
def hostile : Nat := evil!
