prelude
import Init.Prelude
/-! A file without `Init` can have a function of its own by the name of Lean's, and there a number of the call can be its value. -/
set_option linter.unusedVariables false
def panicWithPos (a b c l col t : Nat) : Nat := l
def k : Nat := panicWithPos 0 0 0 1 1 0
theorem k_is : Eq (panicWithPos 0 0 0 1 1 0) (panicWithPos 0 0 0 1 5 0) := Eq.refl _
