-- Pinned Lean's errors for the wrong twins of tests/front/tactics/omega/w-*.lf (batch O1):
-- tactic_check.py --lean checks that each message the LeanForth file must print is Lean's.
set_option linter.unusedVariables false

theorem w_true : True := by omega
theorem w_prop (p : Prop) : p := by omega
