-- Pinned Lean refuses the wrong twin of tests/front/tactics/name-args/w-over-applied.lf (batch
-- 9 item 2): one argument too many. LeanForth refuses it with its own error 20 (one value left
-- over at end), check.py's OWN; Lean with "Function expected".
import Lean
set_option linter.unusedVariables false

theorem w_over_applied (a b : Nat) (h k : a < b) : a ≤ b := Nat.le_of_lt h k
