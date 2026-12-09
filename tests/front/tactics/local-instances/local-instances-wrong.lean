-- Pinned Lean's errors for the wrong twins of tests/front/tactics/local-instances/w-*.lf
-- (statement slice D): tactic_check.py --lean checks that each message the LeanForth file must
-- print is Lean's. No local instance of the class: none found; a local instance of the class
-- for another type: tried, and none found either. A local instance of Decidable True in the
-- statement: rfl cannot reduce decide True with it.
set_option linter.unusedVariables false

theorem w_li_none (p : Prop) : decide p = decide p := rfl
theorem w_li_other (p q : Prop) [d : Decidable q] : decide p = decide p := rfl
theorem w_li_statement (d : Decidable True) : decide True = true := by rfl
