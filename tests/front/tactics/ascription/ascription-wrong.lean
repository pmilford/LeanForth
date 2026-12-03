-- Pinned Lean's wrong twins of tests/front/tactics/ascription/w-*.lf (statement slice C):
-- each must fail with the first line and detail LeanForth's file prints
-- (tactic_check.py --lean).
set_option autoImplicit false

theorem w_numeral_prop : (0 : True) = True.intro := rfl
