-- A converter wrong text (re-check 3 of converter batch 1i, H1; tests/convert/check_convert_hand.py):
-- the variable's instance binder named trivial is the theorem's binder, not the root trivial : True.
-- Pinned Lean refuses it (Type mismatch or rfl failing); bin/leanforth convert must stop it.
variable [trivial : Inhabited Nat]
theorem Q1.t : True := by
  exact trivial
