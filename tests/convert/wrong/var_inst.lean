-- A converter wrong text (re-check 3 of converter batch 1i, H1; tests/convert/check_convert_hand.py):
-- the variable's anonymous Inhabited Nat instance is the theorem's, so default is no longer 0 by rfl.
-- Pinned Lean refuses it (Type mismatch or rfl failing); bin/leanforth convert must stop it.
variable [Inhabited Nat]
theorem Q10.t : (default : Nat) = 0 := by
  rfl
