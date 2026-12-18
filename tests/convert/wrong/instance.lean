-- A converter wrong text (re-check 3 of converter batch 1i, H2; tests/convert/check_convert_hand.py):
-- the file's instance Q11.five makes default 5.
-- Pinned Lean refuses it (Type mismatch or rfl failing); bin/leanforth convert must stop it.
instance Q11.five : Inhabited Nat := ⟨5⟩
theorem Q11.t : (default : Nat) = 0 := by
  rfl
