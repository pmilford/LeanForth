-- A converter wrong text (re-check 3 of converter batch 1i, H2; tests/convert/check_convert_hand.py):
-- attribute [instance] makes the file's Q12.five an instance: default is 5.
-- Pinned Lean refuses it (Type mismatch or rfl failing); bin/leanforth convert must stop it.
def Q12.five : Inhabited Nat := ⟨5⟩
attribute [instance] Q12.five
theorem Q12.t : (default : Nat) = 0 := by
  rfl
