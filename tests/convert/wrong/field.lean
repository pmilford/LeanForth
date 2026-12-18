-- A converter wrong text (re-check 2 of converter batch 1i, H1; tests/convert/check_convert_hand.py):
-- rfl inside namespace P6 is the field P6.rfl, not the root rfl.
-- Pinned Lean refuses it (Type mismatch); bin/leanforth convert must stop it (a name P6's own may capture).
structure P6 where
  rfl : Nat
namespace P6
theorem g2 : (1 : Nat) = 1 := by
  exact rfl
end P6
