-- A converter wrong text (re-check 2 of converter batch 1i, H1; tests/convert/check_convert_hand.py):
-- trivial inside namespace P5 is the constructor P5.trivial, not the root trivial : True.
-- Pinned Lean refuses it (Type mismatch); bin/leanforth convert must stop it (a name P5's own may capture).
inductive P5 where
  | trivial
namespace P5
theorem g1 : True := by
  exact trivial
end P5
