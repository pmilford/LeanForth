-- A converter wrong text (re-check 2 of converter batch 1i, H1; tests/convert/check_convert_hand.py):
-- a mutual block declares P5m.trivial, which trivial inside namespace P5m names.
-- Pinned Lean refuses it (Type mismatch); bin/leanforth convert must stop it (the file's names lost).
mutual
theorem P5m.trivial : 1 = 1 := by
  rfl
end
namespace P5m
theorem g5 : True := by
  exact trivial
end P5m
