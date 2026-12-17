-- The wrong twin of mul_nonneg.lean: the first case split again, where its target Poly.nil.NonnegCoeffs holds no if-then-else: split's own error.
open Lean.Grind.Linarith in
theorem hand_mul_nonneg_wrong (p : Poly) (k : Nat) : p.NonnegCoeffs → (p.mul k).NonnegCoeffs := by
  simp [Poly.mul]; intro h
  split
  next => split
  next => simp [Poly.mul'_Nonneg, *]
