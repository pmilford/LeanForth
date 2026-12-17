-- The Lean text beside tests/front/hand/mul_nonneg.lf (prover batch C): Lean 4.35.0's
-- Lean.Grind.Linarith.Poly.mul_Nonneg (src/lean/Init/Grind/Module/NatModuleNorm.lean:143), under a name of its own, with Init's names written in full.
-- Pinned Lean accepts it: lean tests/front/hand/mul_nonneg.lean (exit 0).
open Lean.Grind.Linarith in
theorem hand_mul_nonneg (p : Poly) (k : Nat) : p.NonnegCoeffs → (p.mul k).NonnegCoeffs := by
  simp [Poly.mul]; intro h
  split
  next => constructor
  next => simp [Poly.mul'_Nonneg, *]

-- The statement is Init's: the kernel finds the two theorems' types equal.
example : @hand_mul_nonneg = @Lean.Grind.Linarith.Poly.mul_Nonneg := rfl
