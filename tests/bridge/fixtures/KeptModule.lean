prelude
/-! A module file for tests/cli/elab-runs.fs (elab --kept): right theorems, whose proofs an
  earlier run has checked, and a type whose eliminator computes from a proof of it, so that
  the kernel can need the one of `box`. Made by pinned Lean 4.35.0 in this folder:
  `lean -o KeptModule.olean KeptModule.lean`. -/
theorem kept (p : Prop) (h : p) : p := h
axiom lcErased : Type   -- (a name that the compiler of Lean looks for)
inductive Box : Prop where
  | mk : ((p : Prop) → p → p) → Box
theorem box : Box := Box.mk kept
