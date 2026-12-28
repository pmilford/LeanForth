prelude
/-! A module file with a right theorem, for tests/cli/elab-runs.fs (elab --kept): an earlier
  run's check of its proof is kept. Made by pinned Lean 4.35.0 in this folder:
  `lean -o KeptModule.olean KeptModule.lean`. -/
theorem kept (p : Prop) (h : p) : p := h
