prelude
/-! A module file that is not a `module` (no server or private part) and imports nothing,
  for tests/bridge/module-export.fs. Made by pinned Lean 4.35.0 in this folder:
  `lean -o PlainModule.olean PlainModule.lean`. -/
def A : Type := Prop
