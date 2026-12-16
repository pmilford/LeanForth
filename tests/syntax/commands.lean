-- Commands other than theorems, parsed node for node as pinned Lean parses
-- them (make reference-parse-hand): constructors, with and without a doc
-- comment before their `|` (Lean's ctor: its "\n| " symbol, trimmed).
/-- A type with documented constructors. -/
inductive D where
  /-- The first. -/
  | zero
  /-- The second, with fields. -/
  | succ (n : Nat) (h : n = n)
deriving DecidableEq

inductive E | a | b

structure S where
  /-- A documented field. -/
  x : Nat
