/-! A macro that reads the blanks behind a sign, as the tags of ProofWidgets do: in a Lean part they stay. -/
open Lean in
macro x:ident "behind!" : term =>
  return quote (match x.raw.getTailInfo with | .original _ _ blanks _ => blanks.toString | _ => "none")

def blanks (n : Nat) : List String := Id.run do
  let mut found := [n   behind!, n /- a comment -/ behind!]
  found := n
    behind! :: found
  return found

/-- The message of an assertion holds its text with the blanks behind it. -/
def half (n : Nat) : Nat :=
  assert! n % 2 = 0
  n / 2
