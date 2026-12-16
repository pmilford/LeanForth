-- `open Rat in`: Rat's scoped notation `a /. b` is active for the command;
-- LeanForth stops (exit 2).
open Rat in
def q (a b : Int) : Rat := a /. b
