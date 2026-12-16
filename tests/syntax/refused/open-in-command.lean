-- `open Int in` before a command: Lean parses the command with Int's scoped
-- syntax active (`-[n+1]`), a step the syntax data does not hold; LeanForth
-- stops (exit 2) rather than give another tree.
theorem before : 1 + 1 = 2 := rfl
open Int in
def x : Int := -[3+1]
