-- `open Int in` before a command: Lean parses the command with Int's scoped
-- syntax active (`-[n+1]`); so does LeanForth since converter batch 1h.
theorem before : 1 + 1 = 2 := rfl
open Int in
def x : Int := -[3+1]
