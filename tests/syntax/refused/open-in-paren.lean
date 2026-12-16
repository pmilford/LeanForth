-- `open List in` inside a term, in parentheses: LeanForth stops (exit 2).
theorem t (l : List Nat) : (open List in l ~ l) := List.Perm.refl l
