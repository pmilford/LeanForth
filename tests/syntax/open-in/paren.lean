-- `open List in` inside a term, in parentheses: List's scoped `~` active
-- for the term after `in` only.
theorem t (l : List Nat) : (open List in l ~ l) := List.Perm.refl l
