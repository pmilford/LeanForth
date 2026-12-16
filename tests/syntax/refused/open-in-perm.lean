-- `open List in`: List's scoped `~` (List.Perm) is active for the command,
-- which LeanForth would otherwise fail to parse; it stops (exit 2).
open List in
theorem t (l : List Nat) : l ~ l := List.Perm.refl l
