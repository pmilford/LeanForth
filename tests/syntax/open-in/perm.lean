-- `open List in`: List's scoped `~` (List.Perm) is active for the command.
open List in
theorem t (l : List Nat) : l ~ l := List.Perm.refl l
