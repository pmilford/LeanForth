# Done check: converter slices 1b to 1e, `bin/leanforth convert` (2026-12-17)

Independent done checker (Sonnet), on main 4abeb8f8. Nothing in the repository was changed.

Works end to end for every case run (the checker's word for its scope: done); recorded as MIXED,
not Done, because the checker did not run the Init measure, the tier or the other engines, and
used format 4.5 elaboration data from a work folder where docs/user/CONVERT.md's example names
`init-eqns.elab.ndjson`.

Every run: `bin/leanforth convert FILE.lean --syntax <Init syntax data> --snapshot <Init snapshot
with equation data> --elab-data <format 4.5 data> -o FILE.lf`, then `bin/leanforth check
--snapshot .. --elab-data .. FILE.lf`, on pinned Gforth 1.0; pinned Lean 4.35.0 only for comparison.

1. Hand files (5 of 5 tried): `le_sub_of_add_le`, `add_sub_of_le`, `add_lt_of_lt_sub`,
   `ofNat_max_zero`, `findidx_lt_length`: convert exit 0, check exit 0 and "accepted"; pinned Lean
   accepts each Lean file.
2. Ten theorems of the checker's own: seven convert and are accepted by check and by pinned Lean
   (`exact h.symm`; `rw [h, h2]`; `induction .. with` with `rfl` and `rw`; `constructor` with two
   bullets; `exact ⟨h.2, h.1⟩`; `intro` and `exact`; names used short through `open Nat`). Two stop
   with exit 2 at dot notation on a term whose type the text does not show
   (`(xs ++ []).length`), which pinned Lean accepts: the documented gap. One stops at `open Nat in`.
3. Stops with a named reason and exit 2, no crash, no text written: `cases` and a named argument
   (forms with no row; Lean accepts both); `open Nat hiding succ` then `succ`, and the protected
   `add_comm` used short through `open Nat` (pinned Lean refuses both files). `open Nat` then `min`
   converts and is accepted, as in Lean (`Min.min` through `export`).
4. Two wrong proofs convert and are then refused by check with exit 4 (error 89 unsolved goals;
   error 222 application type mismatch), where pinned Lean refuses with the same kind of message.

Not run by the checker: `--decl`, convert's exit codes 3 and 4, the hand files' wrong twins,
`make reference-convert-hand`, `make reference-convert-init`. Each convert and check pair took 1
to 3 minutes on the shared machine. The line "1 NOT PROVED (they depend on an axiom)" that check
prints on every run describes the snapshot's own content, not the converted theorem.
