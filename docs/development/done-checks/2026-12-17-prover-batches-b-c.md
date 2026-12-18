# Done check: prover batches B and C, `by-ext`, `by-split` and `rw` side goals (2026-12-17)

Independent done checker (Sonnet), on main 949965de. Nothing in the repository was changed.

MIXED, works end to end for the cases run; not Done (the checker compared acceptance, refusal and
error text with pinned Lean, not proof terms; it did not run the `by-dsimp` after `by-split`
cases).

Every Init run: `bin/leanforth check --snapshot <Init snapshot with equation data> --elab-data
<its elaboration data> FILE.lf` on pinned Gforth 1.0; the snapshot's 78,995 declarations are
taken as checked, so these runs are checked against the Init snapshot.

1. Hand-translated Init proofs (works end to end).
   - Accepted, exit 0: `addnat_zero`, `pow_zero_fin`, `reverse_reverse_eq`, `setwidth_prime_eq`
     (ext and rw side goals), `getelem_take`, `mul_nonneg`, `filter_cons`, `insert_succ` (split).
   - Their eight wrong twins: exit 4, with the messages the folder's README lists (89 unsolved
     goals, 500 simp made no progress, 222 and 96 type mismatch, 672 split failed).
2. Six theorems of the checker's own (accepted by pinned Lean and by LeanForth; terms not
   compared).
   - `split` on `if n < 5 then n + 0 else n`; `split` with `next`; `split at h` with a reverse
     rewrite; `ext x b` on functions Nat → Bool → Nat; `ext` on an equation of pairs; `rw` with
     a side goal closed by `exact`.
3. Four wrong proofs of the checker's own: pinned Lean refuses each; LeanForth exit 4 on each
   (97 rfl failed, 222 type mismatch twice, 89 unsolved goals).
4. Not supported yet, exit 2 with error 99, as the language reference says: `split` on a
   `match`, `split at *`, an over-applied if-then-else (`u-over.lf`), `by-ext[ rfl ]`
   (`u-ext-rfl.lf`).

Not checked by the checker: proof terms against pinned Lean's (that comparison is
`make reference-hand-init`, 29 proofs equal, the rebase implementer's run); the Lean twins of the
hand files; `ext` beyond functions and pairs; CI, coverage and the review log.

Run by the orchestrator afterwards, for the gap the checker named:
`python3 tests/front/tactics/split/check.py` with pinned Lean, exit 0: "1 files accepted, their
terms equal pinned Lean's node for node and their step logs valid and as golden; 6 wrong twins
refused with Lean's messages; 5 not supported yet (exit 2)". That file holds the two
`by-dsimp` after `by-split` cases (`sp_dsimp`, `sp_dsimp_hyp`).
