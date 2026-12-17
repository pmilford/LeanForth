# Done check: prover batch A, `by-cases`, `generalizing[ ]`, `by-paren` and `rw [f]` (2026-12-17)

Independent done checker (Sonnet), on main c760d5b5. Nothing in the repository was changed.

MIXED, works end to end for the cases run; not Done (the checker ran 5 of the 7 new hand proofs
and 5 texts of its own, compared acceptance and error text with pinned Lean, and did not compare
proof terms: the node-for-node comparison is `make reference-hand-init`, run by the fix
implementer, exit 0 for 13 proofs).

Every run: `bin/leanforth check --jobs 2 --snapshot <Init snapshot with equation data>
--elab-data <its elaboration data> FILE.lf` on pinned Gforth 1.0.

1. The new words in LeanForth text (works end to end).
   - Hand proofs accepted, exit 0: `zero_pow_of_pos`, `sub_le_succ_sub`, `pred_mul`, `length_set`,
     `length_cons` (axioms: none or `propext`).
   - Five texts of the checker's own, each accepted (exit 0, no axioms), and pinned Lean accepts each
     Lean twin: `by-cases-with` on an `Or`; `by-induction-with` with `generalizing[ m ]`;
     `by-generalize:` with `at[ * ]`; `by-paren .. by-end`; `by-rw[ ' List.cons_append ' List.length ]`.
2. Wrong versions refused as pinned Lean refuses them (works end to end).
   - Hand twins, all exit 4: 207 "Alternative `zero` has not been provided", 208 "Too many variable
     names provided at alternative `succ`", 89 unsolved goals (twice), 647 "Failed to rewrite using
     equation theorems for `List.reverse`". Pinned Lean was run on the first two, with the same messages.
   - The checker's five wrong twins, all exit 4 and all refused by pinned Lean with the same kind of
     message: 222 application type mismatch, 649 "Unnecessary `generalizing` argument", 96 type
     mismatch (twice), 89 unsolved goals.
3. Known gaps stop cleanly: `by-cases` on an `Iff` hypothesis exits 2 with error 93 (not supported
   yet); `by-cases` on a term that is no variable exits 2 with error 99. `n = succ n`, `ext` and
   `split` were not tried.

Not run by the checker: `sub_one_mul`, `le_iff_toBitVec32_le`, the six older hand proofs, the
tier, the other engines. Each Init run took about 60 s on the shared machine, where
tests/front/hand/README.md says about 20 s.
