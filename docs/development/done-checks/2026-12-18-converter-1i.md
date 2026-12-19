# Done check: converter batch 1i (2026-12-18)

Independent done checker (Sonnet), on main `f537c1ac`, with the syntax data of `tests/convert`, the Init snapshot
and format-4.5 elaboration data. **Verdict: mixed. Stage: works end to end for the cases run; not done.**

The checker wrote its own Lean files, confirmed pinned Lean 4.35.0 accepts each, and ran
`bin/leanforth convert` then `bin/leanforth check` (14 runs).

| Text | Pinned Lean | convert | check |
|---|---|---|---|
| rcases on `∧`; rcases on `∃`, then rw | accepts | 0 | 0, both accepted |
| the first with a wrong proof | refuses | 0 | 4, error 222 |
| split on an `if` with `rename_i` and `absurd`; `if h : n = n` closed by simp | accepts | 0 | 2, error 139: not supported yet |
| a tuple goal closed by `simpa using`; `simpa only .. using` | accepts | 0 | 0, both accepted |
| funext; ext; `all_goals try assumption` | accepts | 0 | 0, all accepted |
| a theorem, `#exit`, a theorem | accepts | 0 | 0, only the first converted and accepted |
| `tests/convert/wrong/ctor.lean` | refuses | 2 | 4, nothing to check |
| `tests/convert/wrong/var_inst.lean` | refuses | 2 | 4, nothing to check |
| `tests/convert/wrong/rooted.lean` | refuses | 0 | 4, Lean's mismatch |

## What does not work, and what was not run

- A converted `split` with `rename_i` and `absurd`, or the `if h :` form (not isolated which), stops in `check`
  with "not supported yet": no verdict for that text.
- `rooted` is refused by `check`, not stopped by `convert`.
- A stopped theorem leaves an output file holding only a `\ not converted:` comment; `check` on it answers
  "nothing to check".
- The stop for a constructor name reads "a short name found through a namespace (protection unknown)"; it does not
  say "constructor".
- Not run by the checker: the `mutual`, `instance` and `attr_instance` wrong texts (run by
  `make reference-convert-hand` only), `case`/`next`, the recorded measures, the tier.
- Documentation: `docs/user/CONVERT.md` lists the new rows; the checker found no language-reference rows for
  `by-obtain[`, `by-ext` and `by-funext` with its search, and CONVERT.md does not say that a converted `split` can
  still stop in `check`.
