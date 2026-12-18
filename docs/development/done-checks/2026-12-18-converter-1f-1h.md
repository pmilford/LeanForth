# Done check: converter batches 1f to 1h, `bin/leanforth convert` (2026-12-18)

Independent done checker (Sonnet), on main 8ac2cb3a. Nothing in the repository was changed.

MIXED: works end to end for the cases run, not Done. The checker did not compare terms with
pinned Lean, did not run the Init measure or the tier, and found one claim worded too widely:
a theorem under `open X in` is parsed with X's scoped syntax but is still **not converted**.

Every run: `bin/leanforth convert --syntax tests/convert/init.syntax.ndjson --snapshot <Init
snapshot with equation data> --elab-data <format 4.5 data> FILE.lean -o FILE.lf`, then
`bin/leanforth check --snapshot .. --elab-data .. FILE.lf`, on pinned Gforth 1.0, one file at a
time.

## What differs from the claim

1. `open Nat in` and `open Int in` before a theorem: `convert` exits 2 with "not converted: a
   command before in (Lean.Parser.Command.open)". Only `parse` reads past it (below).
2. A named argument converts inside a tactic block (`exact Eq.symm (h := h)` becomes
   `_ _ _ h @ Eq.symm by-exact`, accepted); the same proof as a term stops with "a proof that is
   no tactic block", as docs/user/CONVERT.md says.
3. A false goal closed by `omega` in the checker's own file is not accepted with exit 2 ("not
   supported yet", error 99), where the repository's wrong twins get exit 4: "not accepted" is
   the exact word, not "refused".
4. A syntax data file of the older format in a local work folder makes `convert` stop with "the
   syntax data, line 1: code 7"; the tracked `tests/convert/init.syntax.ndjson` works.

## Cases

| Case | convert | check | Outcome |
|---|---|---|---|
| Hand files iff_symm_cases, eq_of_le_of_le, le_offset, length_set, pred_mul, sub_sub_right | 0 | 0 | each accepted |
| Their six `-wrong` twins | 0 | 4 | each "invalid: the LeanForth text was not checked" (errors 206, 660, 89) |
| Own: `omega` | 0 | 0 | accepted |
| Own: `cases h with \| intro` | 0 | 0 | accepted |
| Own: `generalize hb : b = c at h; omega` | 0 | 0 | accepted |
| Own: `induction n generalizing m with`, omega | 0 | 0 | accepted |
| Own: `exact Eq.symm (h := h)` | 0 | 0 | accepted |
| Own: the same as a term proof | 2 | not run | not converted: no tactic block |
| Own: `(x := 3)`, a name no binder has | 2 | not run | "a named argument no binder takes" |
| Own: `open Nat in` / `open Int in` before a theorem | 2 | not run | "a command before in" |
| Own: a false statement by omega | 0 | 2 | not accepted (error 99) |
| `private theorem` | 2 | not run | "a private theorem (Lean.Parser.Command.private)" |
| `ext` | 2 | not run | "a form with no row (Lean.Elab.Tactic.Ext.ext)" |
| `split` | 2 | not run | "a form with no row (Lean.Parser.Tactic.split)" |

`bin/leanforth parse --all` on a file with `open Int in` before a theorem exits 0 and reads
`-[3+1]` as Int's scoped notation; without the open the same text parses as another tree. No
form was dropped without a named reason, and no wrong text was written.

The checker did not verify which tactic each hand file uses.
