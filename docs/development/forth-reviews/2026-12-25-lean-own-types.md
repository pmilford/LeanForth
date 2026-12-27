# Review: Lean's own types in the kernel's exceptions, and no verdict on Lean's stand-in axioms

Commit range reviewed: `92dad95d9..774677944` (branch tr-status2, base tr-next2). Independent Forth and trust review, 2026-12-25.
Findings: 0 high, 1 medium (F1), 5 low (F2 to F6). An AI review; it replaces no review by a person.

## Verdict: FIX FIRST (F1, and the baseline of F2). Trust: nothing found that is silently wrong

- **Trust.** I found no file for which an exception or an answer now differs from pinned Lean's without a line that says so. Read against `type_checker.cpp` and `instantiate.cpp`, and
  tried on 900 generated terms (below). This is evidence, not a proof; what it does not cover is listed at the end.
- **Statuses.** Yes, a declaration that is really wrong can now be told as 2 (F1). A declaration that was not checked is never counted as accepted.

## Findings

**F1 (medium, status). A refusal that is certain is told as "not checked" when the declaration also names a stand-in.** `src/bridge/add-decl.fs`, `user-noted`, called by `failed`.
`failed` ends every refusal, so the terms are searched for a stand-in axiom also when the refusal has nothing to do with one, and its true reason is replaced in the report.

- Through the add (a copy of `tests/bridge/unsafe-imports.fs`, `l4` being a stand-in): a name that is already declared, a metavariable in the value, an unknown constant, an unsafe constant other than
  the stand-in. In each the type names `l4`. All four give `it uses 'l4', which LeanForth has not checked`, code 2. No verdict on `l4` can change any of them.
- In a whole file (`review-clone/probe/w2.lean`), base status 1, branch status 2:

  ```
  unsafe def foo : Nat := (fun (_ : Lean.Expr.FoldConstsImpl.State → Nat) => 3) (fun _ => 4)
  run_cmd liftCoreM <| addDecl <| .thmDecl { name := `wrong, levelParams := [], type := mkConst ``False,
    value := .letE `x (mkConst ``Nat) (mkConst `foo) (mkConst ``True.intro) false }
  ```

  base: `wrong: rejected: declaration type mismatch in declaration 'wrong'`; branch: `wrong: not supported yet by LeanForth: it uses 'foo', which LeanForth has not checked`.
  This one is a mismatch found by the kernel, where the stand-in could in general be the cause. Status 2 is defensible there, and the repair below keeps it.

Nothing is accepted wrongly: the status is never 0. Repair, tried in my clone (`.claude/work/status2/review-f1.patch`): ask for a stand-in only where the kernel itself refused, and where the count of
universe levels of the stand-in itself is wrong.

```forth
: user-told ( name -- ) dup undecided-as drop swap unchecked-text swap undecided! ;
: count-told ( e -- ) const-name dup stands-in? if user-told else drop then ;
\ found-exc:    2dup params# counts? 0= if over count-told params# count-exc exit then
\ verdict-exc:  if drop refused-exc user-noted else undecided-exc then ;
: failed ( exc -- exc false ) give-back false ;
```

With it the four cases above are code 1 with their own reason, `tests/bridge/unsafe-imports.fs` and `add-decl.fs` pass, and the file of `imported-unsafe-type-matched` gives the same report as before.
Add the four cases as tests, and a fault that puts `user-noted` back into `failed`. The fault `trs2-stand-in-user-rejected` needs its new text.

**F2 (low, but it stops the merge). The style ratchet fails:** `src/bridge/reduce.fs: globals 2 > 0`. Both are `import:` lines moved from `inductive.fs` (6 before, 3 now), so nothing was added.
Update `tests/forth-quality-baseline.json` in the reviewed commit, for both files.

**F3 (low). The builder of recursors reaches its limits in up to half as many reductions.** `src/bridge/inductive.fs`, `reduced`. The old loop counted an unfolding and the beta after it as one step,
the new one counts each. Measured on a chain of four definitions (`D4 a`, ..., `f a`): 5 steps before, 9 now. So `ib-step-most` (100,000) stands for about 50,000 such pairs, and the kernel is asked
(`ib-step-ask`, 1,000) after about 500. Results are the same otherwise, and past the limit the answer is "needs too many reductions", status 2: closed, never accepted.
Say it in the comment of the two constants, or double them. The commit calls the words moved, which is not quite so for this one.

**F4 (low, tests). Four of my nine planted faults survive:**

| Fault | Test file run | Missing test |
| --- | --- | --- |
| `user-noted` without its test for `exit-rejected` | unsafe-imports.fs | a user of a stand-in that is refused for a limit (code 3) keeps that code and reason |
| `undecided!` gives always 2, not the code of the first refusal | unsafe-imports.fs | a stand-in for a declaration that ran out of fuel (code 3), and a user of it |
| `undecided!` without `held-go` | unsafe-imports.fs | the leak of an earlier reason (`leaked-by`), or drop the `held-go` if no path has one |
| `pi-steps` 2 instead of 1000 | ask.fs | a type that shows its forall after more than two steps |

Caught: `guessed` that does not reset the flag, a lent name in an exception not told, `type-first` without the constructors, a binder's kind lost, reductions not counted.

**F5 (low, texts).**
- `src/bridge/guess.fs`, header: "State: one memo, binders-met" is no longer all; `type-reduced` is a second context record, read after the call.
- `src/bridge/ask.fs`, above `names-noted`: "the code that asked is the file's own and can look at them, so it counts" gives the reason for status 2, but the names that `names-lent?` finds are as visible
  to that code and get only the line, status unchanged. ELAB.md says so correctly. State in the comment why the two differ, or treat them alike.
- `docs/development/BRIDGE.md`, "Tests": `tests/bridge/reduce.fs` is not listed.

**F6 (low, cost). `kernel-unfolds` can cost about 20 s instead of 4 minutes, but only inside another case.** See question 5.

## The five questions

1. **Trust.** Compared by reading: `ensure_pi_core` with `whnf` and `whnf_core` (beta, let, mdata, delta), `infer_lambda`, `infer_let` with `mk_pi(..., remove_dead_let)`, `infer_app` when it checks, `cheap_beta_reduce`,
   `expr_eq_fn`. Points checked: `cheap_beta_reduce` once after the last binder of a kind, also with an `mdata` between binders; a dead `let` only; `headBeta` dropping an `mdata` between two `fun`s, as `whnf_core` does;
   a `let` variable at the head, a theorem, a projection and a recursor give no guess. A guess is used only if Lean's `==` finds it equal to the kernel's type but for the `mdata`, so a wrong one could differ in `mdata`, names
   and kinds alone. Lean's caches use the same `==`, which compares the contents of an `mdata`: they can lend names and kinds only, and both ways are told (`names-shared?`, `names-lent?`).
2. **`inductive.fs`.** Same results and outcomes; the count of steps differs (F3). `looked`, `at-levels`, `unfolded`, `let-in`, `redex?`, `first-args`, `walked` do what they did.
3. **Statuses.** F1. The other direction is sound: the new code changes the code and the reason of a refusal only, on the way out of a failed add. A question to the kernel, which has no declaration, passes
   `stand-in-noted` as an axiom without a name (`obj-tag` of a scalar) and finds none.
4. **Style, state, portability, tests:** below, F2, F4, F5.
5. **`kernel-unfolds`.** Its time is not its content: every case that reaches an Environment checks 8,000 to 9,000 imported constants. One `#eval` over 200 or over 700 generated terms took 232 and 235 s. The same steps in plain `IO`,
   over an Environment from `importModules`, took 217 s (8,224 constants). So no file of its own gets under a minute. Its text put into `kernel-types` (also status 0 and `same-output`), inside
   `namespace Unfolds`, with `Endo.{r}` since `u`, `v`, `w` are taken there: 274 s in all, status 0, output equal to pinned Lean's, no "can be another" line. `kernel-types` alone is recorded at 254 s. That is about 20 s for the same coverage.
   The case's `says` and `never` lines can go along unchanged.

## Reuse

Searched: LIBRARY_WORDS.md and all of `src/` for head reduction, beta, `headBeta`, `instantiateLevelParams`, `expr-instantiate1 lx-keep`, and the phrase `walk-new walk-nodes walk-partial`. `check-duplicates.py`: none new or grown.
`check-lib-callers.py`: clean. The branch removes copies: `walked` (moved to `replace.fs`) replaces three hand-written walks, `decl-first` the `-has?` words of `ask.fs`, `reduce.fs` serves `inductive.fs` and `guess.fs`. The walks left in `closure.fs`, `print.fs` and
`mdata.fs` set another field of the record first, so `walked` does not fit them. No finding.

## Forth style

`forth-metrics.py` on the 8 source files: 737 words, 62% of 1 to 2 lines, 38% of 3 to 5, none longer; no word without a stack comment; no line over 90 characters. `reduce.fs`: 12 words, no deep shuffles.
Module state: no new `VARIABLE` or `VALUE`; `type-reduced` is a context record, written by `guessed` and `as-pi`; `guesses` is a table filled while loading. No style finding beyond F2.

## What was run

- Private clone `.claude/work/status2/review-clone` (branch and base), seeds of `seed-format2`, Gforth 1.0.0, pinned Lean 4.35.0.
- **Generated terms:** `probe/fz.py`, nested lets, `have`s, `fun`s, mdata, definitions and reducible types with random names and kinds; each given to `addDeclCore` and `Kernel.check`, 200 and 700 terms. Equal to pinned Lean's text:
  356 of 400 answers and 1,184 of 1,400. Every other answer but one term has the type that LeanForth made (binders `x`, no mdata), in runs whose report has both lines. On the first 200 terms the base differs in 144 answers, the branch in 44.
  The one term, no. 415, has a name lent by Lean's cache; run alone, both trees tell it (`answered without binder names`).
- **Files in both trees:** `fz1`, `c415`, `w1`, `w2`. In the branch alone: `fz2` (with `--trust-imports`), `w3`, `q5`, `merged`.
- **Unit files:** 1.0.0: `reduce`, `unsafe-imports`, `add-decl`. The last two on the repaired text of F1, `unsafe-imports` also with the faults of F4. 0.7.3 (the wrapper `.claude/work/A/gforth073.sh`, `-r 1M -l 1M`): `reduce`, `unsafe-imports`, `inductive`, `ask`, all pass.
- `mutants.py --check`: 7,032 entries, 0 stale. Nine faults of my own (F4).

## Not run, not settled

- That each single answer with a made type is told: the report is one for the whole file, so the generated runs show it only for all of them together. The code that decides it (`made-lacks?`, `mdata-lost?`) is not changed by the branch.
- The generated terms have no universe parameters, projections, recursors or quotients, and no local context given to `Kernel.check`. Those were read only. `Kernel.whnf` and `isDefEq` were not generated either: their code did not change.
- The three files of Mathlib, `--all`, `module` files, the tier, the author's planted faults: taken from the author's notes or not looked at.

## Answers (branch tr-status2, 2026-12-25, 4d4be1139)

- **F1 repaired,** not quite as in the reviewer's trial. As there, `user-noted` is asked in `verdict-exc` alone, so what the audit finds keeps its reason and code 1. Two points differ:
  - A wrong count of universe levels is put down to the stand-in only when that has the type over `sorryAx`. With the declaration's own type `addAsAxiom` gives it the declaration's universe parameters too, so the count is wrong for both, and certain.
  - A kernel's refusal goes back to code 1 when its exception shows that the stand-in has no part in it: the two types that are apart are made of the imports' constants alone, without a variable and without `sorryAx` (`apart-for-sure?` in `fault.fs`, `reason-judged` in `ask.fs`).
  So `probe/w2.lean` is **1**: `True` and `False` are apart whatever `foo` is, and pinned Lean refuses the file too (it names the unsafe `foo`). Its opposite, an unsafe definition of type `foo = 3` by `rfl`, right in pinned Lean, stays 2.
  Tests: the four cases, both kinds of count, a declaration's, an argument's and a let's mismatch, and four mismatches that stay 2. Fault `trs2-certain-refusal-undecided` puts `user-noted` back into `failed`.
- **F2:** the baseline is updated for `reduce.fs` and `inductive.fs`.
- **F3 repaired:** `reduced` has its two loops again, so each count is the old one. The new test (`D4 a`: 5) passes on the source of `92dad95d9` as well.
- **F4:** three of the four have their test and a fault (`trs2-stand-in-code-always-2`, `trs2-stand-in-reason-kept`, `trs2-pi-steps-two`). The fourth, the test for `exit-rejected` in `user-noted`, is gone with the word's new place: a limit never comes there. Its test case is there all the same.
- **F5 repaired** in the three texts.
- **F6 repaired:** the case is in `kernel-types`, in `namespace Unfolds`, with its `says` and `never` lines.
- **Left:** a second add of the same name, tried only because LeanForth refused the first, is refused as "already declared", 1, as before the branch.

## Re-check (2026-12-25, `774677944..577c4962e`): GO

F1 to F6 are closed. No new finding of severity high or medium; one low remark, which needs no change.

**F1, the wider rule (`apart-for-sure?`, `reason-judged`, `count-noted`).** I found no declaration that pinned Lean accepts and that ends as rejected.

- By reading. The rule needs an exception with two types, both closed, without `sorryAx`, and of constants that the file's import gave (the same object in both Environments). An import cannot rest on a stand-in, which is made later.
  A stand-in has either the declaration's own type, so types are inferred as with the real constant and only a reduction can stop at it, or a type over `sorryAx`, which shows in the first mismatch it causes. A reduction that stops
  at a stand-in leaves its name in the type, or ends as "function expected" or "type expected", which have no two types: then it is 2. If the name is gone from both types, the reduction did not need its value, and Lean compares equal types.
  A wrong count of levels is certain when the stand-in has the declaration's own type: `addAsAxiom` gives it `levelParams` too (`Lean/AddDecl.lean`, 199-201).
- By generated files, in LeanForth and in pinned Lean: eight definitions without a verdict (a Nat, a Bool, a type, a family, one with a universe parameter, a pair of types, two over `sorryAx`), then unsafe definitions whose types reduce through
  them (`Nat.rec`, `Bool.rec`, projections, lets, applied `fun`s, `id`):

  | File | Declarations | Right in Lean | of these rejected | Wrong in Lean | told rejected / 2 |
  | --- | --- | --- | --- | --- | --- |
  | `probe/st1.lean`, new head | 400 | 344 | 0 | 56 | 4 / 52 |
  | `probe/st1.lean`, tr-next2 | 400 | 344 | 340 | 56 | 56 / 0 |
  | `probe/st2.lean`, new head | 700 | 233 | 0 | 467 | 30 / 437 |

  (The right ones that are not told as 2, 4 and 45, were accepted by the kernel here too.)
- By hand (`probe/w4.lean`, both trees): `Eq.refl` at `foo = 3`, an identity with a universe parameter, `Eq.rec` whose major premise needs `foo`, a list over a stand-in's type: accepted by Lean, 2 now, rejected in tr-next2.
  Wrong ones that do not depend on the stand-in, among them its own wrong count of levels: 1 in both.
- **Low, no change asked:** a real rejection is still told as 2 when a type names another constant of the file, though that has nothing to do with the stand-in (`x2`: `def N := Nat` in the type), or when the refusal has no two types
  (`x3`: `foo Nat.zero`, "function expected"). BRIDGE.md gives the rule. It is the safe side, and such a file has at least status 2 in any case.

**F2:** the ratchet holds. **F3:** the two loops are back; the new test pins 5 steps for the chain that I measured at 5 in tr-next2 and 9 at the reviewed head.
**F4:** the three faults are caught. The fourth guard is unreachable: `user-noted` is called only after `refused-exc`, where the code is `exit-rejected` (`call-start` or `own-exc` sets it), and `limited` and the stopped session leave before.
**F5:** the three texts are right. **F6:** `kernel-types` has every line of `kernel-unfolds`, but for `Endo.{r}`; its `says` and `never` lines went along.

**Run:** `ask`, `unsafe-imports`, `inductive`, `reduce` on Gforth 1.0.0 and 0.7.3, all pass; the 11 new faults, all caught; `mutants.py --check` 0 stale; duplicates none new; the files above, and `probe/m1.lean` with a `module` header.
**Not run:** the case `kernel-types` in its new form (I ran the same text at the reviewed head), the other corpus cases, `--all`, Mathlib, the tier. The generated files have no inductive or mutual declarations over a stand-in: these never reach the wider rule (`asks!` takes a declaration given alone).
