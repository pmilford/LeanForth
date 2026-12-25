# The kernel's repeated comparisons: slice plan (plan 9.4.9zzc)

Design of 2026-12-25, not reviewed, no code. The rule changes and why they are sound:
[ADR 0014, Amendment 12](../adr/0014-definitional-equality.md#amendment-12-failed-pairs-kept-and-variables-reused-plan-949zzc-2026-12-25-proposed).
This page is the plan: words, tests, faults and order. Measured with trial code in private clones; the figures are in the amendment.

**What a user gets.** The five Mathlib files that stop today on three theorems, and every file with a declaration of
that kind: the kernel's part of them takes seconds instead of 5 to 10 minutes. No command changes, no switch.

## Slices

Each ends in `bin/leanforth check` and `bin/leanforth elab` running with it, and passes the kernel gate by itself.

| Slice | What | Settles |
| --- | --- | --- |
| R1 | Failed pairs kept, and the second check | the polynomial theorem and `freeObj._proof_2` |
| R2 | Variables reused | `instIsIsoIndCoimageImageComparison` (226 to 17.6 million steps); does not need R1's table |

R2 starts only when R1 is on `main` and measured on the 100 files. It is the one that could make a false theorem valid if built wrongly.

## Words

### Exist and are used unchanged

| Word | File | For |
| --- | --- | --- |
| `lf-pair@`, `lf-pair!`, `lf-pair-key`, `lf-cp-on?` | `kernel/caches.fs` | a table of pairs, closed terms only, only in a check with a typer |
| `lf-cache-found`, `lf-cache-value!`, `lf-closed-id` | `kernel/caches.fs` | the table of variables, with the identity test |
| `lf-caches-clear`, `lf-caches-each` | `kernel/caches.fs` | emptying at a check's and a job's start |
| `lf-lctx-local`, `lf-dq-depth`, `lf-dq-subst` | `core/local-context.fs`, `kernel/defeq.fs` | a new variable; those open now |
| `lf-input-rollback`, `lf-env-begin-in`, `lf-env-limit` | `core/input.fs`, `kernel/environment.fs` | the second check from an empty candidate |
| `lf-short?`, `lf-env-early?` | `kernel/caches.fs`, `kernel/environment.fs` | ends after which there is no second check |
| `memo@`, `memo!`, `memo-claim` | `lib/memo.fs` | all tables; no new library word is needed |

### New or changed

| Word | File | What |
| --- | --- | --- |
| `lf-cache-apart` ( -- cache ) | `caches.fs` | R1: the ninth table, pairs that `is_def_eq` answered *no* |
| `lf-apart-keep?` ( -- flag ) | `caches.fs` | R1: the table may be used: `lf-cp-on?`, switched on by the check, not eager |
| `lf-apart?` ( t s -- flag ) | `caches.fs` | R1: the pair is in it; a hit sets `lf-caches-leaned` |
| `lf-cq-store`, `lf-cq-visit` | `caches.fs` | R1: also keep a definite *no*; answer from the table |
| `lf-apart!` ( flag -- ), `lf-apart-leaned?` ( -- flag ) | `caches.fs` | R1: the switch, off by default; whether this check used a kept *no* |
| `lf-check-once` ( -- outcome ) | `check-declaration.fs` | R1: the body of today's `lf-check-declaration` before its end |
| `lf-check-lean's?` ( outcome -- flag ) | `check-declaration.fs` | R1: whether the end stands without a second check |
| `lf-check-anew` ( -- outcome ) | `check-declaration.fs` | R1: rollback, begin again, `lf-check-once` with the switch off |
| `lf-cache-locals` ( -- cache ) | `caches.fs` | R2: the tenth table, (type, depth) to variable |
| `lf-bd-spare` ( t s type -- fvar true \| false ) | `defeq.fs`, a `defer` set by `caches.fs` | R2: a variable that passes both tests of the amendment |
| `lf-local-open?` ( fvar -- flag ) | `defeq.fs` | R2: among the cells of `lf-dq-subst` below the depth |
| `lf-names-local?` ( node fvar -- flag ) | `caches.fs` | R2: the variable occurs in the node; the eleventh table remembers answers |
| `lf-bd-push`, `lf-bd-bind` | `defeq.fs` | R2: ask `lf-bd-spare` first |

About 45 lines for R1 and 45 for R2, comments not counted. State: three tables and two flags in the record `lf-caches`,
which is per context; nothing at module level. `lf-names-local?` is a walk with a memo: before writing it, look again at
`lib/walk.fs` (its loop and stack serve) and at `lf-fv-run` in `caches.fs`, the same walk for another question; the two should
share their loop.

## Tests

| Class | Test | File |
| --- | --- | --- |
| Pass and fail | a pair kept is answered without a visit, both orders; a *yes* pair is not in it | `tests/core/check-declaration.fs` |
| Every outcome | unknown, exhausted, full, invalid and a doubt keep nothing | same |
| Eager | word level: with `lf-dq-eager` set, a pair in the table is compared again, and a *no* is not stored (no Lean theorem that needs this was found: amendment, (g)) | `tests/core/check-declaration.fs` |
| Second check | a check that used a kept *no* and ends rejected runs twice; its verdict, diagnostic, steps, lookups and axioms are those of a check with the switch off | `tests/core/check-declaration.fs` |
| Second check, not run | accepted; exhausted; full; no kept *no* used; begun too early (`lf-env-early?`) | same, and `tests/core/env-import.fs` |
| Reuse | two binders of one type in a row share a variable; two open at once do not; a job's start forgets them | `tests/core/defeq.fs` |
| Reuse, the counterexample | below | `tests/core/defeq.fs`, `shared-depths.lean` P7 |
| Interfaces | `elab` and `check` accept the three theorems' slice; questions of Lean code (`ks-ask`) answer as with the switch off | `tests/bridge/ask.fs`, a slice under `tests/cli/` |
| State | after a THROW in a comparison the next check meets empty tables; both contexts of a parallel run keep their own | `tests/core/check-declaration.fs`, `tests/cli/leanforth.fs` (`--jobs`) |
| Resources | a table refused by the heap or the check's memory limit is a miss, never a verdict | `tests/core/check-declaration.fs` |
| Regression | the polynomial theorem's shape in 30 lines of Lean, with a bound on its steps | `shared-depths.lean` P7, `FUEL_BOUNDS` |

**The counterexample** if two binders open at once shared a variable: `fun (x y : Nat) => x` against
`fun (x y : Nat) => y`. With one variable for both, the bodies become the same term and the comparison answers *yes*. As a
theorem, `(fun (x y : Nat) => x) = (fun (x y : Nat) => y)` by `rfl`; applied to 0 and 1 it proves `False`. Pinned Lean rejects it
and so must we. The forms:

1. both binders in one telescope (above);
2. the inner binder below an argument, `fun x => f (fun y => x)` against `fun x => f (fun y => y)` with `f` a variable, and in a
   comparison that K's rule begins (`Eq.rec` on `h x : (fun y => x) = (fun y => y)` below an outer `fun x`);
3. a planted stale variable: the unit test puts a variable into the table by hand, then opens a binder whose body
   names it; a fresh variable must be made.

Forms 1 and 2 were run in pinned Lean and in the trial, with good twins: source and results in `.claude/work/speed/steps/ce/`
(local), to be copied into P7. Forms 1 and 2 need the open test, form 3 alone the occurrence test.

**Against pinned Lean.** `shared_depths.py` runs Lean 4.35.0 on each row, good and wrong. For wrong proofs at scale: the
mutated exports of the existing comparisons, run with the switch on and off, must give the same report but for steps, and
the number of second checks must be above 0, or the comparison has not reached them.

**Whole corpora, once, before the gate:** every export under `tests/`, all of `Init`, the Mathlib slice of the study (38,163
declarations), and the 100 files of `elab`: equal reports but for steps.

## Planted faults

| Name | Slice | Fault | Caught by |
| --- | --- | --- | --- |
| `apart-never-kept` | R1 | the *no* is not stored | the step bound of P7 |
| `apart-keeps-unknown` | R1 | stored whatever the outcome | outcomes |
| `apart-keeps-doubt` | R1 | stored with a doubt noted | outcomes (the word called directly) |
| `apart-in-eager` | R1 | read in eager mode | eager, word level |
| `apart-kept-in-eager` | R1 | stored in eager mode | eager, word level |
| `apart-open-terms` | R1 | the key takes open terms | the pair test under two scopes |
| `apart-on-for-questions` | R1 | the switch on by default | `tests/bridge/ask.fs` |
| `again-never` | R1 | the first rejection stands | second check |
| `again-keeps-table` | R1 | the second check with the switch on | second check |
| `again-keeps-candidate` | R1 | no new beginning: the first check's lookups stay | second check, lookups |
| `again-when-short` | R1 | also after exhausted | not run |
| `again-old-fuel` | R1 | the second check gets what the first left | second check, steps |
| `reuse-unguarded` | R2 | the key without the depth, and no test | counterexamples 1 and 2 |
| `reuse-open-unasked` | R2 | the open test left out, key without the depth | counterexample 1 |
| `reuse-stale` | R2 | the occurrence test left out | counterexample 3 |
| `reuse-other-type` | R2 | the key without the type | two binders of different types |
| `reuse-across-jobs` | R2 | the table not emptied at a job's start | state |

## Order of work

1. R1: tests of the words first, then the words, the faults, P7 with Lean, `BEYOND_LEAN.md`'s row to "built".
2. Verdict version 10 with its entry `reach-all`, the pinned reports and golden snapshot fields written again, each change explained by steps only.
3. The corpora, the 100 files, Forth review, kernel review, the owner's yes.
4. R2 the same way (verdict version 11).
