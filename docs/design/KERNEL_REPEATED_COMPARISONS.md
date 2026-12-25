# The kernel's repeated comparisons: slice plan (plan 9.4.9zzc)

Design of 2026-12-25, repaired after its independent review of the same day (five medium findings), no kernel code. The rule changes and why they are sound:
[ADR 0014, Amendment 12](../adr/0014-definitional-equality.md#amendment-12-failed-pairs-kept-and-variables-reused-plan-949zzc-2026-12-25-proposed).
This page is the plan: words, tests, faults and order. Measured with trial code in private clones; the figures are in the amendment.

**What a user gets.** The five Mathlib files that stop today on three theorems, and every file with a declaration of
that kind: the kernel's part of them takes seconds instead of 5 to 10 minutes. Nothing has to be switched on; one option of `check` switches it off.

## Slices

Each ends in `bin/leanforth check` and `bin/leanforth elab` running with it, and passes the kernel gate by itself.

| Slice | What | Settles |
| --- | --- | --- |
| R1 | Failed pairs kept, and the second check | the polynomial theorem and `freeObj._proof_2` |
| R2 | Variables reused | `instIsIsoIndCoimageImageComparison` (226 to 17.6 million steps); does not need R1's table, but its second check, switch and flag |

R2 starts only when R1 is on `main` and measured on the 100 files. It is the one that could make a false theorem valid if built wrongly.
If both reach `main` within days, one verdict version serves both, and the large seeds are rebuilt once.

**Open, for the owner:** the additions first, as planned here, or Lean's way first up to a number of steps (amendment, "Alternatives"). It changes
`lf-check-declaration` only; tables, switch, flag and tests stay.

## Words

### Exist and are used unchanged

| Word | File | For |
| --- | --- | --- |
| `lf-pair@`, `lf-pair!`, `lf-pair-key`, `lf-cp-on?` | `kernel/caches.fs` | a table of pairs, closed terms only, only in a check with a typer |
| `lf-cache-found`, `lf-cache-value!`, `lf-closed-id` | `kernel/caches.fs` | the table of variables, with the identity test |
| `lf-caches-clear`, `lf-caches-each` | `kernel/caches.fs` | emptying at a check's and a job's start |
| `lf-lctx-local`, `lf-dq-depth`, `lf-dq-subst` | `core/local-context.fs`, `kernel/defeq.fs` | a new variable; those open now |
| `lf-input-rollback`, `lf-env-begin-in`, `lf-env-limit` | `core/input.fs`, `kernel/environment.fs` | the second check from an empty candidate |
| `lf-qk-other` | `kernel/defeq.fs`, a `defer` | where a test plants a false *no* |
| `lf-short?`, `lf-env-early?` | `kernel/caches.fs`, `kernel/environment.fs` | ends after which there is no second check |
| `memo@`, `memo!`, `memo-claim` | `lib/memo.fs` | all tables; no new library word is needed |

### New or changed

| Word | File | What |
| --- | --- | --- |
| `lf-cache-apart` ( -- cache ) | `caches.fs` | R1: the ninth table, pairs that `is_def_eq` answered *no* |
| `lf-ours!` ( flag -- ), `lf-ours?` ( -- flag ) | `caches.fs` | R1: the switch of both additions, off in a new context |
| `lf-leaned!` ( -- ), `lf-leaned?` ( -- flag ) | `caches.fs` | R1: this check used an addition: set by a hit and by a reuse |
| `lf-ours-clear` ( -- ) | `caches.fs` | R1: both off; called by `lf-check-begin` only. `lf-caches-clear` touches neither |
| `lf-apart-on?` ( -- flag ) | `caches.fs` | R1: the table may be used: `lf-cp-on?`, `lf-ours?`, not eager |
| `lf-apart?` ( t s -- flag ) | `caches.fs` | R1: the pair is in it, and then `lf-leaned!` |
| `lf-cq-store` | `caches.fs` | R1: also keep a definite *no* |
| `lf-cq-quick` | `caches.fs` | R1: after `==` and `m_success`, answer *no* from the table |
| `lf-check-once` ( ours? -- outcome ) | `check-declaration.fs` | R1: the body of today's `lf-check-declaration` before its end; the switch set after `lf-check-begin`, and off again after `lf-check-over`, whatever the outcome |
| `lf-check-lean's?` ( outcome -- flag ) | `check-declaration.fs` | R1: whether the end stands without a second check |
| `lf-check-anew` ( -- outcome ) | `check-declaration.fs` | R1: rollback, begin again, `lf-check-once` with the switch off |
| `lf-cache-locals` ( -- cache ) | `caches.fs` | R2: the tenth table, (**closed** type, depth) to variable |
| `lf-local-key` ( type -- id depth true \| false ) | `caches.fs` | R2: by `lf-closed-id`: no key, hence no reuse, for a type with a loose bound variable |
| `lf-bd-spare` ( type -- fvar true \| false ) | `defeq.fs`, a `defer` set by `caches.fs` | R2: the variable kept for the key, unless it is open now; then `lf-leaned!` |
| `lf-local-open?` ( fvar -- flag ) | `defeq.fs` | R2: among the cells of `lf-dq-subst` below the depth |
| `lf-bd-push` | `defeq.fs` | R2: ask `lf-bd-spare` first |
| `check --as-lean` (name to be settled), two numbers of `--resources` | `cli/`, `check-run.fs` | R1: the switch off for a whole run, a setting of each context as `lf-meter-limit!` is; accepted with an addition, and checked twice |

About 60 lines for R1 (15 of them the option and the numbers) and 25 for R2, comments not counted. State: two tables, a switch and a flag in the record
`lf-caches`, which is per context; nothing at module level. Comments with a warning in `mixed-open.fs` (`lf-instantiate-scope`) and `defeq.fs`
(`lf-bd-open`): the scope form is wrong for a comparison's binders once variables are reused (amendment, (e)).

## Tests

| Class | Test | File |
| --- | --- | --- |
| Pass and fail | a pair kept is answered without a visit, both orders; a *yes* pair is not in it; a pair in both tables is a *yes*; a pair of one node is not looked up (counts) | `tests/core/check-declaration.fs` |
| Every outcome | unknown, exhausted, full, invalid and a doubt keep nothing | same |
| Eager | word level: with `lf-dq-eager` set, a pair in the table is compared again, and a *no* is not stored (no Lean theorem that needs this was found: amendment, (g)) | same |
| **The rescue** | below: a *right* declaration refused by the first check is accepted by the second | `tests/core/check-rescue.fs` (new) |
| Second check | a check that leaned on an addition and ends rejected runs twice; its verdict, diagnostic, steps, lookups and axioms are those of a check with the switch off. Once by a kept *no*, once by a reuse alone | `tests/core/check-declaration.fs` |
| Second check, not run | accepted; exhausted; full; *leaned* not set; begun too early (`lf-env-early?`) | same, and `tests/core/env-import.fs` |
| Switch and flag | *leaned* set in the first job of a block and still set after its last; the switch off after accepted, rejected, exhausted and full; both off after a THROW and the next `lf-check-begin` | `tests/core/check-declaration.fs`, `check-block.fs` |
| Questions | an accepted declaration, then a question of Lean code (`ks-ask`) in the same context: the answer and steps of a session without the declaration | `tests/bridge/ask.fs` |
| Reuse | two binders of one type in a row share a variable; two open at once do not; one of a type with a loose bound variable never does; a job's start forgets them | `tests/core/defeq.fs` |
| Reuse, the counterexamples | below | `tests/core/defeq.fs`, `shared-depths.lean` P7 |
| Interfaces | `elab` and `check` accept the three theorems' slice; `--as-lean` gives today's report, byte for byte; the two numbers of `--resources` | `tests/cli/test_leanforth.py`, a slice under `tests/cli/` |
| State | after a THROW in a comparison the next check meets empty tables; `--jobs 3` with a planted *no* gives the report of `--jobs 1` | `tests/core/check-declaration.fs`, `tests/cli/test_leanforth.py` |
| Memory limit | with `lf-meter-limit!` set so that today's records fit and one new entry does not: **full** with the limit's diagnostic, not checked twice, never rejected or accepted; with room for it accepted; a table the heap refuses (`tests/support/alloc-fail.fs`) is a miss and the verdict stands | `tests/core/check-declaration.fs` |
| Regression | the polynomial theorem's shape in 30 lines of Lean, with a bound on its steps | `shared-depths.lean` P7, `FUEL_BOUNDS` |
| Random | below | `tests/cli/random_terms.py` (exists) |

**The rescue.** The second check exists for a declaration that is right and that the first check refuses. No natural one is known, so the *no* is planted.
The test sets `lf-qk-other` to a word that, while the switch is on, answers every fifth question about two different nodes with *no* and sets the
flag, as a hit does; else it goes on to `lf-cq-quick`. Over a list of exports in `tests/`, good and wrong:

- every verdict, diagnostic, axiom and lookup is that of a run without the plant;
- a declaration that was checked twice has the steps of a check with the switch off;
- at least one *accepted* declaration was checked twice, or the test has not reached what it is for.

The review ran this trick in its own clone over 751 exports and 3,000 random equations without a difference. The large run, over every export and the random
equations, is made once before the gate.

**Random equations against pinned Lean.** `tests/cli/random_terms.py` with `random-terms.lean`: 300 typed equations for each of four fixed seeds, about 15 % of them
wrong, with nested binders, beta, eta, unfolding and K below open binders. It is in the tree and in `make reference-cli` since this
branch; today's kernel agrees with Lean on all 1,200 (23 s). `--leanforth PATH` tries another build: a trial with the key broken on purpose had 7 and 8 wrong theorems accepted
in the first two seeds. R1 and R2 each run it also with the planted *no* and with 20 more seeds before the gate.

**The counterexamples** if a reused variable stood for two things. Pinned Lean rejects each, and accepts its good twin:

1. both binders in one telescope: `(fun (x y : Nat) => x) = (fun (x y : Nat) => y)` by `rfl`; applied to 0 and 1 it proves `False`;
2. the inner binder below an argument, `fun x => f (fun y => x)` against `fun x => f (fun y => y)` with `f` a variable;
3. the inner binder in a comparison that K's rule begins (`Eq.rec` on `h x : (fun y => x) = (fun y => y)` below an outer `fun x`);
4. the block for the closed type: `mutual inductive I1, I2` with the parameters `(A : Prop) (h : @Eq (A → A → A) (fun x y => x) q) (B : Type) (k : @Eq (B → B → B) (fun x y => x) r)`,
   where `q` and `r` are `fun x y => x` in `I1` and `fun x y => y` in `I2`. In the first pair `x` and `y` are proofs and equal; in the second they are not. Good twins: `r` alike in both, with `q` alike or not.

All were run in pinned Lean and in the trial: source and results in `.claude/work/speed/steps/ce/` (local; `p7.lean`, `blk.lean`), to be copied into P7. Lean cannot export a block it
refuses, so the fourth is the export of its good twin with one argument changed.

**Whole corpora, once, before the gate:** every export under `tests/`, all of `Init`, the Mathlib slice of the study (38,163
declarations), and the 100 files of `elab`: with the additions against `--as-lean`, equal reports but for steps, and the mutated exports among them.

## Planted faults

| Name | Slice | Fault | Caught by |
| --- | --- | --- | --- |
| `apart-never-kept` | R1 | the *no* is not stored | the step bound of P7 |
| `apart-keeps-unknown` | R1 | stored whatever the outcome | outcomes |
| `apart-keeps-doubt` | R1 | stored with a doubt noted | outcomes (the word called directly) |
| `apart-in-eager` | R1 | read in eager mode | eager |
| `apart-kept-in-eager` | R1 | stored in eager mode | eager |
| `apart-open-terms` | R1 | the key takes open terms | the pair test under two scopes |
| `apart-before-success` | R1 | asked before `m_success` | a pair in both tables |
| `apart-state-shared` | R1 | the switch or the flag a `variable`, not a field of the context's record | `--jobs 3` with a planted *no* |
| `leaned-never-set` | R1 | a hit does not set the flag | the rescue |
| `leaned-cleared-by-job` | R1 | `lf-caches-clear` clears the flag | switch and flag, a block |
| `switch-left-on` | R1 | off only where a second check begins | switch and flag, after accepted |
| `switch-survives-begin` | R1 | `lf-check-begin` does not clear the switch | after a THROW; questions with the switch set by hand |
| `ours-on-for-questions` | R1 | the switch set in `lf-check-begin` | questions |
| `again-never` | R1 | the first rejection stands | the rescue |
| `again-keeps-switch` | R1 | the second check with the switch on | the rescue |
| `again-keeps-candidate` | R1 | no new beginning: the first check's lookups stay | second check, lookups |
| `again-when-short` | R1 | also after exhausted or full | not run |
| `again-old-fuel` | R1 | the second check gets what the first left | second check, steps |
| `reuse-unguarded` | R2 | the key without the depth, and no test | counterexamples 1 to 3, random |
| `reuse-open-unasked` | R2 | the test left out; the key keeps the depth | equivalent, by the argument in (e): the depth alone holds; recorded so |
| `reuse-open-type` | R2 | the key from `lf-term-identity`, not `lf-closed-id` | counterexample 4 |
| `reuse-other-type` | R2 | the key without the type | two binders of different types |
| `reuse-unmarked` | R2 | a reuse does not set the flag | second check, by a reuse alone |
| `reuse-across-jobs` | R2 | the table not emptied at a job's start | state |

## Order of work

1. R1: tests of the words first, then the words, the faults, P7 with Lean, `BEYOND_LEAN.md`'s row to "built".
2. Verdict version 10 with its entry `reach-all`, the pinned reports and golden snapshot fields written again, each change explained by steps only.
3. The corpora, the 100 files, Forth review, kernel review, the owner's yes.
4. R2 the same way (verdict version 11, or none of its own if R1 has not reached `main` before it).
