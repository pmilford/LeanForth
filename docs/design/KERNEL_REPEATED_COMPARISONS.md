# The kernel's repeated comparisons: slice plan (plan 9.4.9zzc)

**Status: put off (2026-12-25), not to be built as it stands.** Alone it makes all of Mathlib an estimated 3 % dearer, and the theorems it shortens
pass under the limit of 1,000,000,000 steps. Later both additions behind the threshold (failed pairs and the reuse of variables), or neither.

**The figures that decide it:** the finished Mathlib run's count of checks above 3 and above 30 million steps, their share of all its steps, how
many run out at the limit of 1,000,000,000, and then the steps of those same checks in a trial with both additions.

Design of 2026-12-25, no kernel code. The first form was reviewed that day (five medium findings, repaired); the order "Lean's way first", which
replaced the first form's, is **not reviewed yet**. The rule change and why it is sound: [ADR 0014, Amendment
12](../adr/0014-definitional-equality.md#amendment-12-failed-pairs-kept-after-leans-way-plan-949zzc-2026-12-25-proposed). This page is the plan:
words, tests, faults and order. The figures are in the amendment.

**What a user would get.** The Mathlib files that wait on `Polynomial.iterate_derivative_derivative_mul_X` or `PresheafOfModules.freeObj._proof_2`:
about 80 seconds for the theorem instead of 7 to 9 minutes. The report says of both that they were accepted in improved mode. All other dear
declarations (35 known in Mathlib) take up to 90 seconds longer; over all of Mathlib that is about 3 % more steps, not fewer. One option switches it
off.

**One slice, one verdict version (10).** It ends in `bin/leanforth check` and `bin/leanforth elab` running with it. The reuse of variables is
considered and put off (amendment, (i): idea, figures, four counterexamples); this page has no words or tests for it. If both are taken up, they
need this page and the threshold (3 million steps instead of 30?) worked out again.

**For the owner to decide, if it is taken up:** that it is on without a switch.

## Words

### Exist and are used unchanged

| Word | File | For |
| --- | --- | --- |
| `lf-pair@`, `lf-pair!`, `lf-pair-key`, `lf-cp-on?` | `kernel/caches.fs` | a table of pairs, closed terms only, only in a check with a typer |
| `lf-caches-clear`, `lf-caches-each` | `kernel/caches.fs` | emptying at a run's and a job's start |
| `lf-input-rollback`, `lf-env-begin-in`, `lf-env-limit` | `core/input.fs`, `kernel/environment.fs` | runs 2 and 3 from an empty candidate |
| `lf-check-kind-run`, `lf-check-over`, `lf-env-finish` | `kernel/check-declaration.fs`, `kernel/environment.fs` | one run, its memory limit, the end of the check |
| `lf-qk-other` | `kernel/defeq.fs`, a `defer` | where a test plants a false *no* |
| `lf-env-early?` | `kernel/environment.fs` | an end after which there is no further run |
| `memo@`, `memo!`, `memo-claim` | `lib/memo.fs` | the table; no new library word is needed |

### New or changed

| Word | File | What |
| --- | --- | --- |
| `lf-cache-apart` ( -- cache ) | `caches.fs` | the ninth table, pairs that `is_def_eq` answered *no* |
| `lf-ours!` ( flag -- ), `lf-ours?` ( -- flag ) | `caches.fs` | the switch, off in a new context |
| `lf-leaned!` ( -- ), `lf-leaned?` ( -- flag ) | `caches.fs` | this run used a kept *no* |
| `lf-ours-clear` ( -- ) | `caches.fs` | both off; called by `lf-check-begin` only. `lf-caches-clear` touches neither |
| `lf-apart-on?` ( -- flag ) | `caches.fs` | the table may be used: `lf-cp-on?`, `lf-ours?`, not eager |
| `lf-apart?` ( t s -- flag ) | `caches.fs` | the pair is in it, and then `lf-leaned!` |
| `lf-cq-store` | `caches.fs` | also keep a definite *no* |
| `lf-cq-quick` | `caches.fs` | after `==` and `m_success`, answer *no* from the table |
| `lf-lean-first`, `lf-ours-most` | `check-declaration.fs` | the constants `T` = 30,000,000 and `R` = 3,000,000; each context has them in its record, so that a test can set small ones (as `lf-meter-limit!`) |
| `lf-check-staged?` ( -- flag ) | `check-declaration.fs` | whether there may be three runs: the budget above `T`, caches on, no derivation log, not switched off |
| `lf-check-once` ( fuel ours? -- outcome ) | `check-declaration.fs` | one run: today's `lf-check-declaration` before its end, with this fuel; the switch set after `lf-check-begin`, and off again after `lf-check-over`, whatever the outcome |
| `lf-check-anew` ( fuel ours? -- outcome ) | `check-declaration.fs` | rollback, begin again, `lf-check-once` |
| `lf-check-ours` ( -- outcome flag ) | `check-declaration.fs` | run 2, and whether it stands: accepted and *leaned* |
| `lf-check-declaration` | `check-declaration.fs` | run 1; when it ended exhausted at `T` and not early, run 2; when that does not stand, run 3; then the end, as today |
| `lf-slot-improved`, `lf-slot-rests` | `environment.fs`, `env-publish.fs` | the label, and "depends on a labelled one", joined over the dependencies where the axiom bits are |
| two bits of `sl-marks`; `reach-dear` | `env-snapshot.fs`, `verdict-version.fs`, `env-import.fs` | the marks stored; reach: stored steps above `T`, or not known |
| the fuel count | `cli/check-run.fs` | for a labelled one `T` + run 2's; the steps lost in runs 1 and 2 apart |
| reports | `cli/check-json.fs`, `cli/tally.fs`, `cli/leanforth.fs`, `cli/elab.fs` | the label, `improved`, `restsOnImproved`, both counts; under `--resources` the declarations that began again and the steps lost |
| `--as-lean` (name to be settled) | `cli/` of `check` and `elab` | no second run; stored results with a mark are checked again |

Estimate: 45 lines in the kernel, 30 for marks, version and carrying, 40 for reports and the option; comments not counted. State: one table, a
switch and a flag in the record `lf-caches`, two limits in the check's record; all per context, nothing at module level.

## Tests

All with small `T` and `R` (from 1 to some thousands of steps), since no export under `tests/` needs 30 million.

| Class | Test | File |
| --- | --- | --- |
| Pass and fail | a pair kept is answered without a visit, both orders; a *yes* pair is not in it; a pair in both tables is a *yes*; a pair of one node is not looked up (counts) | `tests/core/check-declaration.fs` |
| Every outcome | unknown, exhausted, full, invalid and a doubt keep nothing | same |
| Eager | word level: with `lf-dq-eager` set, a pair in the table is compared again, and a *no* is not stored (no Lean theorem that needs this was found) | same |
| **The state machine** | a row for each cell of the amendment's table (c): the end of run 1, 2 and 3, which runs were made, with what fuel, outcome, steps, label, lookups, axioms, diagnostic | `tests/core/check-runs.fs` (new) |
| **The sweep** | over the exports of `tests/`, `T` = 1, 10, 100, 1,000, 10,000 and `R` = 0: every report is that of today's kernel, byte for byte: running out at `T` never becomes another answer | `tests/cli/test_leanforth.py` |
| **The rescue** | below: run 2 refuses a *right* declaration, run 3 accepts it | `tests/core/check-rescue.fs` (new) |
| Limits | `B` = `T`: one run; `B` = `T` + 1: run 2 has 1 step; a labelled one is accepted again with `--fuel` at its recorded steps | `tests/core/check-runs.fs`, `tests/cli/test_leanforth.py` |
| Switch and flag | *leaned* set in the first job of a block and still set after its last; the switch off after accepted, rejected, exhausted and full; both off after a THROW and the next `lf-check-begin`; *accepted* without *leaned* goes to run 3 | `tests/core/check-declaration.fs`, `check-block.fs` |
| Questions | a labelled declaration, then a question of Lean code (`ks-ask`) in the same context: the answer and steps of a session without the declaration | `tests/bridge/ask.fs` |
| Heartbeats | `maxHeartbeats` small enough for `B` ≤ `T`: today's message, one run | `tests/bridge/add-decl.fs` |
| Label | text and JSON of `check` and `elab`; the count; a dependent's mark, direct and through two steps, and none on a theorem that does not depend on it | `tests/cli/test_leanforth.py` |
| Off | `--as-lean` gives today's report, byte for byte; it does not take a stored result with a mark | same |
| Snapshots | the marks written and read; a changed mark refused; a snapshot of version 9: stored steps 30,000,000 carried, 30,000,001 and "not known" checked again | `tests/core/env-snapshot.fs`, `env-import.fs` |
| Too early | a run that began too early (`lf-env-early?`) in runs 1, 2 and 3 is made again by the scheduler, from run 1 | `tests/core/env-import.fs` |
| State | after a THROW in a comparison the next check meets empty tables; `--jobs 3` with a planted *no* gives the report of `--jobs 1` | `tests/core/check-declaration.fs`, `tests/cli/test_leanforth.py` |
| Memory limit | with `lf-meter-limit!` set so that Lean's caches fit and one new entry does not: run 2 is full, run 3 accepts, no label; full in run 1 is final; a table the heap refuses (`tests/support/alloc-fail.fs`) is a miss | `tests/core/check-declaration.fs` |
| Log | with the derivation log on: one run, every step logged | same |
| Regression | the polynomial theorem's shape in 30 lines of Lean, with a bound on its steps | `shared-depths.lean` P7, `FUEL_BOUNDS` |
| Random | below | `tests/cli/random_terms.py` (exists) |

**The rescue.** Run 3 exists for a declaration that is right and that run 2 refuses. No natural one is known, so the *no* is planted. The test sets
`lf-qk-other` to a word that, while the switch is on, answers every fifth question about two different nodes with *no* and sets the flag, as a hit
does; else it goes on to `lf-cq-quick`. With `T` = 100 steps and `R` = 10,000, over a list of exports in `tests/`, good and wrong:

- every verdict and axiom list is that of a run with `--as-lean`; the diagnostic, lookups and steps too where there is no label;
- at least one *accepted* declaration was refused by run 2, or the test has not reached what it is for.

The review ran this trick in its own clone for the first form's order, over 751 exports and 3,000 random equations, without a difference. The large
run, over every export and the random equations, is made once before the gate.

**Random equations against pinned Lean.** `tests/cli/random_terms.py` with `random-terms.lean`: 300 typed equations for each of four fixed seeds,
about 15 % of them wrong, with nested binders, beta, eta, unfolding and K below open binders. It is in the tree and in `make reference-cli` since
this branch; today's kernel agrees with Lean on all 1,200 (23 s). `--leanforth PATH` tries another build. The slice runs it with small `T`, also
with the planted *no*, and with 20 more seeds before the gate.

**Whole corpora, once, before the gate:** every export under `tests/` and all of `Init` with `T` = 1,000, the Mathlib slice of the study (38,163
declarations) with the real `T`, and the 100 files of `elab`: against `--as-lean`, equal reports but for labels and steps. On the slice also the
total of steps and the time: the amendment's estimate (d) is to be replaced by what was measured.

## Planted faults

| Name | Fault | Caught by |
| --- | --- | --- |
| `apart-never-kept` | the *no* is not stored | the step bound of P7 |
| `apart-keeps-unknown` | stored whatever the outcome | outcomes |
| `apart-keeps-doubt` | stored with a doubt noted | outcomes (the word called directly) |
| `apart-in-eager` | read in eager mode | eager |
| `apart-kept-in-eager` | stored in eager mode | eager |
| `apart-open-terms` | the key takes open terms | the pair test under two scopes |
| `apart-before-success` | asked before `m_success` | a pair in both tables |
| `apart-state-shared` | the switch or the flag a `variable`, not a field of the context's record | `--jobs 3` with a planted *no* |
| `leaned-never-set` | a hit does not set the flag | the state machine: no result of run 2 ever stands |
| `leaned-cleared-by-job` | `lf-caches-clear` clears the flag | switch and flag, a block |
| `switch-left-on` | off only where run 3 begins | switch and flag, after accepted |
| `switch-survives-begin` | `lf-check-begin` does not clear the switch | after a THROW; questions with the switch set by hand |
| `ours-on-for-questions` | the switch set in `lf-check-begin` | questions |
| `ours-first` | run 1 with the switch on | the state machine; the sweep |
| `refusal-stands` | a refusal of run 2 counts | the rescue |
| `ours-out-stands` | *exhausted* or *full* of run 2 counts | the state machine; memory limit |
| `third-keeps-switch` | run 3 with the switch on | the rescue |
| `third-short` | run 3 gets what the others left | the state machine, fuel |
| `anew-keeps-candidate` | no new beginning: an earlier run's lookups stay | the state machine, lookups |
| `second-over-budget` | run 2 gets `R`, not at most `B` − `T` | limits |
| `steps-without-first` | `T` left out of a labelled one's steps | limits, accepted again |
| `label-lost` | accepted by run 2 without the label | label |
| `label-not-stored` | the snapshot leaves the mark out | snapshots |
| `rests-not-joined` | the dependents' mark is not joined | label |
| `as-lean-takes-marked` | `--as-lean` takes a stored labelled result | off |
| `reach-by-outcome` | `reach-dear` does not look at the steps | snapshots |

## Order of work

0. The figures named at the top, and with them the decision: both additions, or neither. Nothing below starts before it.
1. The design with both, an independent review of the new order (amendment, (c) to (g)), and the owner's answer to the question above.
2. Tests of the words first, then the words, the faults, P7 with Lean.
3. Verdict version 10 with `reach-dear`, the golden snapshot fields written again, reports and option, `LANGUAGE_REFERENCE.md`, `BEYOND_LEAN.md`'s
   row to "built".
4. The corpora, the 100 files, Forth review, kernel review, the owner's yes.
