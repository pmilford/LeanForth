# Second look, 30 December 2026 (before the full run)

Read-only, Opus 5.6, high effort. Ranges: `6d729dce0..50a6f60a7` (tr-batch-5), `fad78e0a4..7729810d7` (tr-own-1), `b5ef0ecf9..94d454538`
(tr-second-proofs). The trust side of the last two is another reviewer's. Runs were on a private merge of all three, unless said otherwise.
**Findings: high 1, medium 1, low 4.** tr-batch-5: GO. tr-own-1: GO. tr-second-proofs: GO WITH CHANGES (K1, K2, K3).

## K1 (high: `pre-tier.sh`, "planted faults table", fails on it). tr-second-proofs leaves three older faults stale
`python3 scripts/mutants.py --check`: 3 stale. Counted on 94d454538 alone too; on b5ef0ecf9 each text is found once.
- `trlib1-goes-on-after-a-throw` (found twice) and the cause: `false tell  kss-ready? if cl-again then` now stands in `refused-one` and `second-told`
  (src/bridge/library-session.fs:98 and :127). One word makes the text single again:
```
: refusal-told ( name -- ) false tell  kss-ready? if cl-again then ;
: refused-one ( name -- ) 1 lib lib-refused +!  refusal-told ;
: second-told ( name flag -- ) if drop else refusal-told then ;
```
- `trlib1-refused-index-uncounted`: the text is now `seconds-checked else skipped+ then` (library-session.fs:132).
- `st-library-unread-passed`: the phrase now runs over two lines (src/cli/library.fs:92-93).

Tried: with the word above `tests/cli/library.fs` passes, and the three faults planted by their new texts are each caught.

## K2 (medium). tr-second-proofs: no test fails when the way back keeps what it saw (src/bridge/second-proofs.fs:131)
`comes-back?` empties `sp-seen` for each proof. Planted: made once and kept. `tests/cli/library.fs` still passes, and two wrong proofs are accepted.
Reproduction: `t1`, `t2`, `t3` proved rightly in one module; another module over it proves t1 by t2, t2 by t3, t3 by t1.
Right code: 3 refused. Planted: "2 accepted, 1 refused". `SmallRound`, a ring of two, does not show it.
Repair: a fixture with a ring of three beside `SmallRound` (tests/cli/olean-modules.lean:124), its test (three met, none accepted, three refused, each told), and the fault.

## K3 (low, reuse). `sp-seen` is a set of met numbers, written by hand over `/memo` (second-proofs.fs:58, 120)
`lib/duo.fs` has it: `duo-met?`, "made for what a walk over a graph remembers", used so by `bridge/replace.fs`.
```
  /duo +field sp-seen       \ the slots that the way back went through
: passed-by? ( d -- flag ) 0 sp sp-seen duo-met? ?room ;   \ true from the second time on
```
with `sp sp-seen duo-empty` in `comes-back?` and `duo-free` in `seconds-free`. Tried: the test file passes and the ring of three is refused.
`duo-empty` keeps a small table's memory, so a module with many second proofs allocates once.

## K4 (low). tr-batch-5: without seeds, `--all --separate` first says that the index is missing (src/cli/elab.fs:374)
`index-told` runs before the test that seeds were given. Without `--seeds` and `LEANFORTH_SEEDS`: "the seeds are read whole, which takes longer: there is no
index beside them; scripts/make-seeds.sh ...", then the true reason, "no seeds: give --seeds DIR". Status 4 either way. Repair, tried:
```
  final-run? el el-seeds 2@ nip 0= or if exit then  elab-loader index-tried ?dup if whole-said then ;
```

## K5 (low). The same word: the starting process holds the seeds for the whole list
Its peak was 45 MB at 6d729dce0 and is 285 MB now, measured twice on a list of one file; about 0.3 s of time, one pair of runs. The loader is made only to
learn why the index cannot be used, and I saw nothing that lets go of it. Not a reason to wait; a plan row, or free it if the loader has a word for that.

## K6 (low). The way back is native recursion over dependences (second-proofs.fs:123)
A chain of 20,000 theorems in one module, the last being the second proof, passes (5.0 s; b5ef0ecf9 takes 4.0 s on the same file without that check).
Not known beyond: at 80,000 both main and the branch were still checking after 58 s, so the depth was not reached. The header should state the limit.

# The answers to J1 to J6
| Finding | Verdict |
|---|---|
| J1, J3 | Repaired, by another way than mine. `check-duplicates.py` passes. Other seeds: said once on standard error, nothing in a file's text. K4 and K5 come from it |
| J2 | Repaired: `prop-type` used, `diag-table` has its reason; `--new-words` passes |
| J4 | Repaired as proposed, with a test and a fault that is caught |
| J5, J6 | Repaired; `tests/scripts/test_start_limit.py`: 11 tests pass |

`engine_itself` in tests/elab/elab_modules.py: right by reading. `gforth-strict.sh` writes standard error after the run, and the Makefile exports the real engine.
I did not run that test.

# Do the three fit together
- **Text:** tr-own-1 onto the batch: three conflicts of neighbours (Makefile, TESTING_STRATEGY.md, test-classes.ratchet: keep both). tr-second-proofs onto that:
  BEYOND_LEAN.md (keep the batch's longer BI-22 and the new BI-21) and the header comment of session.fs (keep `ks-run-quot` and `ks-run-apart`).
- **Meaning:** no conflict found. `run-in` is the same word in both and merges to one. The step's name, the number 2, is used by nothing else.
  `check --olean --session` uses neither the index nor kept proofs; `units-check.fs` and `settled.fs` work with the renamed `ks-slots#`.
- **Run on the merge:** `elab_ways.py` with the real seeds and their index: 9 files in 8 ways, 0 failures (270 s).

# tr-own-1 7729810d7
`group-audited` keeps its own loop rightly: with `ok-each`, which stops at the first failure, tests/bridge/session.fs fails (tried). The new `require` keeps to the
layers (`check-layers.py`). Its three faults are caught, and one of mine (`lf-env-span!` left out). No finding.

# Reuse
Searched: `LIBRARY_WORDS.md`, `src/lib`, `src/bridge`, `src/core` for sets of met numbers, walks, `ok-each`; the duplicate checks. Found: K1 (one phrase twice), K3.
`check-duplicates.py`, `--new-words --base b5ef0ecf9` and `check-lib-callers.py` pass on the merge.

# Forth style
`second-proofs.fs`: 29 words, 51% of one or two lines, 48% of three to five, none longer, none without a stack comment. The nine changed files: 1,284 words, one of
six lines (`planning-ended`, not changed here). One line over 90 characters (session.fs:533). New state: only the context record `sp`. The ratchet holds.

# Run and not run
- On 1.0.2, all pass: tests/bridge/session.fs, units-library.fs, ask.fs, quot-decl.fs, tests/cli/library.fs; tests/cli/elab.fs on gforth-fast; session.fs on 0.7.3.
  (tests/cli/library.fs needs Gforth 1.0 and says so.)
- The authors' faults: all 9 of second-proofs, 3 of tr-own-1, 5 of the answers: caught.
- Faults of mine in second-proofs.fs that no test sees, besides K2: `ks-deps` or `ks-looked` left out of the way back (one alone; I did not try both), `sd-own` kept
  after a refusal, the type's needs not asked, `sp-stands` kept over modules (I tried two modules that prove by each other: the same answer).
  I found no wrong verdict from these, but looked for one only in the last. `library-set` replaced by `user-set` in `ks-run-apart` is not seen either.
- Clean on the merge: `check-verdict-version`, `check-outcome-steps`, `test-classes`, `check-layers`.
- **Not run:** the tier, `pre-tier.sh` as a whole, `make cover-changed`, `elab_index.py`, `elab_modules.py`, tests/cli/test_olean.py, a whole library with `--session`.

# Answers (the author, 2026-12-30, branch `tr-repairs`)

K4 and K5 are tr-batch-5's. The rest, beside the trust review's A1 ([2026-12-30-repairs-trust.md](2026-12-30-repairs-trust.md)):

- **K1:** the three faults are planted at the moved text (ea89c65f4), each caught.
- **K2:** `SmallRing`, a ring of three over `SmallChain`: three met, three refused, each named; planted fault `second-way-kept`. (It
  does not use `t1` to `t3` of `SmallTwins`: the first `t3` is refused there.)
- **K3:** `sp-seen` is a `/duo`, asked by `duo-met?`.
- **K6:** the header says it. The same chain with a return stack of 128 KB: status 5, "internal fault: a Forth exception (THROW -5)".
- Of the reviewer's own faults that no test sees, `sd-own` kept after a refusal is planted now (`second-refused-slot-kept`), and `sp-stands`
  kept over modules is a question of names out of a module's reach: plan row 9.4.9zzzo.
