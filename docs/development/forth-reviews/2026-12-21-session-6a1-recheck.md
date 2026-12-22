# Re-check of the growing kernel input (tr-6a1-fix, c152c23a..0bf81d0c), 2026-12-21

**Verdict: may merge, from the kernel side, once the owner approves. No wrong acceptance found; B1 is closed.**
Four low findings; R1 should be fixed before `elab` uses the session. This is a review plus tests, not a proof. All work
in copies of the head; nothing in the worktree was changed.

## 1. Asking only what is new
**By reading, I believe the argument is right.** The one fact it rests on is that rule (iv) of a slot reads only
final slots below it (below its block's first), and that the two sets are equal there. Points I checked in the code:
- `kss-differ` compares up to the length of `like`; every set is made at rest, and the count only grows between sets, so `like` is
  never the longer one. Slots past its length are always asked.
- A clash of an old slot with a new one is found from the new one's side (`kss-alone?` walks the whole name chain).
- `like` is looked up by number in this session's list. Freed, never given, -1 or an address: treated as 0, or refused by `kss-add`.
- Names a type reserves (`T.rec`, `T.rec_k`, the four quotient names) are queries too, so rule (iv) of the later slot asks them.

**Random test (mine).** A family is up to 26 steps from the branch's fixtures, my old attacks and 368 files of
check-block-cases (blocks, nested, mutual, quotients, names that clash), added 14 to a session, each in a random admitted
set. After every add, six lists (shuffled, some with duplicates, split blocks or missing parts) went to `kss-set` twice: with 0, and with
a random `like` (admitted, newest, freed, not yet given, or -1).
- **819,000 comparisons (672,000 gforth-fast, 147,000 gforth): the two answers never differed.** About 555,000 lists were admitted.
- **What an admitted set means:** 13,048 admitted sets were each run again in a fresh session, their steps one after another. All steps
  were accepted in all but 9 sets. In those 9 a step was invalid: refused before any check. Four others of this kind, from a
  shorter run, I traced to `Quot.lift` added alone, whose type names `Quot`, which no step of that session declares (R4). No step was rejected.
- An earlier run of 4,800 such sets had 104 refused steps, because my steps still carried unused records (R4); I then removed
  those records. I traced one of the 104.
- No check read a slot that no recorded query had answered (the I2 counter stayed 0).
- The test can fail: without "back to the block's first", and with "one slot later", the quick answer differs; with rule (iv) off or its
  answers not compared, the re-run rejects steps. Rule (i) off changed nothing: in these families rule (iv) already refuses
  every such set, so rule (i) is a second defence.

## 2. The old attacks
`bad` with 0, -1, a number not yet given, a freed set and a set's address: invalid. In each branch's own set: rejected. The five
lists that join the branches, with either branch's set as `like`: invalid. A producer that frees its set: step invalid, nothing
added. One that calls `kss-add`, `kss-set`, `kss-ready`, `lf-feed-unstep` or `stage-unstep`: each refused. One that calls
`lf-input-rollback` takes its own new records away; the step is then invalid and the session usable. A session's input is not lent.

## 3. No check without a set once a step has grown the environment
Tried and invalid: `lf-env-step`, `lf-env-begin`, `lf-env-begin-in` and `lf-env-replaying` with 0. By reading: the
scheduler and the snapshot import begin through `lf-env-begin`. `lf-check-input` afterwards makes a *new* environment and checks all
slots in order; there the second `c`, `d2` and `bad` are rejected, and the session is no longer ready.

## 4. Rollback
4,000 random steps of 18 kinds (accepted, rejected, unsupported, invalid, starved of fuel or heap), 48 refused for heap: every other step
gave the outcome, lookups, dependencies, axioms and fuel of a fresh session. M1 is gone. After unsupported and unknown the next step works.
`kss-set` with each heap request refused: full, then accepted. Level generation: read, and exercised by steps with universe parameters.

## 5. The earlier findings
B1, M1, L1, L3 (K14) and K3: fixed. 345 of the 346 exports run one step at a time could be compared: 341 equal the whole run, the
recursor-left-out files among them; the other 4 are R2 and R3. **K4 and K17: the "unreachable" arguments hold**, by
reading: a set is made only at rest and the input never becomes shorter with the environment still current; the slots a set shows are
final (base) or accepted.

## 6. The Forth fixes
Diff read (marks record, `each-down`, `bits-agree`, `lf-looks-same`, `feed-renew` moved before the expressions, step
numbers): no new fault seen. Ordinary runs: 90 exports against 9b6ba52f, JSON reports equal apart from times and memory, 30 with `--jobs 2`.

## Findings (all low, all fail closed)
- **R1. A throw in the check of a single declaration does not break the session at once.** `kss-ready?` stays true and
  `kss-set` still admits sets. The next add is invalid but leaves a slot, and only then is the session broken (run). The
  header says "invalid from then on". The branch's test uses a block, whose second member breaks it. The context is spent, so nothing
  can be accepted; a new session in it cannot be made ready either. Fix: `lf-env-spent? 0=` in `kss-ready?`, with a test of one declaration.
- **R2. A user of an unsupported or unknown declaration is *rejected* in a session**, where a whole run says unsupported or
  unknown (kinds.ndjson, 10 slots; two after.b3-swapped files), because a set holds only accepted slots. `elab` must
  not report status 1 ("Lean rejects it too") for it: 6a2 has to remember failed constants, as slice K section 4 plans. Document it.
- **R3. The name of a skipped (unsafe) declaration can be declared again** (unsafe.rec-name-before-block-holding-it: the whole run
  rejects the later block). Not unsound, since no set holds the unsafe one. Lean's elaborator refuses the name earlier. Document it.
- **R4. A step is refused for an unknown constant in a record its declaration never uses.** Producers must write only
  what the declaration reaches. One sentence for the header and 6a2.

## Not run
Any tier, `make test`, the branch's own tests and 351 faults, pinned Lean, Init, Mathlib, a session over an Init snapshot, the omega closure,
Gforth 0.7.3, the timings of the fix report. Attack programs (temporary, not kept): fam4.py, fam5.py, mf.py, mf2.py, sw3.py, ord3.py and `rk3/tests/core/` rnd2, rnd3, x1, x2, x3, y3, y6 (.fs).

## For the owner
1. The false statement I got accepted last time is now refused, and so is every variation I tried.
2. The short cut that let it through is gone; every check now needs a list of earlier declarations that passed the test.
3. The new worry was speed: the test looks only at the new part of a list. I read the argument and believe it is right.
4. I also compared the quick test with the full test 819,000 times on random cases. They never disagreed.
5. I re-ran 13,048 allowed lists from scratch. No step was rejected; in 9, a step could not be read on its own.
6. Ordinary checking gave the same reports as before on the 90 files I compared.
7. Four small matters remain. None can make a false statement pass; one should be fixed before the next slice uses this.
8. It is tested and reviewed, not proved, and it has not yet run on a real Lean file or on Init.

## Outcomes (branch tr-6a1-fix after the merge of main d5c2b123, 2026-12-21; not read by the reviewer)

- **R1 fixed**: `kss-ready?` asks that the context is not spent (`kss-sound?`), so a throw in the check of one declaration
  breaks the session at once; `tests/core/session-sets.fs`, fault `session-ready-spent`. The other way a session breaks, a
  check that cannot end because its own word freed the set, has a test too, fault `session-check-fault-ignored`.
- **R2, R3, R4 documented** for the caller: ADR 0012 Amendment 3 (Limits) and the header of `src/kernel/env-session.fs`.
- **The nine refusals traced** (section 1). The implementer replayed the two runs that held them (4,200 and 5,819 sets, the same counts as
  recorded) with the stage's reason printed. They are nine refused *steps*, in seven sets (two sets have two). All nine are
  quotient records: `Quot.lift` (5), `Quot.mk` (3), `Quot.ind` (1), refused as "unknown constant": the record names
  `Quot` (once `Quot.mk`), which no step of the fresh session had declared. **The refusal is right**: an export without the record is refused the same way.
  In the first session another branch had declared `Quot`, so the name was known and the record was accepted in a set without it.
  That is right too: any one quotient record holds all four names, as Lean's one `quotDecl` does. Tried: a
  user's `def Quot` is rejected in the set {`Eq`, `Quot.lift`} and accepted in {`Eq`}.
