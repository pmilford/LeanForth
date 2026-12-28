# Review: speed steps 5 (branch tr-speed-5)

Range reviewed: `5ea235216..1af5228f4` and `7f1b38422..a79a5fa2f` (commits `1af5228f4`, `e5c901ad6`, `a79a5fa2f`; the merges between them not reviewed).
Findings: 0 high, 3 medium, 2 low. Verdict: **GO WITH CHANGES**.
Reviewer: independent Forth reviewer (Opus 5.6, high effort). An AI review does not replace the owner's approval where the review gates ask for it.

## Answers to the questions

**Can the input change unseen while the stamp is held?** By the program's own code: I found no way. By a fault of ours or a writer of memory inside the bracket: yes, and the two "questions at the end" do not catch all of it (M2, M3). In every case I tried, the user got a refusal and no wrong verdict.

| Attack | Result |
| --- | --- |
| code of the file, a question of the file's code | not reached. My own closure over the sources (all definitions of a name together, so too large: 754 words for the replay, 556 for the walk, the table `lf-replays` included) meets no word that resets, opens, steps, rolls back or poisons a store or the input, or that makes, grows, frees, chooses, begins or publishes an environment. The design's own counts, 582 and 241, were not reproduced |
| nested check, view, clear, second replay | each starts by erasing the candidate, so the stamp falls; what follows asks in full (read; the author's tests run) |
| re-entry of `lf-env-steady` | the inner one leaves the stamp to the outer; my fault `steady-nested-drops` is caught |
| second environment, same address again | identity and fingerprint are compared too; my faults on each are caught |
| THROW | dropped by `finally` (tests run) |
| EXIT past the end | not possible: an `exit` leaves only the word that was given |
| Ctrl-C | dropped, but for two windows of a few instructions (L1) |
| copy of the process | by reading: `elab --all` copies only at rest, never inside a bracket |
| tasks | by reading: the stamp is in the context's own record, and a replay is refused inside a job |
| memory freed and used again | only the look-up list, name tables and elab's own tables grow (read) |
| the staged reader's temporary terms | not reached by either bracket (closure) |

**Does it fall on every path?** Yes: return, THROW, failed full check (never set), clear inside. L1 is the exception.
**Is there a third caller?** No. `kss-same` and `slots-walk` are the only two; the stamp is read only by `lf-env-held?`.
**Outside the bracket, is what the check protects against still found as before?** Yes. The stamp is 0 there and each read runs the full check. The one weaker place outside is the admission of a visible set right after a replay (M2). As since slice 1, a writer that can write the stamp's own cell can defeat it.
**(c): does anything that decides read the counters?** No. `htab-finds`, `htab-compared` and `htab-stats` are read in tests, benches and measuring tools only.
**"Verdict version kept":** true for both commits. An outcome of the replay can differ only after memory was damaged, never by an input.
**(a):** my findings on tr-speed-4 are closed; I ran the eight `rx-*` faults again and all are caught.

## Findings

### M1 (medium). `make test-environment` fails on the head
`tests/core/words-in-place.fs` (its `placed @ 854 <` test), cause `src/lib/htab.fs:116`. Commit `a79a5fa2f` turned `htab-tally` from `macro:` into a called word, so 853 words are in place and the test demands 854. Counted at four commits: 854, 854, 854, 853.
Run: `gforth --no-dynamic tests/core/words-in-place.fs`, exit 1, three times out of three.
Repair: `htab-tally` is not in the product's path any more, so set the floor to 853 and say why in its comment.

### M2 (medium). A broken environment is no longer refused by the replay
`src/kernel/env-session.fs:311-314`. The question at the end, `lf-input-rollback`, checks the input. The full check also covers the environment (two pools, length, identity against the serial), and nobody asks for that after the bracket. With a break planted in the middle of the replay of slot 6:

| Broken inside | base `7f1b38422` | head |
| --- | --- | --- |
| declaration pool, look-up pool, identity serial | invalid | **ok** |
| environment's length, a term store's seal | invalid | invalid |

`kss-set` then admits the whole set when the slot is its last. The next replay, view and check are refused, so no wrong verdict followed. But `docs/design/KERNEL_VALIDITY_CHECKS.md:404,415` says that such a break is seen at the end, and it is not.
Repair, tested (session-refusals, session-sets and env-session pass; no measurable work, `lf-env-live?` compares a few cells):

```forth
: kss-back ( outcome -- outcome' )
  lf-env lf-env-live? flag>outcome outcome-and
  lf-env-clear lf-input-rollback outcome-and ;
: kss-same ( d vset -- outcome )
  over lf-env-first-of swap lf-env-replaying ok-then? 0= if exit then
  lf-env lf-env-slot ['] kss-replayed lf-env-steady  kss-back ;
```

Tests for `session-refusals.fs`, which fail on the head and pass with the repair (`seal-flip` is in store-faults.fs), and a planted fault that leaves the new line out:

```forth
: pool-flip ( -- ) lf-env lf-env-pool seal-flip ;
: breaks-pool ( name -- ) lf-env-current? if pool-flip then the-asker execute ;
T{ ' same-6 ' breaks-pool replay-by pool-flip same-6 -> outcome-invalid outcome-ok }T
```

The same with `lf-env-serial`.

### M3 (medium; the behaviour is older than the branch, the argument is new). The walk's question at the end answers "proved" when the slot cannot be read
`src/cli/elab.fs:474-476`, `src/cli/tally.fs:80-81`. The design (line 415) says that no verdict rests on the stamp alone, because `decl-axioms-agree` asks again. `decl-axioms` gives 0 bits for a slot that cannot be read: `decl-unread` throws only for one that reads as accepted, and with a broken input none does. The axioms named are then 0 bits as well, the two agree, and 0 bits mean "proved".
Shown: a term seal, pool or serial broken inside the walk, for a declaration that rests on two unlisted axioms. `proved?` gives false when sound and **true** when broken, on the base and on the head alike.
Consequence today: none for the user. The report asks `proved?` or the axioms again, that call throws, and text and JSON both end with "internal fault; nothing of the file counts", status 5 (run with a term seal, on both commits). That rests on the order of the report's calls, not on the question the design names.
Repair, tested (`proved?` throws -4135 in all three cases; `tests/cli/elab.fs` passes):

```forth
: proved? ( d -- flag )
  dup ['] axioms-under decl-axioms-agree ?listed
  trusting? if seen-proved? else lf-env-axioms ?listed lf-env-unproved 0= then ;
```

Test gap: `tests/cli/elab.fs:431` breaks the input after the walk and is answered by the first line of `axioms-under`, not by the question at the end. Add a case with the break inside the walk, and correct line 415.

### L1 (low, by reading, not reproduced). Ctrl-C can leave the stamp held
`src/kernel/environment.fs:803-805`. `lf-env-hold` runs before `finally` has set its `catch`, and the release runs after that `catch` has ended. An interrupt in either window leaves the stamp. In `elab` the interrupt ends the run, so nothing reads it afterwards; a longer-lived caller would keep it until the next clear. Repair for the first window (not run):

```forth
: lf-env-held-run ( i*x xt -- j*x ) lf-env lf-env-hold execute ;
: lf-env-steady ( i*x xt -- j*x )
  lf-env lf-env-held? if execute exit then
  lf-env-ours if drop ['] lf-env-held-run ['] lf-env-let-go finally else execute then ;
```

The second is a property of `finally` for all its users; a sentence in the design is enough.

### L2 (low, older than the branch). Nothing tests that a replay leaves no snapshot
`src/kernel/env-session.fs:314`. With `lf-env-clear` left out, environment, session-refusals, session-sets, env-session, session-room, session-random and context-move all pass. This test catches it (tried): `T{ same-6 5 lf-env-readable -> outcome-ok false }T`.

## Tests and planted faults

My own 11 faults: 8 caught. The survivors: `replay-no-clear` (L2); `walk-no-stamp`, which costs time only; `held-any-env` (the address not compared), where identity and fingerprint still decide, so I take it for equivalent.
Coverage classes missing for (b): the environment's own facts broken in the replay (M2), a break inside the walk (M3).

## Reuse

Searched: LIBRARY_WORDS.md and `src/` for a word that holds something while another runs (`finally`, `during`, the save-and-restore phrases in session.fs), all users of `lf-cand-held`, `lf-env-hold`, `lf-env-unhold`, `lf-env-steady`, and of the table counters. `lf-env-steady` is built on `finally`, as it should be; staged.fs's pairs now use duo.fs. `check-duplicates.py`: none new or grown. `check-lib-callers.py`: clean. No finding.

## Forth style

`forth-metrics.py` over the six files: 909 words, 61 % of 1-2 lines, 38 % of 3-5, 3 of 6-10, none longer; no missing stack comment; no line over 90 characters. No new `VARIABLE`, `VALUE` or written table: the stamp is a field of the context's record. `htab-find` has 8 lines, two of them the conditional counts; acceptable. No style finding. Layers, portability, document links and verdict version pass.
`check-forth-quality.py --strict` passes with the row in LOG-row.md added.

## Run and not run

Run in a private clone, Gforth 1.0 `gforth`: words-in-place, environment, session-refusals, session-sets, env-session; lib htab, htab-counted, memo, duo; bridge staged, inner, compare; cli/elab. `elab --all --compare-all` with gforth-fast on Mathlib/Logic/Pairwise.lean and Relator.lean, base and head: status 0, 53 declarations accepted, the reports equal but for times.
Not run: gforth-fast and 0.7.3 for the unit tests, `make tier`, `cover-changed`, the author's 8 `st-*` faults, the author's 47 files and 7,498 constants, a real Ctrl-C, a check with several tasks, a comparison of my own of kernel verdicts on exports.
The probes are beside this report in `probe/` (`replay.txt`, `walk.txt`, `run-walk.sh`, `own.py`, `reach.py`, `repair.py`, `fix.py`); they expect a clone at `clone/`.

## Answers (2026-12-28, the author)

- **M1.** The floor is 853, and the test names the word that left (`htab-tally`, used by tests and benches alone since a79a5fa2f).
- **M2.** Repaired as proposed (`kss-back`); tests for the pool and the serial in `session-refusals.fs`, fault `st-replay-env-unasked`.
- **M3.** Repaired where the 0 came from, not in `proved?`: `decl-axioms` (`src/cli/tally.fs`) now throws (-4135) for a slot of an environment that this
  context cannot read, so every report that goes through it fails closed (`check`'s text, JSON and counts, `print`, `elab`). 0 is left for a slot that a sound environment
  says is not accepted. All readers of the bits were read. One more told too little: the report of `check --olean` over a library (`src/cli/library.fs`) passed over
  slots that it could not read, and would have said "0 NOT PROVED"; it throws too. `lf-check-accepted.` prints "axioms: ?" and the run record refuses: right as they
  were. Tests: the three breaks between the list and the question (`tests/cli/elab.fs`), the library's two (`tests/cli/library.fs`); faults `st-axioms-unread-none`,
  `st-library-unread-passed`, `st-library-bits-unread`. The break is planted in the word that lists the axioms, not inside the walk itself, which has no place for a double.
- **L1.** The first window is closed (`lf-env-held-run`), the second named in the comment and the design. No real Ctrl-C was tried.
- **L2.** The proposed test is in, with the fault `st-replay-view-left`.

## Second look (2026-12-28): the answers, `a79a5fa2f..2bf979571`

Findings: 0 high, 0 medium, 1 low (R1, older than the branch). Verdict: **GO**; M1, M2, M3, L1 and L2 are closed.

**Does each answer hold?**

- **M1:** yes. `words-in-place.fs` passes with 853.
- **M2:** yes. `kss-back` is the proposed repair; its tests for the pool and the serial pass.
- **M3:** yes, and at a better place than I proposed. My break inside the walk itself, which the branch's tests cannot plant, now makes `proved?` throw -4135 for a term seal, a pool and a serial.
- **L1:** yes, by reading. The second window is named in the comment and the design.
- **L2:** yes. The test is in.

**Does the throw reach the user as status 5 with nothing counted?** I planted a switch in my clone that breaks the term seal, the pool or the serial at a named point, and ran the commands:

| Command | Points | Result |
| --- | --- | --- |
| `elab` | inside the walk: the whole report as text with the pool on this head; as text and JSON with the term seal only at the first look; `proved?` alone with all three on this head | status 5, "nothing of the file counts" |
| `check`, text | 7 points, 3 breaks each | status 5 each time, no totals. Lines printed before the break ("A: accepted") stay on the screen |
| `check --json` | 3 points | status 5 at two; **not at the third: R1** |
| `check --olean ... --session` (the library's report) | 4 points, 3 breaks each | status 5, no totals. NOT PROVED lines printed before the break would stay |
| `print` | 2 points, 3 breaks each | status 5 |

**Is every reader of the axiom bits fail closed?** All but one, R1. By reading: `lf-env-unlisted?` says "unlisted" for what it cannot read, the run record refuses, `lf-check-accepted.` prints "axioms: ?".

**Does the throw come when nothing is broken?** No. 83 sound runs (`check`, `check --json`, `check --jobs 2` and `print` on the exports of tests/cli, seven module fixtures with `--session`; statuses 0 to 4) print the same on `a79a5fa2f` and the head, times and memory aside, without a THROW.

### R1 (low, older than the branch). `check --json` can leave with status 0 after a break in the middle of the report
`src/cli/check-json.fs:144-146`, not changed here. `cj-detail` asks `decl-accepted?`; for a slot that cannot be read that is false, so the axioms are never asked for and nothing throws. With the pool or the serial broken between a verdict and its details, `check --json tests/cli/dependent.ndjson` gives exit 0 and `"exitStatus":0`, with the first declaration "accepted" without `axiomBits` and `notProved`, the others "invalid" and `"counts":null`. (A broken term seal gives exit 5, but `"exitStatus":0` in the text.) Nothing false is called proved, and the exit code was counted while all was sound; but the report contradicts itself, and the answer to M3 says that JSON fails closed.
Repair, tested (status 5 for the three breaks; 0 and 1 as before on a sound accepted and a sound rejected export):

```forth
: cj-detail ( d -- )
  dup cj-began? 0= if drop exit then
  dup decl-accepted? if cj-axioms else dup decl-axioms drop cj-diagnostic then ;
```

A break after the last declaration's details would still show `"counts":null` with status 0 (by reading). It can be a plan row; it need not hold the merge.

**Is Amendment 6 of ADR 0012 true to the code?** Yes: one question before and one after in both walks, three compares at each read, the stamp for one word alone, and the reference to Amendment 1, item 4. Two remarks. The rule that unreadable axiom bits are a fault and never "none" stands only in the design and in tally.fs; one sentence in the amendment would keep it. "No approval gate" is right as I read the rules (no input's verdict changes), but that reading is the owner's to confirm.

**Reuse and style.** `kss-back`, `lf-env-held-run`, `slots-unread?` and `ls-slots-axioms` are short and local; no existing word does their work; duplicates, layers and portability pass. Four files: 526 words, none over ten lines, no line over 90 characters, no new global. `--strict` misses `d0570354d` and `2bf979571` until the second row of LOG-row.md is in.

**Run:** the five changed test files on `gforth`; the probes above (`probe/points.py`, `probe/matrix.sh`). **Not run:** gforth-fast and 0.7.3 for unit tests, the author's new faults, the full tier, a real Ctrl-C, real Mathlib files on this head.

## Answer to the second look (2026-12-28, by the author of tr-batch-2; not looked at again yet)

- **R1.** Repaired as proposed (`cj-detail`), with a test of the three breaks and of none in `tests/cli/leanforth.fs` and the fault `json-unread-is-invalid`. The sentence
  on unreadable axiom bits stands in ADR 0012, Amendment 6. A break after the last declaration's details (`"counts":null` with status 0) is still open: plan row 9.4.9zzr.
