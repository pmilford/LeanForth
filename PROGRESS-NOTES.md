# Slice 6a1, finishing round: report (branch tr-6a1-fin, from tr-6a1 c75d7a44 with main 9b6ba52f merged)

## 1. The regression in tests/front/instances.fs: cause and proof
**Cause.** Since 179a5dc6 the name view kept the *address* of its own scratch tier. That tier is a member of
the checker context, and a context is one block that RESIZE may move when a module loaded later declares
another member. instances.fs loads src/author/declarations.fs after its input is fed. The view then pointed
into the freed old block.
**Proof (one run, before and after `require declarations.fs`).** The context's address changed; "the view's
tier is the scratch" went true to false; the kept address lay inside the old block; the view called itself
a session with none open. At the 513th constant reference the reference store grew, the heap gave it that
freed block and ALLOCATE's zeroes wiped the tier: names failed, reported as "no room" at k=4 of the sweep.
Main passes the same sweep at the same counts. No mark was left behind by the refused k=3 run (the notes'
first guess): the refusals are innocent.
**Exposure.** A program or test that declares context members after attaching an input. bin/leanforth loads
every module first, so I know of no product run that met it.
**Fix.** The view keeps a session tier's address or 0, never its own (core/names.fs).
**Elsewhere.** The session's stage and feed were in a context member too, with addresses kept in the views
and the input: now a heap block (`kss`). tests/core/context-move.fs scans the whole context for addresses
into itself: only the input's store marks remain, as on main; they are compared, never read through, so a
moved plain input fails closed. Fault `session-view-keeps-address` pins it.

**Found on the way, all fixed, each with a test and a planted fault**
- A step's fingerprint left out its names, expressions and literals: `def c` and `def e` of one body gave
  the same one (shown on the old code; two literals and two applications too).
- `feed-bits-back` could write past the bits' array when that array was what could not grow.
- A stored lookup whose name was not kept (`lf-look-outside`) was read as a name number by a set's replay:
  an address fault, now a refusal.
- `lf-feed-unstep` with no step to give back changed the input; now invalid, nothing changed.
- Each add copied the whole environment: 19-29 ms over Init. Now a block with a quarter to spare: 0.4 ms.

## 2. Evidence
"Before" is main 9b6ba52f, "after" commit 363ec255 (later commits change comments, documents and tests only),
both from `git archive`, 2026-12-21, gforth-fast, other work on the machine.
**1. Ordinary runs unchanged: same in all 654 exports under tests/ and in Init.** For each,
`bin/leanforth-checker check --no-manifest --any-lean-version --json --save-snapshot S EXPORT`.
- Verdicts: the JSON report without its times (654 of 654); Init: the text report, the snapshot's name apart.
- Fuel and lookup lists: the snapshot's slot and lookup sections, the whole file compared with `cmp`
  (456 exports wrote one; the others end without verdicts to save, the same way before and after).
- Input digest: `lf-input-print`'s stores, names, references and inductive data, by a probe script, without
  the tier's address, which differs in every run of main itself; the tier's records are in the snapshot.
- Init (`--jobs 3`, 59,349 declarations, all accepted): both snapshots SHA-256 821925ea...929c, digest
  3253291247990104222 in both; 541 s and 974 MB before, 522 s and 989 MB after.
**2. Stepwise as whole:** `GFORTH=... python3 tests/author/test_stepwise.py` (in make test-author-e2e): 60
declarations of the 23 example texts that run, 56 accepted and 4 rejected, the same outcome and fuel one at a
time as whole. The other 6 texts (10a-10d, 13, 17) stop with an error either way. Only tests/author is covered,
not the front end's .lf cases.
**3. Outcomes and refusals:** tests/core/env-session.fs, session-refusals.fs, context-move.fs pass on Gforth
1.0 and gforth-fast: accepted, rejected, exhausted, invalid and full. **Unsupported and unknown are not reached
by any test of an add**: of 400 small test exports each added as one step in a probe (216 accepted, 176
rejected, 6 unknown, 1 invalid, 1 full) none gives unsupported. Each heap request
refused in turn for four kinds of step (17, 19, 22, 29 runs), the opening (39) and a set (3). A step refused
before its checks changes no count the test reads, and gives the fresh verdict when added again.
**4. Planted faults:** `scripts/mutants.py --only ...`: all 22 of faults.d/session-6a1.toml caught,
session-scratch-kept included, and the 6 older ones whose text moved.
**5. The design review's attacks (a)-(f):** in tests/core/env-session.fs, from the first round; passing.
**6. Time per add over Init (78,995 declarations):** 5.1 ms for the first 10 (one moves the slots to a larger
block), 0.52 ms to 100, 0.36 ms to 1,000; not growing. M2, mark and rollback: 6.7 us a check, 6.3 us after
1,000 adds. Step staged, fed and given back: 0.25 and 0.19 ms. Peak 664 MB. The add is one small definition.
Memory per kept slot, 1.3-1.7 kB, is the first round's figure, before the environment kept room to spare.
**Checks:** `make cover-changed BASE=main JOBS=2` passes (193 test files, no block unrun) on a31e53c8; later
commits change one fixture, one test list and this file; style ratchet holds; no new duplicate; `scripts/pre-tier.sh` exits 0 on dac0e595 (only this file changed since).

## 3. Gated and behaviour-preserving
**Gated (new power, or what the checker reads).**
- core/input-session.fs (new): lf-input-open, -step, -unstep, the chained fingerprint.
- core/input.fs: session marks, lf-input-intact? with a session; core/names.fs: lf-name-session;
  core/terms.fs: lf-term-session, lf-term-live!, reads split between base and session.
- import/stage-session.fs, import/feed-session.fs (new): stage-session/-step/-unstep, lf-feed-session/-step/-unstep.
- kernel/environment.fs: /lf-vset, lf-env-visible?, lf-env-begin-in, lf-env-replaying, lf-env-grow, lf-envh-room.
- kernel/env-publish.fs: lf-env-step-in, lf-env-first-of. kernel/env-session.fs (new): kss-open, -ready, -set, -add, -close.
**Behaviour-preserving (evidence 1).** import/stage.fs (exprs-walk-in, named-in?, earlier-name?), import/feed.fs
(the maps grown by column-reserve), core/symbolic-session.fs, import/stage-records.fs, lib/bits.fs (bit-off),
lib/cons.fs (cons-mark-numbers). load/checker.fs loads env-session.fs; no command calls it.

## 4. Gate summary for the owner
**What it does.** Today LeanForth reads all declarations first, then checks them. This lets a run go on: load a
checked library such as Init, then add one declaration at a time, each checked by the same kernel rules. Each
check can be told which of the added declarations it may see, because Lean tries things and drops them.
**What keeps it sound.** A declaration may be seen only if it was accepted, its name is unique, and every name
question asked when it was checked still has the same answer. Otherwise the request is refused. A step that
fails before its check is taken back completely.
**Evidence.** Ordinary checking gives the same results as before; example texts get the same verdicts and
fuel one at a time as whole; each safety rule, switched off on purpose, is caught by a test (section 2).
**Risks.** This is the most sensitive code in the project: a mistake in "who may see what" could let a proof
rest on something it should not. This round found five faults in the first version, one a wrong memory
address, by tests written for refusals. None accepted anything false in any test run. The independent review
of this exact change has not been done.
**Recommendation.** Do not merge yet: first the independent kernel review and the Forth review of this
head, and the full tier. If they find nothing open, approve: it is Lean's own design, and no
command uses it until the next slice.

## 5. Not done, not verified
- **Part D is not built**: `check --snapshot init.lfsn F.lf` does not check at each `end NAME`; it still checks
  the text whole. The authoring words and the checker use the same stores of one context, so checking while
  the text runs needs the session in a second context (design: about 60 new and 80 changed lines in cli). I
  stopped at the token limit for new scope. tests/author/stepwise.fs checks step by step after the text ran.
- No test reaches *unsupported* or *unknown* on an add; a probe reached unknown (evidence 3).
- M2 was measured after 1,000 adds, not at 10^4-10^6 session records.
- Sessions refuse worker contexts (--jobs); as designed for 6a.
- No Forth review, kernel review, tier, `make test`, or pinned-Lean comparison was run on this branch.
- Differences from Lean's Kernel.Environment: rejected and abandoned slots stay (never visible); every check
  has the run's fuel where Lean's replayKernel has no limit.

## 6. Helpers written, and why
`cons-mark-numbers` (lib/cons.fs: no reader of a mark's count existed), `bit-off` (lib/bits.fs: only bit-on
existed), tests/support/session-steps.fs, context-move.fs, tests/author/stepwise.fs and test_stepwise.py.
`block-grow0` of the first version is gone (column-reserve does it).
**Better than Lean:** a verdict's recorded name lookups let a declaration be reused on another branch without a
second check, where Lean's replayKernel checks it again.
**Tokens:** about 830,000 written or cached (input re-read from the cache not counted).
