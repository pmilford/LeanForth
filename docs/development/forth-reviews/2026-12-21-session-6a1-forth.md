# Forth review of slice 6a1 (the growing kernel input), branch tr-6a1-fin

Range reviewed: `9b6ba52f..c152c23a` (merge base with main .. head). Read-only; reviewed 2026-12-21, Gforth 1.0.0.
**Findings: 3 high, 9 medium, 8 low.** Verdict: **do not merge yet.** H1-H3 are small guards (each fix was tried on a
scratch copy: its probe is refused, the session tests still pass). M1-M3 are missing tests, M8 and M9 block under the reuse and caller rules.
None of the probes made a false theorem accepted. The rules' soundness is the other reviewer's subject.

Paths are relative to the repository. Probes: `p1.fs` .. `p8.fs`, `mut.py`, `mut3.py` (temporary, not kept).

## High

**H1. A set asked for while a step is being staged removes the step's names; the step can then be accepted under another name.**
`src/kernel/env-session.fs:107` (`kss-ready?`), used by `kss-set` and `kss-add`.
While `kss-add`'s producer runs, the stage is not at rest but the input is still intact (it opens only in `lf-feed-step`), so
`kss-ready?` is true. `kss-set` replays (`kss-same?`), then `lf-input-rollback` takes the session tier back to the input's mark,
below the names just staged. The reader's map still holds their numbers, and the next names get the same numbers.
Reproduction (`p6.fs`): session, add `c1` (slot 6); add `rich` with a producer that calls `kss-set` on slot 6 after line 2:
`ok 1 7`, and `7 lf-input-name lf-name-text type` prints **`v`**; the text declares `rich`. At later lines the step is refused.
Any `lf-input-rollback`, so any check, run inside a producer should do the same (read, not run). The header does not forbid it.
Fix (tried: prints `rich`, tests pass):
```forth
: kss-at-rest? ( -- flag ) kss kss-stage stage-sealed? ;
: kss-ready? ( -- flag )
  kss-base# 0= if false exit then
  kss kss-broken @ 0= lf-env-current? and kss-at-rest? and ;
```
Add the case above as a test and "guard off" as a planted fault. Say in `kss-add`'s contract that xt may only hand over lines.

**H2. A session's input can be borrowed by another context, though the header and the report say it is refused.**
`src/kernel/env-session.fs:73-74` ("the borrow words refuse a session input, core/input-session.fs's lf-input-open-ok?").
`lf-input-open-ok?` refuses the opposite case (opening a borrowed input). `lf-input-pristine?` (`src/core/input.fs:544`) does not look at `lf-inrec-session`.
Reproduction (`p8.fs`): session with `c1` added, a second context, `two-stage f2 main lf-feed-shared` gives **ok**, 7 declarations,
intact. Slot 6's name is number 31 where that context has 31 names (0-30); `lf-name-text` of it THROWs -9.
Fix (tried: `invalid`, 0 declarations; env-session, session-refusals, context-move and environment pass):
```forth
: lf-inrec-lendable? ( inrec -- flag )   \ sealed, its own, and no session's
  dup lf-inrec-sealed @ true = over lf-inrec-borrowed @ 0= and swap lf-inrec-session @ 0= and ;
```
used in `lf-input-pristine?`. Add a test and a planted fault, and correct the comment.

**H3. A second `kss-ready` makes every session slot a base slot, so rules (i), (iii) and (iv) no longer apply to them.**
`src/kernel/env-session.fs:128`.
Reproduction (`p1.fs`): `c1` (slot 6), `c2` in the base-only set (slot 7, a second `c`). `kss-set` of 6 and 7: invalid, as it should be.
`' lf-check-declaration kss-ready` again: **ok**, `kss-base#` 8; `0 0 kss-set` then holds both `c`s. In the one case tried it
failed closed (`t` checked in that set: invalid). A rejected slot becomes "base" the same way.
Fix (tried): `kss-base# if drop outcome-invalid exit then` first, documented ("once per session"), with a test and a planted fault.

## Medium

**M1. No test sees that a check's names are given back to the session's tier.** `src/core/input.fs:508`, `lf-input-session-back?` in `lf-input-rollback`.
With that call removed, all three session test files pass; a probe shows the names stay (35 instead of 33). In
`tests/core/env-session.fs:197-200` `names#` is taken after `one`'s check, so `One.rec` already leaked and the comparison is equal;
line 197 compares `names#` with itself. The planted fault `session-scratch-kept` removes a different call (`kss-same?`'s whole rollback).
Fix: compare with the count expected (31 before `one`, 33 after), add a rejected and an exhausted check, and plant this fault.

**M2. Parts of the step's fingerprint are untested, and two texts say otherwise.** `src/core/input-session.fs:107`.
Dropping all five stores' spans, the universe arguments (`lf-fp-pool-step`), the inductive data (`lf-fp-more-step`) or the name bytes is
caught by none of the three files. (The name bytes may be constant under a name view; then say so or remove the word.)
`tests/core/session-refusals.fs:108` says the stores' cells are tested in env-session.fs: they are not. The header of
`tests/mutants/faults.d/session-6a1.toml` claims "each part of a step's fingerprint": it has nodes, names and literals.
Fix: extend `told-apart?` to a cell of each store, of `lf-cref-input-pairs` and of `lf-more-cell` (use `dep-eq`), and plant one fault per part.

**M3. Other guards no test reaches** (planted by me, all three files still pass):
- `src/kernel/environment.fs:242` `lf-vset-has?` without the length test: a slot 64 or more past the set's length then reads past its bits.
  Test a set after 64 later adds.
- `lf-input-session-valid?` always true (`core/input.fs`); `' kss-close context-teardown` removed (`env-session.fs:119`): no test frees a context with a session open.
- `kss-replayed?` accepting more replayed lookups than recorded; only fewer is tested (`session-refusals.fs`, key 0 put in key 1).
- `lf-env-early?` in `kss-all-asked?`, `lf-input-intact?` in `lf-env-grow-ok?`, `lf-input-borrowed?` in `lf-input-open-ok?`,
  `lf-ssession-kept?` in `lf-ssession-renew`: probably backstops; test each or record why it cannot be reached.
- `lf-slab-back?` in `lf-input-rollback` (an older word; only the three session files were run against it).

**M4. `kss-set` calls a full heap "invalid".** `src/kernel/env-session.fs:55-58` promises `(0 full) for no heap`; `kss-asked?`, `kss-answer?` and
`kss-same?` turn every outcome of the replay into a flag.
Reproduction (`p5.fs`): the set of `one`'s block after 3, 13, 29 or 61 more adds, third allocation refused: `invalid`. A caller cannot tell a broken
rule from no memory (AGENTS.md: exhaustion and invalid stay distinct). `set-judged` in `session-refusals.fs` accepts either, so it hides this.
Fix: let the rule words return outcomes and use the library's chains (`ok-each`, `ok-with`, `ok-then?`):
`kss-asked ( slot k -- slot outcome )`, `kss-same ( d set -- outcome )`, `kss-rules ( set -- outcome )`; the sweep then demands full.

**M5. The candidate keeps a freed set's address.** `src/kernel/env-session.fs:135`, `lf-cand-set` in `environment.fs:220`.
After `kss-add` with set S, `lf-env-set` is still S; after `S kss-set-free` too. `lf-env-snapshot` still answers true, so `lf-env-readable`, `lf-env-match?`
and `lf-env-passes?` read freed memory until the next `lf-env-clear` (`p1.fs`, P2). `kss-add` itself begins afresh, so only a caller's query between adds meets it.
Fix, with a test on a watched heap:
```forth
: kss-set-free ( set -- )
  ?dup 0= if exit then dup lf-env-set = if lf-env-clear then
  dup lf-vset-bits heap-release free drop ;
```

**M6. `lf-feed-unstep` can give back the wrong step.** `src/import/feed-session.fs:105` (`feed-undoable?`).
It compares expression numbers, which do not change when a step adds no new expression.
Reproduction (`p1.fs`, P3): add `c1`; add `c1-name` (same body, new name); add `unknown` (refused in staging); then `lf-feed-unstep`: **ok**, the input goes
from 8 declarations to 7, the session stage keeps 2. The contract says "invalid, nothing changed" when a later step was staged, given back or not.
`kss-add` calls it only right after a successful feed, so it does not meet this. Fix: a step number in the stage, raised by `step-open` and kept
by the feed at `feed-step-marks`; compare those. Replacing `feed-undoable?`'s comparison by `lf-input-unstep-ok?` alone is also uncaught by the tests.

**M7. The cost of a set grows with the session, so a set per declaration is quadratic.** `kss-rules?`, `src/kernel/env-session.fs:210`.
Measured on gforth-fast, small definitions, one run, other work on the machine: a set of every session slot 9.8 ms at 500 slots, 51 and 47 ms at 2,000 and 4,000 (noisy),
**155 ms at 8,000**; the add itself 0.4-0.7 ms. ADR 0012's M4 stops at 1,000 (7.2 ms) and calls it linear, without saying what a file of thousands of declarations costs.
`kss-alone?` also walks every slot of a name: with 5,000 `example`s a one-slot set takes 0.74 ms and an add 0.74 ms (0.05 and 0.22 ms at 100).
Fix: before 6a2 uses sets, a word that extends an admitted set, asking only the new slots' rules (a new slot lies above the old ones' limits, so
their recorded answers stay; the kernel reviewer must confirm this), or a plan row naming the slice; add the 8,000 figure to the ADR.

**M8. Reuse (blocking under FORTH_REVIEWER.md 3a): the replay of recorded lookups is written a second time, and a backward loop twice.**
- `kss-all-asked?`, `kss-all-same?`, `kss-replayed?` (`env-session.fs:185-198`) have the shape of `replay-all`, `answers-same?`, `asked?`, `replayed?`
  (`src/kernel/env-import.fs:313-341`): ask every key, no early slot, equal count, equal answers, clear, roll back. The sources and the translation of an answer differ;
  the walk does not. This is the rule a verdict's reuse rests on, so one copy is worth more here than elsewhere. In `environment.fs`, after `lf-env-replay`:
```forth
\ n recorded lookups asked again and compared: key-xt ( x i -- x key outcome ),
\ same-xt ( x i -- x flag ) compares the candidate's entry i with record i.
: lf-looks-asked ( x n key-xt -- x outcome )
: lf-looks-same? ( x n same-xt -- x flag )   \ false unless the counts are equal
```
  `env-import.fs` passes its snapshot reader and `answer-taken`; `env-session.fs` passes `kss-key`.
- `lf-input-unlinked` (`input-session.fs:129-131`) and `unchained` (`stage-session.fs:59-62`) are the same loop, close to `lr-down` in `src/core/reach.fs:110`.
  One library word `each-down ( i*x hi lo xt -- i*x )` (lo inclusive, nothing when hi <= lo) serves all three, and the `?do`/`do` trap that fault
  `session-unlink-skips-one` guards would then be tested once.

**M9. No product caller.** `src/load/checker.fs:18` loads the session; only tests call it (`src/README.md` says so). AGENTS.md wants a new library to land with its first real
caller, and the design's 6a1 row ends in `check --snapshot init.lfsn F.lf`. The implementer reports this openly. Either build Part D or record a plan row with the slice before the merge.

## Low

- **L1.** `lf-tsession-room?` (`src/core/terms.fs:850`) wraps: `a-tier max-n lf-term-session` gives ok and lowers `lf-term-base` from 92 to 90 (`p1.fs`, P4); the contract says invalid.
  Test the room first: `dup 0 u32-mask 2/ within 0= if drop false exit then`. The only caller passes a constant.
- **L2.** `PROGRESS-NOTES.md` is committed at the repository root. Remove it before the merge.
- **L3.** `src/import/feed.fs` no longer requires `lib/blocks.fs` but uses `heap-release` and `block-resize`; it loads only because another file requires it. Restore the line. The stray blank line after `lf-feed-shared` can go.
- **L4.** `4 lf-input-old-mark` (`input-session.fs:130`) is a magic slot number: name it beside `lf-input-stores`, as `lf-input-cref-k` is. `lf-input-marks-size` takes
  "session minus marks", which holds only while the field order stays: give `/lf-input-marks` a structure of its own, used for both the marks and the old marks.
- **L5.** `lf-env-current dup if nip then` appears twice in env-session.fs and twice in tests. Name it in environment.fs: `: lf-env-current? ( -- flag ) lf-env lf-env-valid? ;`.
- **L6.** `lf-env-replaying` (6 lines) repeats `if 2drop outcome-invalid exit then` four times. Factor the test:
  `: lf-env-replay-ok? ( d set -- flag ) lf-vset-ours? swap lf-env-current if lf-env-in? else drop false then and context-in-job? 0= and ;`.
  Several definitions break a line inside a branch (`kss-member?`, `unchain`, `feed-live`, `lf-tlive-ok?`, `lf-term-room?`): break before `if` or `else`.
- **L7.** Documents. FORTH_LIBRARY.md's `cons.fs` entry lacks `cons-mark-numbers`. `tests/lib/bits.fs` says import/feed.fs clears bits; it is feed-session.fs. ADR 0012 Amendment 3's evidence
  names only env-session.fs; add session-refusals.fs, context-move.fs and test_stepwise.py. Say there that a session is serial only and what refuses a loan (H2). ADR 0016 Amendment 4 agrees with the code.
- **L8.** `tests/core/context-move.fs` scans only the context block. The `kss` heap block holds one address into the context (`feed-view-mark`, the leaves' slab, at offset 12368). It is only
  compared, so a moved context fails closed; add that block to the scan with this exemption.

## Context and re-entrancy
New globals: none. New context member: `kss-at`, one cell, written by `kss-open` and `kss-close` (the driver). New fields in `lf-input-state`, `lf-name-view`, `lf-term-view`, `lf-env-cand` hold heap
addresses, counts or 0. Kept addresses of context members, searched: the views, the input record, the feed, the session stage, the candidate, the environment. Found: marks' owners (compared only) and L8.
Kept addresses of heap blocks: M5. No address of the environment's record survives `lf-env-widen` that I found; the candidate is bound by identity.

## Memory on refusal
Heap blocks held were counted after opening and closing a session, after 50 adds plus 39 adds each with the k-th allocation refused, and after another cycle: 84 each time, no leak. Refused sets and refused openings were read, not counted.

## Forth style
`python3 scripts/forth-metrics.py --words 10` on the 9 changed source files under core, import and kernel (env-publish.fs, stage.fs and stage-records.fs not included): 1,157 words; 66 % of 1-2 lines, 32 % of 3-5, 11 words (under 1 %) of 6-10, none longer; no stack
comment missing; no locals; 118 deep shuffles; 369 return-stack operations. The four new files: 125 words, none above 5 lines, 14 deep shuffles, 50 return-stack operations, no global.
The code is well factored: short words, named fields, outcomes chained with `ok-with` and `ok-each`, good headers. Findings: M4, M8, L4, L5, L6.

## Reuse
Searched: LIBRARY_WORDS.md; `grep` over all of `src/` for backward loops (`-1 +loop`), `2dup < if`, the replay words, `lf-env-current dup`; `check-duplicates.py` (187 baseline groups, none new or grown);
`check-lib-callers.py` (clean). `cons-mark-numbers` and `bit-off` have no older equivalent. The maps rightly use `column-reserve`, the outcome walks `ok-each`. Nothing of cons.fs, slab.fs, context.fs or bits.fs is written again.
Copies found: M8, which the duplicate script does not see because the bodies differ in their words.

## Tests and planted faults
Good: heap refusals of whole steps with a count of everything a step may change, THROWs, the context move, each set rule. Gaps: M1-M4. Of 27 faults I planted (one at a time, against env-session, session-refusals and
context-move), 12 were caught and 15 were not: M1 (1), M2 (4), M3 (9), M6 (1). Unsupported and unknown on an add are untested, as the implementer says.

## Run and not run
Run: 8 probe files; 27 planted faults and the 3 fixes on a scratch copy of c152c23a; the three session test files (as the clean baseline) and environment.fs; the metrics, duplicate and caller scripts.
Not run: make, any tier or suite, `scripts/mutants.py` and the 22 recorded faults, coverage, pinned Lean, anything over Init or a snapshot, test_stepwise.py, Gforth 0.7.3.
gforth-fast ran only the timing probe. The implementer's Init figures and unchanged-run evidence were read, not checked. The soundness of rule (iv) and of M7's extension was not judged.
This review does not replace the owner's gate.

## Outcomes (fix round, branch tr-6a1-fix, 2026-12-21; not yet re-checked by the reviewer)

- **H1 fixed**: `kss-ready?` asks the stage to be at rest; fault `session-ready-in-step`. **H2 fixed**: `lf-input-pristine?`
  asks for no session; fault `session-input-lent`. **H3 fixed**: `kss-ready` once a session; fault `session-ready-twice`.
- **M1 fixed**: names counted against their number before; after a rejected and an exhausted check too; fault
  `session-check-names-kept`. **M2 fixed**: a test for each part and faults `session-print-no-stores`, `-no-universes`,
  `-no-inductive-data`; the name bytes left out of the mix, constant in a session (its names are all in its tier).
- **M3**: tests and faults for the set's length, the context's teardown, the count of replayed lookups, the session mark,
  `lf-env-grow` in an open step, the level session's renewal and the slabs given back. Removed as unreachable:
  `lf-env-early?` in a replay (every slot it reads is final) and `lf-input-borrowed?` in `lf-input-open-ok?` (only an input
  without a session is lent, so a borrowed one has none, which the word asks first).
- **M4 fixed**: the rule words return outcomes; the sweep demands full; fault `session-lost-lookup`. **M5 fixed**; fault
  `session-freed-set-kept`. **M6 fixed**: a step number; fault `session-unstep-not-last`.
- **M7 fixed**: 0.07, 0.36 and 1.1 ms a set at 1,100, 8,100 and 25,100 session slots (15, 99 and 518 ms when every rule is
  asked of every slot).
- **M8 fixed**: `lf-looks-same` and `lf-looks-counted` (environment.fs) serve env-import.fs and env-session.fs; `each-down`
  (lib/outcome.fs) serves the three loops. **M9**: the first caller is slice 6a2, `leanforth elab` (plan 8.2.1g).
- **L1-L8 fixed**; of L6 the replay's test is factored out and some of the named lines rewrapped.
- The style baseline of `src/lib/bits.fs` is raised by its new word `bits-agree` (return-stack 13 to 15, shuffles 3 to 4).
