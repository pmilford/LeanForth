# Re-check of tr-lib1 after its review: slice 1 of ADR 0025

- Range: the 8 non-merge commits of `b1cc2b61..c36d921e`, read on c36d921e. ADR 0025's text only where it states what this code does.
- Reviewer: independent AI review, Opus 5.6, 2026-12-22. It does not replace the owner's decision on the kernel part.
- Findings: 1 high (T2, a count that hides unchecked constants), 1 blocking by the reuse rule (R4), 2 medium (T3, K2), 6 low.

## Verdicts

1. **Kernel code (`kss-set-grow` on `block-resize`, `lf-pool-alone`): SOUND. Add one line first (K2).** No pointer into a freed block found; what is accepted stays the same.
   **For the owner:** when the kernel's list of "which theorem used which" outgrows its memory block, it moves to one twice as large; in a session the old block is now given back at once, not at the end.
   No rule of checking changes. The risk is that some code still reads the old block; I found none, and a test that overwrites the freed block agrees.
   The old block was kept for parallel checks, which cannot run in a session. One entry point relies on its caller for that (K2); one more condition makes the code itself refuse.
2. **The rest: NOT YET.** T2 and R4 block. T1 as first reported is closed: I found no way to have a constant *told* or *counted* as accepted that the kernel did not accept, and no status 0 with one.
   But a run can leave constants unchecked and say nothing of them (T2).

## High

**T2. The number of unchecked constants can come out too small, 0 or negative; at 0 the report says nothing of constants that were not checked.**
`src/bridge/closure.fs:152` (`met!`), called by `member` (:220), then `failed-mark` (:295); read by `src/bridge/library-session.fs:65` (`lib-unchecked#`) and `src/cli/library.fs:101` (`ls-unchecked`).
- Cause: `member` marks each type, constructor and recursor of a block "met" (1) even when it is already "written" (2). When a later, bad block names a member of an accepted block, the kernel
  refuses the bad block and `cl-again` turns those marks into "failed". Constants the kernel accepted are then told as refused, and counted twice.
- Module `Hide` (made with Lean's `saveModuleData`), in this order: False's block, `True`, `lost` (a type whose `all` is `[True]`, as in SmallStray), `True.intro`, `True.rec`, axioms `A` and `B`, `wrong : False := True.intro`.

      check --olean Hide --session --constants 6
      refused: lost ...  refused: True.intro ... (it rests on lost)  refused: True.rec ... (it rests on lost)
      6 constants of 1 modules accepted in one session, 3 refused; 1 NOT PROVED ...
      status 1, and no PARTIAL line: B and wrong were never checked and are not mentioned

- Other results of the same cause:
  - `LostLate`: `PARTIAL: ended early; not checked: -2 constants of the modules read`, in a run that ended normally. `BShareLate` (a type that lists `True.intro` as its own constructor): `-1`.
  - `LostMid`: the right theorem `right : True := True.intro` after `lost` is refused (`it rests on lost`), and so is one over it. In SmallStray `lost` comes last, so the tests do not see it.
- Limits: it needs a malformed module, and the refusal that causes it always makes the status other than 0. It is high because this count is the guard that T1's answer relies on.
- Fix, tried in a copy: a written constant stays written. All five runs then add up (`Hide` cut: 1 refused, `PARTIAL ... not checked: 2`; `right` accepted), and
  `tests/cli/library.fs` and `tests/bridge/{module-export,session,recheck}.fs` pass.

      : met! ( cinfo -- ) dup cl-written? if drop else 1 swap mark! then ;

- Tests needed: a fixture with `lost` between `True` and `True.intro` and a right theorem after it, whole and with `--constants`; a planted fault that takes the guard out. My fault
  "only a count above 0 is said" (`lib-unchecked# 0> 0=` in `ls-unchecked`) **survives** `tests/cli/library.fs`.

## Blocking by the reuse rule

**R4. `ks-accepted#` (`src/bridge/session.fs:133`) writes `count-index` of `lib/find.fs` by hand.** It is new in this range; check-run.fs and check-lf.fs use the library word for the same count. Tried, `tests/cli/library.fs` and `tests/bridge/session.fs` pass:

      : ks-accepted# ( -- n ) 0 kss-open? if lf-input-count ['] ks-accepted? count-index then ;

  (`require ../lib/find.fs` in session.fs.)

## Medium

**T3. A refused constant is also reported as NOT PROVED.** `src/cli/library.fs:81`: `ls-axioms` walks every slot the kernel accepted, also those `unit-verdict` refused because of a warning.
- Module `WRec`: `inductive W : Prop | mk : cheatP → W` over an axiom, its data saying `isRec := true`. The run says `refused: W`, `refused: W.mk`, `refused: W.rec`, and also `W; NOT PROVED: depends on cheatP` (the same for the
  other two), and counts `6 NOT PROVED` where 3 accepted constants are.
- Fix, tried (3 lines and 3 counted): `lf-input-count 0 ?do i ks-accepted? if i ls-slot-axioms then loop`.
- No test has a unit with a warning. The fault `trlib1-warned-slot-counted` has the name but counts every slot. Add a fixture and a fault.
- The refusal has no reason (`refused: W: rejected`), and `check --olean` accepts these three and what rests on them (accepted: 2337, against 2331). `COMMAND_LINE.md` says "the same constants" and does not mention it.

**K2. That no other context reads a pool is not wholly guaranteed by the code.** `src/kernel/environment.fs:602` (`lf-env-grow-ok?`); it matters to `src/kernel/env-publish.fs:432` (`lf-pool-alone`).
- What the code does guarantee: a session's input is lent to none (`lf-inrec-lendable?`); a check without a set cannot begin in a grown environment (`lf-vset-ours?`); a session is ready only when every
  slot is final (`kss-ready`), so no check of a slot is still open; publishing inside a job throws.
- The gap: `lf-env-grow` does not ask for a session. In an ordinary environment with an input that may be lent, `lf-input-fingerprint lf-env-grow` answers ok and marks it grown (run: session 0, lendable true, grown true, still lendable). The next
  growth of a pool would then free a block that a worker may be reading. Only `kss-grown` calls it today, so nothing reaches this.
- Fix, tried; the probe is then refused and `tests/core/{env-session,session-sets,session-refusals,environment}.fs` and `tests/bridge/session.fs` pass:

      tuck lf-envh-input @ = lf-input-intact? and lf-input-session 0<> and swap ...

- Plant a fault that takes it out, with the probe as its test.

## Low

- **W1.** When the first module read has no `Eq` and quotient (a `prelude` module that imports nothing, before Init), the session opens over its small base and the quotient is refused later: `HMain` (imports `HPre`, `Init.Core`): 62 refused, status 2;
  `check --olean` accepts all 4,419. Closed, not wrong; Mathlib starts with Init.Prelude. Say it in the header, or open at the first module that has `Quot`.
- **W2.** A throw while a constant is written, not checked, ends the command with only `internal fault: ... (THROW -5)`, status 5, and no totals (a term 200,000 deep on a small return stack). It fails closed. With `bin/leanforth`'s stacks the same module is accepted.
- **W3.** `src/bridge/module-parts.fs:265`: `placed-at?` reads `mp-places` itself; `place@`, two lines below, is that word.
- **W4.** `left-kind` (`cli/olean.fs`) and `mx-unsafe` (`module-export.fs`) are one expression. Put `left-kind` beside `/left` and use it in both.
- **W5.** `ls-unproved.` prints the name before `cli-not-proved.` decides whether anything follows. With the guard `not-proved?` taken out, bare names of proved constants are printed, and `tests/cli/library.fs` does not
  see it, as all its small modules rest on axioms. (`test_olean.py` compares the last three lines on Init.Prelude, so it should; not run.)
- **W6.** `KCycle` (two theorems that use each other): `refused: b: invalid`, without a reason.

## The earlier findings

| Finding | State |
|---|---|
| T1 | closed as reported: constructor, recursor, missing type, foreign block; the guard is in the closure for all callers. The new total has T2 |
| K1 | closed: test and fault there; my own variant (one bit left on) is caught |
| R1, R2, R3 | closed: `block-resize` with zeroed new room; one `.tenths`; one walk over the folders. R4 is new |
| M1 | closed, but for T3 |
| M2 | closed, but for T2 (the line can be missing) |
| M3, M4, M5 | closed: left out by kind; no locals in env-session.fs; ADR merged, ADR 0012 has the paragraph, marked proposed |
| L1, L3, L5, L7 | closed |
| L2, not changed | the reason is good for slice 1 (0 refusals in 100,000). It needs a plan row: in slice 2 one refused constant low in the library refuses all its users, each with a walk over every mark |
| L4, not changed | good: it fails closed, and is in the header and in COMMAND_LINE.md |
| L6, no fault for the set's clock | the choice is fine, the reason is not exact: with the clock taken out of both places that use it, `tests/cli/library.fs` fails; only one of the two alone would go unseen |

## Kernel part: what I followed

| Can something still hold a pointer into a freed block? | Answer |
|---|---|
| parallel check | not in a session (K2 for the exception that nothing reaches) |
| the slots | they hold places in the pool, not addresses; `lf-dep-at` and `lf-look-cell` ask for the store each time |
| snapshot writer, replay of lookups | they read through those two words |
| publication under way | the pool grows only in `lf-pool-ready`, before both marks are made; nothing keeps the store across it |
| rollback after a throw | the marks are made on the new block. Probe: a throw in the publisher right after a growth: block moved, freed block not written, count back at 64, older slots the same, session no longer ready |
| walk while the pool grows | `ks-deps` and the checks read each cell anew; nothing publishes inside a replay |
| second session, early end | the probe closed the session after that throw, freed the environment and opened another: same dependencies. The link is zeroed before the release, so nothing is freed twice |
| fork (slice 2, not built) | a copy has its own memory; a growth in one cannot free the other's block |

- `kss-set-grow`: all stack paths read, refusals in each of its steps too; the set and its number are as before after a refusal. The removed `lf-env-clear` was redundant: `kss-same` clears the candidate for each new slot.
- `first` = the length and n = max-n: the first slot that is not there ends the loop; the set is unchanged.

## Attacks on "accepted" that failed (32 modules of mine run with `--session`)

| Case | Result |
|---|---|
| a block that claims a nested type, with a stray `True.rec_1 : False` | block refused (B3) and all that rests on it |
| real nested type `Tree` saying 0, 2, or 0 without `rec_1` | refused, by name |
| constructor `True.bad : False` listed by True; recursor of type False | refused by the kernel |
| constructor of another type; `all` with a type twice, or with a type of another block | refused |
| mutual pair where one type's `all` lacks the other | both refused |
| recursor or constructor missing, or marked unsafe | refused; the unsafe one counted as left out |
| theorem over a constant of a later module | refused; the later module's one accepted; the user still refused |
| wrong theorem met again in a second module, and its user | refused once, counted as a twin; user refused |
| name list that disagrees with the constants | run ends, status 4, 6 not checked |
| cut at 5, 6, 7, 8 around a stray constructor | totals right each time |

In each of these (T2's modules are listed there), accepted + refused + left out + not checked = the constants met.

## Planted faults (18, in a copy; one repeats the author's `trlib1-pool-freed-under-jobs`)

- Kernel, 9: all caught (link not zeroed, lookups' old block kept, current block freed, freed before the new one is current, freed without a session, new room zeroed one cell short,
  one refused bit left on, n = 0 taken, a session that is not ready).
- Session and reader, 9: 6 caught. Survive: the count below 0 (T2), the names of proved constants (W5), and `ks-accepted#` without its `kss-open?` guard (no answer changes when no session is open).
- The clock fault of L6 beside these: caught. The `old` text of every fault in the three changed fault files is found exactly once.

## Reuse: what was searched

- `LIBRARY_WORDS.md` and `src/lib` for count, sum, before/after a character, resize, tenths; `check-duplicates.py` (185 baseline groups, none new), `check-lib-callers.py`, `check-layers.py`: clean. None of the scripts sees R4, W3 or W4.

## Forth style

- `forth-metrics.py --words 10` on the 10 source files: 676 words, 68% of 1-2 lines, 31% of 3-5, none longer; none without a stack comment; no locals in the two kernel files; no new global. New state is in the context records `lib` and `mp`.
- `kss-grows` and `kss-set-grow` are dense but short; the stack comments are right.

## What was run

- `git archive c36d921e`; Gforth 1.0.0 (`gforth` for tests, `gforth-fast` for commands), Lean 4.35.0 to make the modules.
- Test files that pass unchanged: `tests/core/{env-session,environment}.fs`, `tests/cli/library.fs`, `tests/bridge/module-export.fs` (without its Init.Prelude part), `tests/lib/decimal.fs`.
- `tests/bridge/add-decl.fs` fails here at line 321 (a term 300,000 deep), with and without my fixes, with the stack sizes I gave by hand. I did not find out why; run it with the Makefile's settings.
- My modules and copies are in the scratch folder `rc`; a first set also went into the shared `mods` folder beside it, where files of the same names (G1, G2, ...) of an earlier review may have been overwritten.
- Not run: `test_olean.py`, the tier, Gforth 0.7.3, Mathlib's constants, the parallel scheduler with a session.
END OF REVIEW

## Answers

By the agent that made the fixes (Opus 5.6), 2026-12-22, on tr-lib1 after c36d921e. These fixes have had no independent review yet.

- **T2** fixed. `met!` leaves a written constant written. The report checks itself: each constant the run comes to is counted once as left out, refused or not checked (no longer a remainder), and `lib-balanced?` compares these and the kernel's own count with the constants met.
  When they differ the command prints no totals but `error: internal fault: the counts do not add up: ...`, status 5. The constants of a module whose index is refused are counted too. Tests: `SmallMid` (your order, with a right and a wrong theorem after `lost`), whole and cut at 6; `SmallClashLate`; the balance after each heap refusal.
  Faults: `trlib1-written-mark-lost`, `-counts-not-compared`, `-unbalanced-exits-0`, `-unchecked-unsaid` (new text), `-refused-index-uncounted`. Your fault "only a count above 0 is said" has no meaning now: the count is made by adding. `trlib1-unchecked-exits-0` is gone with its line, which could not change a status.
- **R4** fixed: `count-index`. **W3** fixed: `place@`. **W4** fixed: `left-kind` is beside `/left`, used by both.
- **T3** fixed: only accepted slots are named and counted as not proved; the refusal says `the kernel accepts it with a warning only`; `COMMAND_LINE.md` says that `check --olean` accepts such a type. Test `SmallWarn`; faults `trlib1-refused-named-not-proved`, `-warning-without-reason`.
- **K2** fixed, that line only: `lf-input-session 0<>` in `lf-env-grow-ok?`. Test in `tests/core/environment.fs` (your probe), fault `trlib1-grow-without-session`.
- **W1** not changed, documented in the header of `library-session.fs` and in `COMMAND_LINE.md`: it fails closed, and Lean's library and Mathlib start with `Init.Prelude`.
- **W2** not changed: it fails closed with status 5, and `bin/leanforth`'s own stacks take the module.
- **W5** fixed: a test that proved constants have no line, fault `trlib1-proved-named`.
- **W6** not changed: it fails closed, and Lean's kernel cannot make such a module. What is missing is only the text of the reason. (Corrected after the second re-check: a type, a constructor or a recursor can rightly be met and not yet written when it is named again; for a theorem or a definition that always is a cycle, so the closure could tell by the kind.)
- **L2** is plan row 9.4.9zn (9.4.9v before the join with tr-gaps), due before slice 2 of ADR 0025.
- **`tests/bridge/add-decl.fs:321`** passes through the Makefile (`make test-bridge`, which gives it the default stacks; status 0), and in pre-tier on all three Gforths. With `-d 16M -r 16M` set by hand it failed for me too; I did not look for the reason.
- **Commits:** b696c63d (K2), 6b2ddc2e (T2, T3, R4, W1, W3 to W5), 44653160 (a branch of the report that only refused slots reached), 03cf4991 (the reviews, that plan row).
- **Run on 44653160:** `scripts/pre-tier.sh` with BASE=tr-kmem, all checks passed; `cover-changed`, every block on a changed line ran; `test_olean.py`, 11 tests; 48 of 48 planted faults caught, 0 stale.
  On 6b2ddc2e: the first 26,000 constants of Mathlib's import order, the same counts as before and the balance holds, status 0, 426 s of processor time. The tier was not run.

## Second re-check: the answers' code

- Range: `c36d921e..44653160` (b696c63d, 6b2ddc2e, 44653160; the notes of 03cf4991 and 0e1e19fc read too). Same reviewer (independent AI review, Opus 5.6), 2026-12-22, tree of 0e1e19fc.
- Findings: 0 high, 0 blocking, 0 medium, 5 low.

### Verdicts

1. **Kernel code: SOUND, no open finding.** K2 is closed. The owner's yes is still needed.
2. **The rest: YES, it may be merged.** T2, T3, R4, W3, W4 and W5 are closed. The low findings are test gaps and wording: fix them or give them a plan row. Before `main`, LOG.md needs a row for these commits (N5).

### T2 again

- 20 modules made with Lean: a bad block of five kinds before False's block, between it and True's, between `True` and `True.intro`, and last. The kinds: `all` = `[True]`; `all` = `[lost, True]`; `[True, lost]`;
  a type that lists `True.intro`; a stray constructor and recursor. Each whole and cut at 1 to 8: 180 runs.
- In all 180: accepted + refused + not checked = constants met; the constants told as accepted are as many as the kernel accepted; the wrong theorem is refused or counted as not checked, never left unsaid.
- A check that throws after `True`, and a refusal that ends the run there: 5 + 1 + 4 and 5 + 0 + 5 of 10, status 5 and 4.

**Can two errors cancel out? Yes, but not so that a constant is wrongly reported as accepted.** I set two marks back on accepted constants and marked two unchecked ones as written, by hand in the hook. The counts balance (5 accepted, 5 refused, of 10), and
nothing says that two were never checked; the status is 4.
- "Accepted" is the kernel's own count, so it stays right.
- An error that hides a constant lowers the sum by one. To cancel it, another must raise the sum: an accepted constant told as refused (the status is then never 0) or counted as not checked (the PARTIAL line then appears).
- So status 0 without a PARTIAL line still means that the kernel accepted every constant met, but for those left out. I know of no module that causes either error now.

### K2

- Outside a session, with an input that may be lent: refused as invalid, the same environment, all 6,416 bytes of its record unchanged.
- Today's one caller, `kss-grown`, comes after a step, and a step cannot open without a session (`lf-input-open-ok?` asks for the same field). So the new condition is always true there.
- `tests/core/{environment,env-session,session-refusals}.fs` and `tests/bridge/session.fs` pass.

### The reasons for W1, W2 and W6

- **W1 holds.** I read the imports of all 11,595 module files of Lean 4.35.0, Mathlib and its packages, and followed the first import down: 11,594 begin with `Init.Prelude`. The other is `Init.Grind.ToInt`, which imports nothing;
  alone it is accepted (5 constants, status 0). See N3 for the wording.
- **W2 holds.** It ends with status 5 and claims nothing.
- **W6: leaving it is right, the reason is not exact.** Only a type, constructor or recursor can rightly be met and not yet written when it is named again; for a theorem or definition that always is a cycle, so its kind would tell. It fails closed, and only the text of the reason is missing.

### Low

- **N1.** A right block is refused when a bad block that claims it comes first: with `lost` (`all` = `[lost, True]`) before `True`, `True` and all that rests on it are refused (3 accepted instead of 8, status 4). The kernel saw True only inside
  the bad block. It fails closed and names `lost`; with `lost` later the same `True` is accepted. Say in the header that the answer depends on the order here.
- **N2.** Two faults of mine survive `tests/cli/library.fs`: after a stop, the constants met before are no longer asked for (a refused one is then counted as not checked); and after an early end, a written constant is counted as not checked too
  (the run would then end with the false alarm of status 5). One assertion each: a cut before a constant that was refused earlier for its user, and a session that breaks inside a block.
- **N3.** `COMMAND_LINE.md` says Lean's own library's first module has `Eq` and the quotient. That is true of `Init`, not of a module that imports `Init.Grind.ToInt` first. No module of Lean or Mathlib does.
- **N4.** The header of `library-session.fs` could say what the self-check cannot see (above), so that slice 2 does not lean on it alone.
- **N5.** LOG.md, below.

### The two LOG rows

- Both say what was reviewed and found: ranges, files, counts (1, 4, 5, 7 and 1, 1, 2, 6) and what stays open agree with the reports.
- To change: the second row still says that the fixes after c36d921e are not re-reviewed. Add a row for `c36d921e..0e1e19fc` with this section, and copy the section into the saved report.

### Style and reuse

- `forth-metrics.py` on the 8 changed source files: no new or changed word over 5 lines (two older ones in environment.fs have 6), no new global; the new count is a field of the context record `lib`. `check-duplicates.py`: none new. Searched for `count-index`, `left-kind`, `place@`: each now has one definition and is used by its callers.

### What was run

- One process at a time: the 180 runs in one Gforth process, the two spoiled runs, four runs of `bin/leanforth check --olean ... --session`, four test files, 5 planted faults (3 caught, 2 under N2), one Lean script over the module files' imports.
- Not run: the tier, `test_olean.py`, the 48 planted faults, Mathlib's constants (the author's runs are recorded above).

### Answers (branch tr-lib2)

- **N1** and **N4**: said in the header of `library-session.fs`. **N3**: corrected in `COMMAND_LINE.md`. **W6**: the reason above is corrected.
- **N2** fixed: two tests in `tests/cli/library.fs`, faults `trlib2-stopped-forgets-the-met` and `trlib2-written-not-checked`.
- **N5** done.
