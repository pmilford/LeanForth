# Review of tr-lib1: slice 1 of ADR 0025, a library checked once in one session

- Range: the 9 non-merge commits of `tr-kmem..b1cc2b61` (a9f3fa37 to b1cc2b61). Read on b1cc2b61, design 412b355d (tr-s4-adr, "proposed").
- Reviewer: independent AI review, Opus 5.6, 2026-12-22. It does not replace the owner's decision on the kernel part.
- Findings: 1 high (trust), 4 blocking by rule (1 kernel test, 3 reuse), 5 medium, 7 low.

## Verdicts

1. **Forth review (session command, bridge, reader): NOT YET.** T1 and R1 to R3 come first. T1 is a false "accepted" in the report. No false theorem reached the kernel.
2. **Kernel review (`kss-set-grow`, 89d48af9 and d1cc1b24): SOUND AS READ, merge after K1.** I found no way to get a slot into a grown set that `kss-set` would refuse.
   K1 is a missing test of a property the soundness rests on. The owner's yes to ADR 0025 D11 is still needed: the ADR is "proposed" and on another branch.

## The constant that was NOT PROVED

It is **`sorryAx`**, Lean's own axiom in `Init.Prelude` (Prelude.lean:794). It is counted because it is itself an axiom outside the allowlist; nothing rests on it.
- By our kernel: `Init.Prelude --session` gives 1 NOT PROVED, and `check --olean Init.Prelude` prints `sorryAx: accepted; axioms: unlisted; NOT PROVED: depends on sorryAx`.
- By pinned Lean: a script of mine read the module files in Mathlib's import order up to 100,020 safe constants. `sorryAx` is the only axiom outside the allowlist, and no constant there names it.
- I did not repeat the 100,000 run. That its one constant is `sorryAx` follows from these two facts and its count of 1.
- The report does not say this: it gives a number and no name (M1).

## High

**T1. A constant that was never checked is reported as accepted, status 0.** `src/bridge/library-session.fs:65` (`checked-one`).
- `cl-dump` of a constructor or recursor writes its *type's* block (`closure.fs` `ctor`, `rec`). If the block does not list that constructor, nothing is written, the closure stays ok, and the hook gets `true`.
- Reproduction: a module with `strayCtor : False`, a constructor that says it belongs to `True`, and `strayRec : False`, a recursor of `True`.
  - `--session`: `2287 constants of 2 modules accepted in one session, 0 refused`, **status 0**; neither is mentioned.
  - without `--session`: `error: module files: the constant 'strayCtor' was not written`, status 4.
- The kernel stays safe: a theorem that uses `strayCtor` is refused (`refused: useStray: invalid`).
- Only the count `cl-done` leaves it out. A caller that trusts the hook, as slice 2 will, takes it as checked. The header promises "true, accepted".
- Cause: `module-export.fs` has this guard (`unwritten?`, `complete`, lines 126-133); the new caller did not take it over.
- Fix, tried in a scratch copy: both constants are then refused by name with status 4, and `tests/cli/library.fs` passes. Put the test in `closure.fs` and let `unwritten?` use it too:

      : cl-written? ( cinfo -- flag ) mark 2 = ;
      : unwritten ( name -- ) s" the constant " s"  was not written" said ;
      : written-or-refused ( name -- )
        cl-ok? 0= if drop exit then
        dup library-finds cl-written? if drop else unwritten then ;
      : checked-one ( name -- )
        dup library-finds left-out? if drop exit then
        session-begun dup ks-dump dup written-or-refused
        cl-ok? if true tell else refused-one then ;

- Tests needed: a small fixture with a stray constructor and a stray recursor, and a planted fault that takes the guard out.
- Same blind spot: my fault `left-out? if true tell exit then` (an unsafe constant told as accepted) **survives** `tests/cli/library.fs`. Assert what the hook gets for `SmallUnsafe`.

## Kernel part: `kss-set-grow` (`src/kernel/env-session.fs`)

**What I checked**
- The argument holds. `first` is at or above the length the old set covers, so no older slot's lookups can change. New slots are asked rules (i) to (iv) against the whole set, and rule (i) walks all slots of the name, older ones too.
- A set's record does not move; only its bits do, and only the record points to them. No stale pointer. The old number names nothing afterwards.
- Heap refusals during a growth: the one allocation it makes was refused once; the answer was full, and length, bits and number were unchanged.
- The library set after every growth against a fresh choice of slots, by a check I built in: 928 growths in `tests/bridge/{session,add-decl,recheck}.fs` and `tests/cli/library.fs`, 0 differences (a few growths were refused on purpose by those tests; there the set was let go, as intended). User slots lie between library slots in these.
- `first` = 5000, -5 and n = max-n: invalid, set unchanged.

**K1 (blocking for the kernel part). No test shows that a refused slot stays out later.** `kss-shortened`, line 350.
- Fault: restore the length but leave the bits on. Both kernel test files **pass**.
- With that fault, a second `c` refused by rule (i) (slot 10) is in the set after the next good growth: 10 is below the next `first`, so no rule is asked of it. Two slots of one name is the case that once gave a proof of False (ADR 0012, B1).
- The code is right today: the same probe gives 0. The planted fault `trlib1-grow-keeps-a-refused-slot` does not cover it, as it drops the length too.
- Test, tried: passes on b1cc2b61 and fails with the fault. Put it before `kss-close` near the end of `tests/core/env-session.fs`, and plant the fault:

      T{ s" one" h add -> 11 2 outcome-ok }T
      T{ h 11 2 kss-set-grow swap to h 10 h kss-admitted lf-vset-has? 12 h kss-admitted lf-vset-has?
         -> outcome-ok false true }T
      T{ h 5000 1 kss-set-grow h 11 max-n kss-set-grow -> h outcome-invalid h outcome-invalid }T

**R1 (blocking, reuse).** `kss-bits-moved`, `kss-widened` and the field `kss-set-wider` rewrite `lib/blocks.fs`'s `block-resize`. With the library word the field goes away. Tried: `env-session.fs`, `session-sets.fs` and `bridge/session.fs` pass.

      : kss-cleared ( vset cells -- )   \ the cells from the old room on zeroed; the new room
        2dup over kss-set-room @ tuck - cells >r cells swap lf-vset-bits @ + r> erase
        swap kss-set-room ! ;
      : kss-widened ( vset cells -- outcome )
        over kss-set-room @ 2dup u> 0= if drop 2drop outcome-ok exit then
        2* max 2dup cells swap lf-vset-bits block-resize
        dup ok? if >r kss-cleared r> else nip nip then ;

**Other faults of mine in this part**
- Caught: length not restored, a failed join ignored, room not updated, not-ready accepted, only the first slot joined, rules not asked.
- Survive: `first` past the end (K4) and n unbounded (K9), both still stopped by `kss-slot-ok?`, so the answer stays invalid (the third test line above pins that answer, not the guard); length moved on before the room is there; old block not freed; and the line `v lf-env-set = if lf-env-clear then`, which looks redundant, as `kss-same` clears the candidate on every successful growth. Remove that line or say why it stays.

## Blocking by the reuse rule

- **R2.** `ls-tenths` (`src/cli/library.fs:38`) with `10 type-right` is `.tenths ( u width -- )` of `src/import/ndjson-count.fs:133`. Move `.tenths` to `lib/decimal.fs` and use it in both.
- **R3.** The walk over folders parted by colons is written twice: `mp-in-path` (`module-parts.fs:169`) and `olean-in-folder` (`src/cli/olean.fs:56`). One shared word, or keep with each file read the folder it came from. The second also cures L1.

## Medium

- **M1.** NOT PROVED constants are not named (`library.fs:74`). `check` names each and its axiom. `cli-not-proved.` works in the session as it is; tried, it prints `byAx; NOT PROVED: depends on myAx`:

      : ls-slot-axioms ( d -- )
        dup lf-env-axioms ok? 0= if 2drop exit then
        outcome-ok over not-proved? if over dup cli-name. cli-not-proved. cr then
        outcome-ok swap cli-tally-proved drop ;

- **M2.** A run cut by `--constants` ends with the same sentence and status 0 as a whole one: `100 constants of 1 modules accepted in one session, 0 refused`. Say `stopped at --constants 100; the rest was not checked`.
- **M3.** Unsafe and partial constants are left out in silence. Without `--session` the report says `left out: 53 unsafe or partial constants, not checked`. The new section of `COMMAND_LINE.md` says "the same constants" and does not mention it.
- **M4 (style).** `env-session.fs` gets 8 words with locals, the first in all of `src/kernel`, `src/core` and `src/import`; FORTH_STYLE section 4 asks for factoring. For example (tried, tests pass):

      : kss-below-end? ( first n -- flag )   \ n slots, at least one, from first are there
        over lf-input-count u< 0= if 2drop false exit then
        1 rot lf-input-count swap - 1+ within ;
      : kss-above? ( vset first n -- flag )
        over >r kss-below-end? swap lf-vset-length @ r> u> 0= and ;

- **M5.** The branch names ADR 0025 in five files, but the ADR is not on it, and ADR 0012 Amendment 3 does not mention growing. Merge the ADR first or together.

## Low

- **L1.** `olean-in-folder` takes the first folder that is a prefix: with `a:a/b`, the file `a/b/C.olean` becomes `b/C.olean` in a snapshot's identity, not `C.olean` (run).
- **L2.** Each refusal walks every mark (`cl-again`): 0.36 ms at 50,000 constants, 5.9 ms at 700,000 (measured). 100,000 refusals would add 10 minutes.
- **L3.** When the session cannot open (memory), the constant is told as refused and the run then throws -4310: 68 of 140 single heap refusals in a run of `SmallTwo` ended so. It fails closed. From reading, not traced: `cl-again` works on a closure that `ks-close` has already freed.
- **L4.** Twins: if the first proof is wrong and the second right, the theorem is refused, twice in the count (`TwB`: 3 refused); `check --olean` accepts it. A wrong second proof is never looked at. The documentation says "the first is checked"; keep this in mind for D6.
- **L5.** `--resources` is accepted with `--session` and does nothing.
- **L6.** No planted fault for the step clocks (`step-write`, `step-set`, `step-check`); the tests only count columns.
- **L7.** `refused: useStray: invalid` gives no reason. T1's fix gives one here.

## Speed and memory at 700,000 constants

- Reading the memory size after each constant costs 16 us (11 s in all), a step's clock 1.8 us. Neither matters.
- The set's cost no longer grows. If a growth fails for memory, the next step makes the set anew with every rule asked: ADR 0012 gives 518 ms at 25,000 slots, so expect many seconds, once.
- The session's room is 2^28 expressions on this branch; the ADR's fact 6 (2^22) is out of date.
- The large jumps come from `lf-pool-grow`, as the ADR says; I did not measure it again.

## Other attacks tried, all fail closed

| Case | Result with `--session` |
|---|---|
| a theorem and an axiom of one name in two modules | run ends, status 2, both modules named |
| two definitions of one spelling whose stored name hashes differ (file patched) | second refused, "name already declared"; what rests on it refused |
| a quotient constant with a name of its own, type False | refused, unsupported |
| 4,000 theorems that rest on a refused one | all refused, none counted as accepted |
| `--constants 1` where the first constant needs others | 12 constants, whole blocks only |
| each of 140 heap requests refused in turn | in every run that ended without a throw, as many told accepted as were checked |

`--constants` cannot cut inside a block: the stop is asked only between two constants.
A changed module file is read once and checked for what it says; nothing is stored.

## Reuse: what was searched

- `LIBRARY_WORDS.md` for resize, grow, bits, columns; `grep` over `src/` for the one-decimal format, `before-char`/`after-char` on colons, `VmRSS`, `mark 2`, `0= if 0 then`.
- `check-duplicates.py`: 185 baseline groups, none new. `check-lib-callers.py`: clean. Neither sees T1, R1, R2 or R3.

## Forth style

- `forth-metrics.py --words 10` on the 10 source files: 1,047 words, 64% of 1-2 lines, 34% of 3-5; the 16 longer ones are all in `leanforth.fs`. No word without a stack comment.
- New files: `library-session.fs` 15 words and `library.fs` 25, none over 5 lines. `check-layers.py`: clean. `check-forth-quality.py` needs a git checkout and was not run.
- New state: the context records `lib`, `ls`, `ts`, and fields in `mp`, `ks`, `kss-set`. No new global.
- Well done: the hooks of the reader, the shared `clash-text`, and the grown sets compared with sets made at once for every mask in `session-sets.fs`.

## What was run

- Tree exported with `git archive`; Gforth 1.0.0 (`gforth` for tests, `gforth-fast` for commands), Lean 4.35.0.
- Test files: `tests/core/{env-session,session-sets}.fs`, `tests/cli/library.fs`, `tests/bridge/{session,recheck,add-decl}.fs`.
- 23 faults planted, 12 in the kernel part and 11 in the bridge and command. Of the 11, 6 are caught by `tests/cli/library.fs` or `tests/bridge/session.fs`, and one (a set that cannot grow is kept) by `tests/bridge/recheck.fs`. Four survive `library.fs`: the unsafe constant told as accepted (under T1); the hooks left set after `lib-free`; the going on after a refused index, which changes nothing, as the loop stops by itself; and the wrong folder taken, which belongs to `tests/cli/olean.fs`, not run with it.
- 15 small modules: 14 made with Lean, one a patched copy.
- Not run: `test_olean.py`, the elab corpora, the tier, Gforth 0.7.3, Mathlib's constants with our kernel.
END OF REVIEW

## Answers

By the agent that made the fixes (Opus 5.6), 2026-12-22. tr-lib1 at c36d921e, not pushed; ADR 0025 merged in (1ce8855f), still "proposed". Commits: **D** d8b23bfc (decimal), **K** c1cc61a5 (kernel),
**S** 3d4348ed (session, report, reader), **T** 9e0b5779 (sharper tests), **M** c36d921e (measurement, fault names). The new code has had no independent Forth review yet.

- **T1** fixed (S, T). `closure.fs` refuses, after every dump, a constant its own dump did not write, for every caller; the session asks again; the total is counted from the kernel's slots (`ks-accepted#`), and met - left out - refused - accepted is told as "not checked" (status 2 when no stop explains it).
  Tests: `SmallStray` in `tests/cli/library.fs`, `tests/cli/test_olean.py`, `tests/bridge/module-export.fs` (constructor, recursor, whole block, missing type, a user of the stray one met first): status 4 with and without `--session`.
  Faults: `trlib1-stray-constructor-accepted`, `-stray-recursor-accepted`, `-closure-guard-out`, `-session-guard-out`, `-accepted-by-the-writer`, `-unchecked-unsaid`, `-unchecked-exits-0`, `-warned-slot-counted`, `-unsafe-told` (your surviving fault). The missing whole block has no fault of its own: the two guard faults cover it.
- **K1** fixed (K): your test in `tests/core/env-session.fs`, fault `trlib1-grow-refused-bits-stay`; also `trlib1-grow-new-room-dirty`.
- **R1** fixed (K): `block-resize`; the field and `kss-bits-moved` are gone. **R2** fixed (D): `.tenths` is in `lib/decimal.fs`, used by both. **R3** fixed (S): the reader keeps each file's folder, so `mp-in-path` is the only walk; `olean-in-folder` is gone.
- **M1** fixed (S): `NAME; NOT PROVED: depends on AXIOM`; fault `trlib1-unproved-not-named`. **M2** fixed (S): a `PARTIAL:` line with the count left in the modules read; constants of modules not yet read are not counted, as that needs their files, and the line says so; faults `trlib1-partial-unsaid`, `-goes-on-after-stop`.
- **M3** fixed (S): `left out: N unsafe or partial constants, not checked: ...` by kind; fault `trlib1-left-out-uncounted`. `--session` refuses `--json`, so there is no schema to change.
- **M4** fixed (K): no locals in `env-session.fs`. **M5** fixed (merge, K): ADR 0012 Amendment 3 has a paragraph on growing and on the pools, marked proposed and not part of the earlier approval.
- **L1** fixed with R3; test in `tests/cli/olean.fs`, fault `trlib1-folder-that-is-a-prefix`. **L2** not changed: 100,000 constants gave no refusal, and walking every mark is the simple safe way.
- **L3** fixed (S): a session that does not open refuses no constant, it ends the run; heap refusals swept in `tests/cli/library.fs`, fault `trlib1-unopened-session-refuses`. **L4** not changed: written in the header of `library-session.fs`; D6 must keep it in mind.
- **L5** fixed (S): `--session` refuses `--resources`. **L6** faults for the write and check clocks (`trlib1-write-clock-off`, `-check-clock-off`); none for the set's clock, as a test cannot tell it from the rest. **L7** fixed with T1.
- **Your surviving faults:** K4 and K9: the guard was made simpler and the test pins the answer; the redundant `lf-env-clear` line is removed.
- **Item 6, old pool blocks** done (K), kernel code: `lf-pool-alone` frees them once a session has grown the environment. Every reader takes a pool's address anew, slots hold places and not addresses, and a session's input is lent to no other context; the argument is in `environment.fs`.
  The test spoils the freed block; faults `trlib1-pool-old-block-kept`, `-pool-read-after-free`, `-pool-freed-under-jobs`.
- **Gone:** the fault `tr6d-count-unchecked`, with the word it changed.
- **Run:** 26,000 constants of Mathlib's import order beside b1cc2b61, same day, `gforth-fast`: same counts (26,000 accepted, 0 refused, 180 modules), 432 s against 441 s of processor time, 456 against 480 MB. Pinned Lean finds the same 26,000 and 356 left out. Table in ADR 0025.
