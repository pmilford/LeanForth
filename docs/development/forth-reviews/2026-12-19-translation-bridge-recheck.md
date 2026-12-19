# Forth re-check: the fix round of the translation bridge review (9152994a..4e0e499f)

Range reviewed: `9152994a..4e0e499f` (branch tr-p4c, read on 4e0e499f; the first review is
[2026-12-19-translation-bridge.md](2026-12-19-translation-bridge.md), range `66872f49..9152994a`).
Read: `git diff 9152994a..4e0e499f -- src` for src/bridge (all 11 files), src/il/decls.fs `il-find` and
`rt-bind`, src/il/load.fs `load-bind`, `load-init` and `load-seed`, src/load/run.fs and bridge.fs,
lib/bounds.fs `finally`, lib/portability.fs `3dup`/`3drop`/`signum`, scripts/leanforth-run.sh. The rt, il
and lib changes that came in with the merges of tr-s1c and main (15b183f6, 67bee036 and the S1 fix round)
were reviewed and logged separately and were not re-read.

Findings: **High 0, Medium 1, Low 5**, style 3.
Verdict: **CHANGES REQUESTED (small).** Every finding of the first review is fixed, and every REFACTOR item
of its ruling is applied. M1 below is a fault that gives wrong terms and that no committed test catches.
Under the first review's own M1 precedent, it blocks the merge until two cases and a fault are added.

What was run (gforth-fast 1.0.0 and pinned Lean 4.35.0; at most 2 processes; every Gforth under `timeout`;
scratch copies only, from `git archive 4e0e499f` and a `git clone --shared` of it; the worktree was not touched):
- The 8 bridge unit tests and `tests/bridge/run-bridge.py` on the scratch copy: all pass, 8592 of 8592 lines.
- 9 planted faults: 7 reverts of the first review's fixes and 3 faults of my own (table below).
- My own probe (not in tests/bridge/fixtures), described under "Fidelity". Pinned Lean gave 300 lines and
  `bin/leanforth run` of its seed (`scripts/dump_ir.lean --file`) gave the same 300 lines.
- `scripts/coverage.py --changed 9152994a` (the `make cover-changed` check): passes, every block on a changed
  line ran. `--file` for mvars.fs, eq.fs, level.fs and lt.fs: 0 never-run blocks each over the unit tests.
- `forth-metrics.py --words 10`, `check-forth-quality.py --warn` (the ratchet holds), `check-duplicates.py`,
  `check-duplicates.py --new-words --base 66872f49 --head 4e0e499f`, `check-lib-callers.py`.
- A Gforth probe of `finally` with a THROW inside the cleanup.
- Not run: any tier, `make test`, the mutant runner, or the implementer's recorded runs.

## Medium

**M1 `src/bridge/mvars.fs:338` `scoped`: a fault in the result-scope merge gives wrong terms, and no
committed test catches it.**
- Fault P2: `rs m rscope-max` becomes `rs m mv-rscope !`. The node's result scope then overwrites the
  outer one instead of being merged with it by max, as scope_cache's lookup and insert do.
- The 8 unit tests and run-bridge (8592 of 8592) still pass.
- My probe catches it on 2 lines, and both are wrong terms, not only different sharing:
  - `fun a => ?qA (?qA #0)`: Lean gives 333 characters of term, Forth 186 with a different hash.
  - `fun a b => ?qA (?qA (F #1 #0))`: Lean 382 characters, Forth 235.
  - Here qA is delayed [x] with pending value `fun w => ?qB (F x #0)`, qB is delayed [y] with
    `fun v => ?qC (G y #0)`, and qC is delayed [z] with `fun u => K z #0`.
- What the fixture lacks: a delayed mvar applied to an argument that holds the same delayed mvar. The
  inner scope's cached results are then valid only in the inner scope.
- Fix:
  - Add the two expressions (with ctxQ's qA, qB and qC chain) to `ctxP` and `probeExprs` in
    tests/bridge/fixtures/Bridge.lean, and regenerate the fixtures.
  - Add the fault `bridge-mvars-scoped-merge` to faults.d/bridge.toml, with the test `run-bridge.py`.

## Low

- **L1 M5's stack sizes are not pinned (scripts/leanforth-run.sh:142).**
  - Reverting `-d 64M -r 128M` to `-d 16M -r 16M` passes every committed test.
  - `tests/bridge/deep.fs` runs under the Makefile's stacks, not `run`'s. BRIDGE.md's "Recursion" table is
    measured with `run`'s stacks, but nothing checks that `run` still has them.
  - Fix: run `bin/leanforth run` on a depth that only the new stacks hold, for example 600,000 (THROW -5 at
    16M), in `run-bridge.py` or a small e2e target. The Lean side is a function such as
    `deepCheck (n : Nat) : String` that builds `F^n leaf` from n and prints the instantiate1 result's depth.
- **L2 `src/bridge/level.fs:144` `lt-hash`: the direction of the hash order is not pinned.**
  - My fault P1 (`a b h lt-hash` becomes `b a h lt-hash` in `level-tests`) survives every test.
  - Under quickLt, expr_lt compares the expression hashes first, so through the externs this branch decides
    only on a hash tie of the expressions. tests/bridge/inner.fs already tests branches the externs cannot
    reach directly.
  - Fix: add `T{ a b true level-lt? b a true level-lt? -> f1 f2 }T` there, for two levels of equal depth and
    kind with known hashes, where f1 is `hash a < hash b` (level.cpp is_lt). Add a fault for the line.
- **L3 `src/lib/bounds.fs:186-190` `finally`: a THROW in the cleanup is not described or tested, and the
  comment is wrong about where x waits.**
  - The behaviour is sound: free-xt always runs, and its THROW is passed on.
  - When both xt and free-xt throw, the caller sees free-xt's code and xt's code is lost. My probe: xt throws
    -79, free-xt throws -77, the caller's CATCH gives -77 and x is freed. When only free-xt throws, the
    caller gets -77 and its CATCH restores the depth.
  - The comment says "x and free-xt wait on the return stack", but they are locals.
  - Fix: write "x, xt and free-xt are locals; a THROW of free-xt is passed on in place of xt's". Add the test
    `: fin-free-thrower ( x -- ) freed ! -77 throw ;` with
    `T{ 0 freed ! 9 ' fin-thrower ' fin-free-thrower ' finally catch nip nip nip freed @ -> -77 9 }T`.
    The bridge's free words (mv-free, results-free, walk-free, eq-free) do not throw, so no caller is wrong.
- **L4 `src/bridge/words.fs:90-94` `import-make`: rule 4a is met for the import records, but not for the
  list head.**
  - The `imports` VARIABLE is written by `import:` and `import-boxed:` with no seal check. An `import:`
    after `lean-code-seal` makes an import and links it.
  - At run time no Lean code can define words, so this is harmless today.
  - Fix: start `import-make` with `?unsealed`, one word, and add a test line beside imports.fs:25.
- **L5 tests/bridge/imports.fs:17-21 does not test what its comment says.**
  - The comment says il-find is tested on "a missing word's stand-in", but no line asserts the
    lf-rt-missing branch. The branch runs at support.fs's bind, but no result is checked.
  - Fix: add `T{ s" expr-mk-app" il-find s" expr-mk-app" lf-rt-missing search-wordlist drop = -> true }T`,
    or a name the seed binds by an X record.
  - Also, imports.fs:18 reads a defer with Gforth's `>body @`. Use the standard `action-of bridge-find`
    (Forth-2012 CORE EXT; Gforth 1.0 has it).

## The first review's findings: fixed or not, and reverts

| Finding | Status | Revert of the fix, in a scratch copy |
|---|---|---|
| H1 lift cache key and value | fixed (64046e09, `lift-remember`, C++ m_cache and m_saved) | **caught**: mvars.fs, report.fs, run-bridge 8573/8592, my probe 22 lines |
| M1 test classes | fixed: F1-F5 are faults in faults.d/bridge.toml, ctxP is in the fixture, the memo sweeps are in 5cfd101d | F2 (binder info) **caught** by report.fs and run-bridge 8590/8592; F4 (32-bit cut) **caught** by report.fs and run-bridge 8591/8592 |
| M2 coverage debt | fixed: cover-changed passes; mvars, eq, level and lt have 0 never-run blocks; BRIDGE.md no longer states debt | (two `unreachable:` entries, see below) |
| M3 eager bind, seal | fixed (f9efffb3, bfb12a2e): `load-bind` hook, `bridge-bind` with `?unsealed` | **caught** by imports.fs (`?unsealed` disabled); L4 remains |
| M4 reuse | fixed: `finally`, `3dup`/`3drop`, `signum`, `ctor-2`, `option-some`, `list-cons`, `local-var?`, `find-run`, `in-body` | `mv-run` without `finally` **caught** by mvars.fs and deep.fs |
| M5 depth | fixed: `-r 128M`, BRIDGE.md table, deep.fs | `-r 16M` **survives** (L1) |
| L1 rev with n = 0 | fixed (`n 0= rev 0= and`) | **caught** by report.fs and run-bridge 8590/8592 |
| L2 memo-each | fixed: fault `lib-memo-each-oldest`, profile with measured sizes | |
| L3 raw offsets | fixed: `past-data`, `gen-at`, `level-at`, `rs-at`, `depth-at`, `scope-at` | one left, style S2 |
| L4 fields as registers | fixed: `bind-fvars ( a fvars m -- saved )`, mv-args and mv-fvars gone | |
| L5 | no change needed | |

## Fidelity of the new code (step 1), against instantiate_mvars.cpp, level.cpp and expr_lt.cpp

- `lift-remember`, `lift-cache`, `lift-origin`, `redirect` and `origin!` match lift_fn::apply:
  - the range test comes first, then the bvar case, then the redirect on `!is_likely_unshared` with
    `cutoff <= amount`, then `cache_it = cutoff == 0 || shared`;
  - e is saved in m_saved, r is cached under (e, cutoff, amount), and the origin is inserted only at cutoff 0
    and never overwritten (`memo-at if exit`).
- The refactored eq.fs node test (`2over decided` ... `below-root=`), replace.fs's `in-body`, and the level
  and lt rewrites keep the old stack paths; I traced each branch.
- **My probe (my own cases, none in the fixture)**: a context `ctxQ` with 22 assignments, 42 instantiateMVars
  expressions and 6 levels in it, and 10 terms through `caseLines`. **300 of 300 lines equal.** The cases:
  - delayed chains three deep (qA, qB, qC), with lifted arguments that hold loose bvars under 1 to 3 binders,
    extra arguments, and no arguments;
  - pending values with a let (both nondep values), mdata and a projection, and delayed applications inside a
    let value, a let body, a let type, mdata and a projection, and as a projection's function;
  - a beta of an assigned mvar inside a pending value; a pending value that is unassigned, or that holds an
    unassigned mvar; a regular mvar assigned to a delayed one;
  - an inner pending value that uses the outer's fvar, and an inner fvar that shadows the outer's name;
  - the same delayed argument shared twice, and a delayed mvar nested in its own argument;
  - bvars at 70000, and lifts to 1048574;
  - level mvars in sorts and consts, and in pending values under a forall; max and imax simplification with
    `?qz := 0`; a non-lambda pending value with extra arguments; a delayed mvar with zero fvars.
- **Differences from Lean: none** on the probe. Fault P2 showed that the probe reaches what the fixture does
  not (M1).
- Not compared: a lift past 2^20 - 1. Pinned Lean ends the whole `#eval` with "INTERNAL PANIC: too many bound
  variables", so such a case cannot share a report with others. The port's THROW -4310 for it is documented
  and was not exercised here.

## The eager binding and the seal (M3)

- **The import records** are written by `bind-one`, once per record, by `bridge-bind` only.
  - `bridge-bind` runs from the `load-bind` hook in `load-init`, after every seed is compiled and before any
    initialiser. With `--no-init`, `initialise` calls `load-bind` alone.
  - After `lean-code-seal`: `bridge-bind` aborts (`?unsealed`, tested), `load-init` and `load-seed` return
    invalid, and `rt-bind` returns false (tests/il/il.fs:496-512).
  - So nothing binds or rebinds after the seal. A bound record is never rebound (`im-xt @ if drop exit`).
    An import bound to an lf-rt-missing stand-in still follows a later X record, because the stand-in reads
    its own body cell. This is as before the fix.
- **`bridge-find`, `bridge-sealed?` and `load-bind` are DEFERs**, so module-level cells. They are written
  only at load time, by src/load/run.fs (and by tests). No run-time path writes them (checked with grep).
  This is the same standing as the 12 xt-tables, which the first review accepted.
- An unset `bridge-find` THROWs -9 on Gforth 1.0, which fails closed.
- **New module-level state in the range:**
  - the `imports` VARIABLE: the list head, written by `import:` at load (L4);
  - each import's `im-xt`: written by `bridge-bind` before the seal;
  - the defers above.
  - `ld-first-failed` and `ld-twice` are fields of the loader record, not globals.
  - No new state is written by a call.

## finally (lib/bounds.fs:190)

- `{: x xt free :} x xt catch x free execute throw` is correct on every path:
  - success: the results are kept, free runs, and `0 throw` does nothing;
  - xt throws: free runs, and the code is passed on;
  - free throws: its code is passed on (L3).
- Locals across CATCH are standard Forth-2012.
- The profile in FORTH_LIBRARY.md is present: the algorithm, constant cost, 13.5 and 9.6 ns a call, the
  callers, and the faults `lib-finally-throw-unfreed` and `lib-finally-not-freed`. Unlike memo-each's row,
  it gives no call counts from a real run (BridgeTest.report). That is not required, because finally takes
  no size.

## The 39 excused small copies and the 2 "unreachable:" entries

- **Copies: justified.** check-duplicates `--new-words` reports none new.
  - 31 are one-word field readers of Lean's constructor layouts: 24 in expr.fs, plus level-id, d-fvars,
    d-pending, s-value, up, e-result and e-gens. Named fields are what the style guide asks for, so this is
    correct. A defining word such as `: ctor-field: ( i "name" -- ) create , does> @ ctor-get ;` would take
    the 31 off the list, but it is optional.
  - 4 are update words, one per constructor, as Lean has.
  - `from-start?`/`at-start?` are `nat-le` against `nat-eq`, two tests.
  - `lsucc`/`sort1` are two node kinds.
  - rt has no reader to reuse: the only `0 ctor-get` word there is io-result-get-value, of another type.
- **bvars.fs:51** (`shift-step`'s `2drop false`): justified.
  - A bvar that is not `below?` has `start < loose-bvar-range <= idx + 1`, so `from-start?` is always true,
    with the range saturated or not.
  - The block stays as the C++'s `if (is_var(m) && bvar_idx(m) >= s1)` shape.
- **bvars.fs:83** (`inst-bvar`'s `k 0< if false exit`): justified on the same argument
  (`offset < range <= idx + 1`).

## Planted faults of my own

| Fault | Result |
|---|---|
| P1 level.fs:148 `level-tests`, hash order reversed | **survived** every committed test (L2) |
| P2 mvars.fs:338 `scoped`, result scope restored instead of merged | **survived** the committed tests; caught only by my probe, with wrong terms (M1) |
| P3 scope.fs:51 `entry`, level and result scope written to each other's slot | caught by tests/bridge/maps.fs |

## Reuse (step 3a)

- Searched: FORTH_LIBRARY.md's rows for bounds.fs (finally, cell-with), portability.fs (3dup, 3drop, signum)
  and memo.fs (memo-each), and the word index.
- Grep of src/ for the copies the fix round removed (`import-find`, `guarded`, `some`, `cell2`, `var?`,
  `leaf2?`, `sign`), for `0 ctor-get` readers in src/rt and src/il, for `2each`/`both-cons?`, and for other
  run-and-free frames. `lfr-finally` (front/tactic-run.fs:573) marks a flag and frees nothing, so it is
  another operation.
- check-duplicates: 187 baseline groups, none new or grown. `--new-words` against 66872f49: none new,
  428 excused. check-lib-callers: passes.
- Results:
  - The bridge now looks up no name: `il-find` lives with the word lists it searches (src/il/decls.fs).
  - Every library word the fix round added has callers: finally has 4, 3dup and 3drop are in the bridge and
    statement-forms, signum in bigint and level.
  - No reuse finding.

## Forth style

`python3 scripts/forth-metrics.py --words 10 src/bridge/*.fs src/load/bridge.fs src/load/run.fs`:

| Metric | First review | Now |
|---|---|---|
| Words | 469 | 472 |
| 1-2 lines | 366 (78%) | 358 (75%) |
| 3-5 lines | 96 | 113 |
| 6-10 lines | 7 | 1 (mk-max, 7 lines, ACCEPT, with its comment) |
| Globals | 32 | 31 (17 import:, 1 import-boxed:, 12 xt-table:, 1 VARIABLE) |
| Locals | 0 | 84 |
| Deep shuffles | 158 | 32 |
| Return-stack operations | 370 | 107 |
| Lines over 90 characters | 61 | 0 |

The longest words after mk-max are 5 lines.

`check-forth-quality.py --warn`: the ratchet holds. The 7 warned commits are this range, and this report is
their review.

- **The baseline is raised only for ACCEPT rows.**
  - 23fbdd74 adds the bridge files.
  - The rows above the new-file limits (0.15 shuffles, 0.5 return-stack operations a word, no long words or
    lines) are exactly the ruling's ACCEPT rows: data.fs rstack 16, level.fs long words 1, and the globals of
    mvars.fs (5), expr.fs (18) and eq.fs (2).
  - The other bridge rows are within the limits and record xt-tables, defers and the import list (M3).
  - The il and lib raises in the range are 15b183f6 and 67bee036, from the S1 rounds, logged separately.
- **The ruling's REFACTOR items are all applied, as written or better:**
  - mvars.fs: written, assigned, redirect, origin!, lift-cache, s-entry, lmap, args, delayed, and
    `delayed-of` for app2; bind1 and bind-fvars take their data on the stack;
  - bvars.fs: `walk-sets` in its 4 callers, var-index and inst-bvar with locals;
  - scope.fs: scope-insert, re-find and entry with locals, offsets named;
  - expr.fs: the update words with locals, and same2?, keep and `4 roll` gone;
  - eq.fs and replace.fs: `finally`;
  - lt.fs: `entry<=>`, and kvmap< in 3 lines;
  - level.fs: level-lt? and levels-lt? as written;
  - every long line wrapped.

Style findings:
- **S1 mvars.fs:257-260 `rc-delayed`** keeps `2 pick 2 pick rot` and `2 pick`. Use locals, as its
  neighbours do:
  ```forth
  : rc-delayed ( e m mid -- flag ) {: e m mid :}
    e m mid delayed-of 0= if false exit then
    dup d-pending m resolvable-pending? swap dec if e m args-resolvable? else false then ;
  ```
- **S2 mvars.fs:99 and 101 `lmvar`** reads `l 0 ctor-get` twice, a raw offset beside the named `level-id`
  (level.fs:72, visible through bridge-open). Write `l level-id`.
- **S3 eq.fs:135 (the node test)**: `2over decided if nip nip nip nip exit then  3 pick expr-kind ...`.
  Four nips and a `3 pick` over `( a b eq root? )`. With locals, `{: a b eq root :}` then
  `a b decided if exit then  a expr-kind atom-kind? if a b atom-node= exit then
  root if a b eq compound= else a b eq below-root= then` reads straight. Optional.

## Remaining uncertainties and test gaps

- I did not run the mutant runner over faults.d/bridge.toml. My reverts stand in for 6 of its faults.
- The coverage by file was run for 4 of the 11 bridge files: the four that held 54 of the 66 never-run
  blocks. The others are covered by `--changed 9152994a` only for their changed lines.
- My probe's terms are built from `n`, so no node is a closed constant. Sharing lines (`shareSig`) were
  compared and agree, but the sharing of the input itself (`same`) depends on Lean's compiler.
- An AI review does not replace the owner's required human review of trusted semantics and interfaces.
