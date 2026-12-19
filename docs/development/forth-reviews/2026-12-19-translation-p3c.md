# Forth review: translation route part P3c (branch tr-p3c, head 7d05847b)

Ranges reviewed: Scope A `d0aea617..7d05847b -- src` (full review); Scope B `74077e1c..d0aea617 -- src`
(the fixes of the P3b re-check, .claude/work/2026-12-19-tr-p3b-recheck.md).
Findings: 0 high, 1 medium, 4 low, 1 info; reuse: 0 blocking; style: 2.
Verdict: **changes requested** (M1: a difference from pinned Lean, and a regression against 74077e1c).

## Fixes (branch tr-p3c, one commit a finding; the fix commits read by the coordinator, not re-reviewed)

| Finding | Fixed in | Test that fails without it / fault |
| --- | --- | --- |
| M1 look patience (16 idle looks of any task since a task ran), RUNTIME.md's approximation | 4d410b82 | tests/rt/tasks.fs: 15 looks read and the 16th steps, two tasks' looks count together, a run starts the count, the alternating poll ends, two looks then resolve; Tasks.lean's alternatingPoll (11) and twoLooksThenResolve (false false 5), stable in five native runs; faults p3c-look-patience-one, p3c-looks-never-reset (p3c-first-look-steps removed with the rule) |
| L1 a task's IO.getTID is not main's (process id plus 1) | a97088ce, fault 36861254 | tests/rt/tasks.fs; fault p3c-task-tid-is-main |
| L2 traced defined in both branches | cb1636e4 | read only: no Forth without Gforth 1.0's backtrace was run |
| L3 run.fs's State names the store-backtrace write; store-first, keep-first-backtrace | acbe8fd8 | fault p3c-trace-not-printed follows the renamed traced |
| L4 a stop inside a task traced | 27f3f472 | tests/il/run-cli.fs (Cli.spawnGone); fault p3c-trace-store-always |
| I1 the program image written before lean-code-seal | 80836708 (and 700a2ee2, a comment of L1 wrapped) | documentation (heap.fs, RUNTIME.md) |
| S1 switch table | no change | the table (a CREATE, variable-length entries and a walk) is longer than the four-line IF chain, and adds a global |
| S2 the names first-bt and bt-first | acbe8fd8 | as L3 |

Also: c8bf4f64, IO.Process.getPID gives the process id (a BaseIO cannot fail; the implementer's report), tests in tests/rt/io.fs.
Open: 0.

## Differences from pinned Lean (first)

### M1 (medium, regression): the "second look at the same task" rule hangs or deadlocks where Lean finishes
`src/rt/tasks.fs:188-190` (`looked-again? look poll`), fields `heap-looked heap-looked-runs` (heap.fs),
header tasks.fs:21-23, RUNTIME.md rule 7.
The rule is not Lean's. `lean_io_get_task_state` (object.cpp) only reads the state; tasks progress
because Lean's workers run between looks. It is a one-thread scheduling heuristic, and it has two
failure modes:
1. Polls that alternate between two tasks never step. A loop `hasFinished a; hasFinished b` until both
   are done never ends (a livelock). tasks.fs's own test, tests/rt/tasks.fs:166-167, pins "another task
   looked at between: no step".
2. Two looks at one task before the poller makes what that task waits for step on the second look. The
   task's nested wait then finds nothing to run: an internal panic for a deadlock, status 5.
3. The same class also covers a task that runs until it is canceled: a stepped look runs it for ever.

Reproduction (scratch probe tests/probe/m1.fs, on src/rt/tasks.fs, Gforth 1.0, against pinned Lean 4.35.0 `lean --run`, 3 runs each):

| Probe | pinned Lean | head 7d05847b | head 74077e1c |
| --- | --- | --- | --- |
| alternating polls on 2 spawned tasks | finishes (3/3) | never finishes (10000 rounds) | finishes (round 0) |
| `t <- asTask (wait p.result! + 1)`, two `hasFinished t`, `p.resolve 4`, `wait t` | `false false 5` (3/3) | `INTERNAL PANIC: deadlock` | panic |

The reverse direction (Lean always loops or deadlocks, LeanForth finishes with a result): I found none.
Each step runs a whole task, which is a schedule some Lean with enough workers can take. A wait that Lean
deadlocks on (a promise that is never resolved) is LeanForth's internal panic, status 5, never a result.

Fix: count the looks at unfinished tasks, over all tasks, since a task last ran, and step only after a
patience. This fixes both probes. What remains, a program that looks N or more times before making what
the looked-at task waits for, goes in RUNTIME.md "Where a multi-threaded Lean may differ".
```forth
\ heap.fs: field: heap-idle-looks (looks at unfinished tasks since a task last ran) replaces heap-looked.
16 constant look-patience   \ looks with no task run before a look runs one step
: idle-looks+ ( -- n ) task-runs @ looked-runs @ <> if 0 idle-looks ! task-runs @ looked-runs ! then
  1 idle-looks +! idle-looks @ ;
: poll ( t -- ) idle-looks+ look-patience < if drop exit then step drop ;
```
Tests: both probes, the boundary (look 15 reads, look 16 steps), and a run that resets the count.
Faults: patience 1, and the count never reset. Correct the header and rule 7.

### L1 (low): IO.getTID inside a task equals main's; Lean's differs
`src/rt/io.fs:253`. Pinned Lean (`lean --run`, 2/2): `let m <- IO.getTID; let t <- IO.asTask IO.getTID`
gives `task tid = main tid: false`. LeanForth gives true. RUNTIME.md:208-211 says "the process id for every
task" but not that a program can see it. A Lean with one worker thread gives one id for every pool task,
and it is not main's.
- Fix: `[defined] getpid [if] : io-get-tid ( -- u64 ) getpid current-task @ if 1+ then ; [then]`.
- Test: `io-get-tid` inside a spawned task differs from main's.
- Alternatively, list the difference in RUNTIME.md's differences section.

## Other findings

### L2 (low, portability): the Gforth-dependent `--trace-stop` is not isolated
`src/il/run.fs:318-322`.
- On Gforth 0.7.3, `store-backtrace` and `action-of` exist, but `stored-backtrace`, `>bt-entry` and
  `getpid` do not (checked with `[defined]`). So the `[else]` branch's `bt-store ( -- xt ) ['] noop`
  makes `traced` set Gforth's `store-backtrace` to `noop` after the run.
- On a Forth without `store-backtrace`, `traced` does not compile, and that file is loaded by every
  `bin/leanforth`.
- Fix: define `traced` in both branches. The `[else]` one is
  `: traced ( c-addr u -- ) ['] run-name catch ?dup if nip nip .lean-path throw then ;`, with no
  `bt-first` and no `bt-store`.

### L3 (low, step 4a): `traced` writes Gforth's global DEFER `store-backtrace` during a run
`src/il/run.fs:311,321`. The write comes after `context-new`. It is development-only, happens once per
process, and is restored on both paths (checked). `stored-backtrace` is a per-thread user variable
(lib/task.fs:357-366), but the DEFER is shared by all threads, so a P6 worker that THROWs during a
traced run takes `first-bt`.
- Name this write in run.fs's header ("State").
- Rename the pair `first-bt` and `bt-first`, which are easy to confuse: for example `store-first` and
  `keep-first-backtrace`.

### L4 (low, test gap): the reason for `first-bt` is untested
The comment says that `finally` around each task's run would replace the deepest backtrace.
tests/il/run-cli.fs only traces a direct call chain (`Cli.callsGone`). Without `first-bt`, a task would
show Gforth's default behaviour, and that variant survives every test.
- Add a seed whose NAME spawns a task that calls `Cli.callGone`, and assert that the path names
  `Cli.callGone`.
- Plant `first-bt` as `bt-store execute` (it always stores).

### I1 (info, M2 re-entrancy): hook state is process-wide, as the program image is
`lf-rt-hooks`' DEFERs (words.fs, io.fs:210) are written only while a seed loads, and `rt-bind` refuses
once `lean-code-sealed?` (decls.fs:198). That is the same lifetime as lean-code's words and info records,
which all contexts share. It is not per context, and it does not need to be: the code is one program for
the process. But it is not sealed by `context-sealed?`, and heap.fs's list of "four process-wide
exceptions" does not name the program image. Add one line to heap.fs and RUNTIME.md "State": lean-code, the
info records and the hooks are written before `lean-code-seal`, read-only after it.

## Scope A checks that passed
- `sharecommon-quick` (object.fs:322) matches Lean:
  - Init/ShareCommon.lean:116-117 is `def ShareCommon.shareCommon' (a : @& α) : α := a`, so the
    argument is borrowed and the result owned.
  - sharecommon.cpp:440-466: `visit` returns `a` or a shared copy, always `lean_inc_ref`'d, and never
    decs `a`. The C prototype's `obj_arg` is misleading; the comment at 290-298 confirms that the caller
    keeps it alive.
  - So `dup inc` is right. Boxed scalars are checked by `7 box` in the test.
- `io-get-tid`: process.cpp:340-352 (Linux `SYS_gettid`, 0 on Emscripten). The main thread's tid is the
  pid. On engines without `getpid` it gives 0 (0.7.3: no `getpid`). For tasks, see L1.
- `--trace-stop`: `traced` CATCHes, then rethrows the same code, so the status is unchanged.
  - A run that THROWs prints no result.
  - A successful run prints nothing extra; the run-cli test gives `0 false`.
  - `name-run` is reached only after `no-init-stop`.
  - My fault F2 (swallow the THROW) is caught by run-cli.fs.
- u32-mask swap (tasks.fs:87): `$10000 dup * 1-` is `$ffffffff` on 64- and 32-bit cells. The behaviour
  is unchanged, and lib/u32.fs is reused.

## Scope B (74077e1c..d0aea617) checks
- H1 is fixed. In load.fs, `fresh` refuses an L of a known name, `ld-lazy-open` with `lazies-closed` (at
  M and at the end) refuses an L whose F never comes, and `initialised` refuses an N of a closed term.
  - tests/il/il.fs:493-508 cover all five of the re-check's cases: each is refused at its line with
    outcome invalid, never exit 0. Faults p3c-lazy-of-known-name, -never-declared and
    -init-of-closed-term cover the three checks.
  - Q after L is safe: `emit-forward` keeps `info-lazy`, so `const,` compiles `lazy@`. Q before L is
    refused, which fails closed.
- M1: see above. The rule fixes stateThenResolve with one look but adds the alternating livelock.
- M2: see I1. `rt-bind` gives three outcomes (bound, shadowed and reported, sealed), and `rt-search`
  searches the hooks after lf-rt.
- L5 is fixed and its restores are correct:
  - `finally ( i*x x xt free-xt )` with x = the task that was current: `as-current` drops it, and
    `current-again` restores it after a return and after a THROW.
  - `run-worker` gives the waiter's beats back the same way.
  - Faults p3c-throw-leaves-task-current and -keeps-worker-beats cover it.
- `task-bind-core`: `rot swap` equals `>r swap r>` on (x f level).
- R1 and R2: `list-first` is in ctor.fs:99, and `fixed-1` and `fixed-2` are in closure.fs:70-71. The new
  lib word `cell-take` (bounds.fs:72) has 3 callers (tasks.fs 2, io.fs 1), and grep finds no other copy
  of the phrase.

## Reuse (step 3a)
- Searched FORTH_LIBRARY.md's inventory, src/lib (bounds, u32, task, context), src/rt, and src/il by name
  (`getpid`, `backtrace`, `sharecommon`, `cell-take`'s phrase `dup @ swap 0 swap !` and `@ 0 rot ...!`,
  `list-first`, `fixed-`).
- `scripts/check-duplicates.py` (in the scratch copy, with the baseline) reports "187 baseline groups,
  none new or grown". `scripts/check-lib-callers.py` reports every src/lib file used.
- Nothing is duplicated, and no library is without a caller.

## Forth style
`python3 scripts/forth-metrics.py --words 10` on run.fs, io.fs, object.fs, tasks.fs, load.fs and decls.fs:
- Size: 485 words; 87% of 1-2 lines, 12% of 3-5 lines, none over 5. Every word has a stack comment, and
  no line is over 90 characters.
- Globals: 19 (CREATE 7, RT-NEEDS 7, VARIABLE 1, XT-TABLE: 4); 1 context member.
- Shuffles: 32 deep shuffles and 117 return-stack operations.
- The longest definitions are 5 lines: load-seed, seed-failed, loader-switch and run-cli.
- tasks.fs: 90 words, 88 of 1-2 lines, 0 globals.

Style findings:
- S1: run.fs:255-258 `switch`'s IF chain grows with `--trace-stop`, and `loader-switch` (5 lines) is the
  same pattern. Use a table of (name, field xt, value):
  ```forth
  create switches  ' rn-init , false , s" --no-init" counted,
    ' rn-trace , true , s" --trace-stop" counted,  ' rn-missing , true , s" --missing" counted,  0 ,
  : switch-at ( c-addr u entry -- flag ) 2 cells + cell-count compare 0= ;
  ```
  The walk sets `entry cell+ @ rn entry @ execute !`.
- S2: the names `first-bt` and `bt-first` (L3).

## What was run
- **Scratch copy**: `git archive 7d05847b` in
  a scratch folder, and of 74077e1c in its `old/`. Nothing was
  run in the worktree except read-only git and forth-metrics.py.
- **Engine**: Gforth 1.0.0 (`.tools/gforth/bin/gforth`), every run under `timeout`. Gforth 0.7.3 only
  for `[defined]` checks.
- **Unit tests**: tests/rt/object.fs, tests/rt/io.fs and tests/il/run-cli.fs pass on head.
- **My faults** (each applied and reverted):
  - F1: `sharecommon-quick` without `inc`. tests/rt/object.fs catches it.
  - F2: `traced` swallows the THROW. run-cli.fs catches it.
  - F3: `io-get-tid` gives 0. tests/rt/io.fs catches it.
- **Probes**: tests/probe/m1.fs on head and on 74077e1c; pinned Lean 4.35.0 `lean --run` on
  M1.lean (3 runs) and Tid.lean (2 runs).
- **Not run**: make targets, the tier, tests/rt/tasks.fs and tests/il/il.fs (the implementer's), the
  frontend e2e fixture, seed-fresh.py, gforth-fast, a native `leanc` build (the interpreter's thread
  pool was used).

## Uncertainties and gaps
- M1's patience value (16) is a judgment call. Any finite value is a legal Lean schedule; it trades the
  livelock against the deadlock window.
- I did not run the M1 probes end to end through a seed: they call `io-get-task-state` directly, which
  is what `IO.hasFinished` compiles to.
- AI review does not replace the owner's review of trusted semantics.
