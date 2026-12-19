# Forth review: re-check of translation route part P3b (branch tr-p3b)

Range reviewed: `eeed5ca5..74077e1c` (head 74077e1c), the branch's first-parent commits after the
merge of tr-p4d (6759cf2f; the tr-p4d commits are logged in their own rows): the fix round of the
P3a review and the new code of part B.
Findings: 1 high, 3 medium, 8 low; reuse: 1 blocking (R1), 1 low (R2); style: 2 (S1, S2).
Verdict: **changes requested**. H1 is a malformed seed that gives a wrong result with exit 0. M1 and
M2 are differences from pinned Lean: Lean finishes and LeanForth stops. M3 is a step-4a item that
needs a recorded exception and a plan row. R1 blocks under step 3a, but the fix is small.

Scope: src/rt/tasks.fs (87 words), src/lib/fifo.fs, the task changes in heap.fs, object.fs, io.fs and
sync.fs, the lazy closed terms (emit.fs `persistent once lazy@ const, lazy-mark constant-value`,
load.fs `init-one lazy-call? r-lazy declared`, seed format 2), dump_ir.lean (`closedTerm?`,
`exporters`, `exportedImpls`, `importedInits`, `--reached`), `--keep-going` (load.fs, run.fs),
seed-read.fs's shape checks, lib/bounds.fs `counted{ counted+ }counted err-labelled`, and the tests
and faults of tests/rt/tasks.fs, tests/lib/fifo.fs, tests/rt/sync.fs, tests/il/il.fs,
tests/il/bridge-calls.fs, tests/il/fixtures/Tasks.lean and faults.d/p3b.toml. Compared against
the pinned source (eb6cafb7): runtime/object.cpp 722-1352 and 2941-2950, runtime/io.cpp
1544-1600, lean.h 3514-3521, Lean/Compiler/LCNF/EmitC.lean 625-634 and 985-1004,
Lean/Compiler/ClosedTermCache.lean, Lean/Environment.lean 1133, Lean/CoreM.lean 717, and
Lean/Language/Basic.lean 169.

## Fixes (branch tr-p3c, one commit a finding; the fix commits read by the coordinator, not re-reviewed)

| Finding | Fixed in | Test that fails without it |
| --- | --- | --- |
| H1 L record of a known name, N record of a closed term, L never declared | b7c12588 | tests/il/il.fs, five malformed seeds; faults p3c-lazy-of-known-name, p3c-lazy-never-declared, p3c-init-of-closed-term |
| M1 getTaskState only reads (a step on a second look, no task run since) | 786da1bf | tests/rt/tasks.fs; Tasks.lean's stateThenResolve and isResolvedPoll (false 5, false 8); fault p3c-first-look-steps |
| M2 the export defines the C name (hooks in lf-rt-hooks, shadowed words reported; mk-io-user-error and mk-io-error-eof deleted; dump_ir refuses two exporters) | 2320ef01 | tests/il/il.fs (hook bound, shadowed counted), tests/rt/io.fs, tests/rt/order.fs, tests/il/seed-fresh.py (ExportTwiceB.lean refused); faults p3c-shadowed-export-silent, p3c-hook-not-set, p3c-hooks-left-open |
| M3 closed-term cells the fourth process-wide exception | 0eb8ecd8 | documentation (heap.fs, emit.fs, RUNTIME.md); the plan row before P6 is the coordinator's |
| L1 priority cast to unsigned | db2ac2a4 | tests/rt/tasks.fs (2^32-1, 2^32+3); Tasks.lean's prioSyncValue |
| L2 closedTerm? excludes init facts and kernel constants | cd271e4b | InitImports.lean's closedNames 1 (8 45; the old dumper's seed is refused at its N record) |
| L3 fifo-remove of the head as a pop, profile corrected | d2e77453 | tests/lib/fifo.fs (in-order removals); bench in FORTH_LIBRARY.md |
| L4 kind-del! seal check | 6fbe4eda | tests/rt/tasks.fs |
| L5 run-closure and run-worker restore through finally | 72da891e | tests/rt/tasks.fs; faults p3c-throw-leaves-task-current, p3c-throw-keeps-worker-beats |
| L6 closed term persistent, unit test | 52b13c40 | tests/il/il.fs; fault p3c-closed-term-not-persistent |
| L7 demand-first needs enough workers, documented | 83331910 | documentation |
| L8 --no-init with a NAME exits 5 | 6116d707 | tests/il/run-cli.fs |
| R1 list-first in ctor.fs | a8364672 | tests/rt/ctor.fs (bridge/names.fs's keyed walk stays, to a plan row) |
| R2 fixed-1 and fixed-2 in closure.fs | 5876c928 | tests/rt/closure.fs |
| S1 the closure taken named once | 725b49fa, 71e21bae (lib/bounds.fs's cell-take, also io.fs's thunk copy) | tests/lib/lib.fs |
| S2 task-bind-core's rot swap | 0a65e2a3 | tests/rt/tasks.fs |

Also on the branch: 377f01dc (lib/fifo.fs requires portability.fs: the tier's test-lib-standalone).
ee9cf524 keeps the fix round's words within the style ratchet (no change of behaviour).
Open: 0.

## 1. The first review's findings: all fixed

| Finding | Status | Revert in a scratch copy | Committed test that fails |
| --- | --- | --- | --- |
| H1 promise state | fixed (tasks.fs `io-get-task-state`) | restored `drop 2` | tests/rt/tasks.fs: `INCORRECT RESULT ... dup io-get-task-state swap dec -> 1 0` |
| M1 map/bind of an unresolved task | fixed (tasks.fs `later`, `add-dep`, `resolve-core`) | (covered by fault p3b-map-runs-at-once) | not re-planted |
| M2 waitAny's head | fixed (`io-wait-any`) | restored `0 ctor-get task-get dup inc` | tests/rt/tasks.fs stops with the deadlock panic (exit 1) |
| M3 closed terms at initialisation | fixed (L records, `lazy@`) | removed `init-one`'s lazy exit | tests/il/il.fs: `lz-seed ... lazy-of -> outcome-ok 1 0 1` |
| M4 the file mode's imported initialisers | fixed (`importedInits`); my own two-module probe (CA/CB below) has CA's N record | not reverted (needs Lean) | |
| L1, L2, L5 comments | fixed (facts.fs:11 says 3.6.0; options.fs:6-7 names stdlib_flags.h; SEED.md:66) | | |
| L3 borrows (F3, F4) | fixed | F3 `profiler?` without `dup inc`; F4 `error-text` without `dup [rt] inc` | tests/il/bridge-calls.fs: `opts-after -> 1` and `boom ... rc@ -> 1` |
| L4 show-error paths | fixed (`show-error-by`, two tests) | | |
| R1, R2, S1 | fixed (`counted{`, `err-labelled`, `/promise`) | | |

I reverted five fixes, each in its own copy. A committed test failed for every one.

## Findings

### H1 (high): a malformed seed's L record leaves a constant uninitialised; it is read as 0, exit 0
`src/il/load.fs:170` `r-lazy` calls `info-make`, which also finds an existing record. So an `L NAME`
that comes after NAME's F record, or one in a later seed for a constant of an earlier seed, marks a
constant lazy after its uses were compiled as plain cell reads (`const,`: `info-cell @ literal, postpone @`).
`init-one` (load.fs:122) then skips it, and its cell is never written.
- Reproduction (seeds of my own; Scalar.lean is `def k : UInt32 := ((List.range 5).foldl (· + ·) 0).toUInt32`
  and `def f (n : Nat) : UInt32 := k + n.toUInt32`, dumped with `--file`): `run --seed scalar.seed f 1`
  prints `11`. Add the line `L k` before `end`, and the same run prints `1` with **exit 0**. For an object
  constant (`L cB` after its F in init-imports.seed, or `L cB` alone in a second seed loaded after it), the
  read gives a memory fault: `THROW -9`, status 5, not the reader's refusal (status 4).
- Related: `L cB` before the F of a declaration that has an N record is accepted. `init-one` checks
  lazy first, so the init function never runs, and `lazy@` runs the opaque body: `INTERNAL PANIC:
  unreachable code`, status 5. An `L neverDeclared` with no F at all is accepted, exit 0.
- Fix: refuse at the line (status 4) an L whose name is already known, an N whose declaration is a
  closed term, and an L never followed by an F, E or Q of its module.
  ```forth
  \ L NAME: a closed term, named before any record uses it (EmitC's closed terms are static:
  \ no other module reads one); a name already known is malformed.
  : fresh ( c-addr u -- info ) 2dup info-find ?bad info-make ;
  : r-lazy ( ld -- ld ) dup ld-seed seed-rest rest-field fresh lazy-mark 2drop ;
  \ in r-init: the declaration of an N record is never a closed term.
  : initialised ( c-addr u -- info ) declared dup info-lazy @ ?bad ;
  ```
  Then refuse at `end-line` or `note-decl` a lazy record whose kind was never set. Add the four seeds to
  tests/il/il.fs with outcome invalid, and a fault that restores `info-make` in `r-lazy`.

### M1 (medium): IO.getTaskState's step (rule 7) deadlocks where Lean finishes
`src/rt/tasks.fs:253` `io-get-task-state` runs one step for a task that has not finished (RUNTIME.md
rule 7). The step is `demand ran?`: it runs the task itself when the task is queued. When the task
is a promise's or is running, it runs the queue's next task. Any value this gives is one Lean could
give, but running the task is not something Lean does. If the polled task waits for something the
poller will make later, the step's nested wait finds nothing to run, and LeanForth reports a deadlock.
In Lean, getTaskState only reads a state (object.cpp 1080-1092).
- Reproduction (my probes, built natively with pinned Lean and run five times; seed from `--file`):
  - `stateThenResolve 4`: `t ← asTask (IO.wait p.result! + 1)`, then `IO.hasFinished t`, then
    `p.resolve n`, then wait. Lean prints `"false 5"` in 5 of 5 runs. LeanForth prints `INTERNAL PANIC:
    deadlock ...` and stops with status 5.
  - `isResolvedPoll 4`: a queued task waits for q; main calls `p.isResolved`, then `q.resolve`. Lean
    prints `"false 8"` in 5 of 5 runs. LeanForth deadlocks.
- Lean's front end makes such single looks: `AddConstAsyncResult.commitCheckEnv` calls
  `constPromise.isResolved` (Environment.lean:1133); also CoreM.lean:717 and Language/Basic.lean:169.
  The one at line 1133 looks at a promise, so the step runs whatever task is queued next.
- Fix: a first look only reads. A step runs only when the same task is looked at again with no task run
  since, which is what a polling loop does. Keep the last task looked at and a count of tasks run in the
  context record (heap.fs), and add the count to `run-worker`:
  ```forth
  : looked-again? ( t -- flag ) task-looked @ = runs @ looked-runs @ = and ;
  : look ( t -- ) task-looked ! runs @ looked-runs ! ;
  : io-get-task-state ( t -- u8 ) dup finished? 0= if dup looked-again? if dup step drop then
    dup look then imp dup if imp-closure @ 0= 1 and exit then drop 2 ;
  ```
  `pollFinished` still ends, because its second look steps. Add stateThenResolve and isResolvedPoll to
  Tasks.lean, and a fault that steps on the first look. Correct RUNTIME.md rule 7 and tasks.fs:21-22.
  A freed and reused task address can only cause an extra step, and an extra step is still legal.

### M2 (medium): an extern's C name that Lean exports: the hand-written word wins, which is not Lean's rule
`src/il/decls.fs:184-187` `rt-bind` keeps lf-rt's own word when one has the C name's runtime name.
io.fs:210 `defer stream-of-handle` is public in lf-rt. So the X record of `IO.FS.Stream.ofHandle`
(`lean_stream_of_handle`) never binds, `no-stream` throws `rt-unlinked`, and runFrontend stops. In
Lean, the C++ runtime only declares this function (`extern "C"`), and the linker resolves it to the
Lean export. Two definitions would be a duplicate-symbol error.
- The rule, decided in `rt-bind` alone:
  1. The export defines the C name.
  2. A runtime word that only stands in for an export (a DEFER, like the C++'s declaration) is set to it
     with `defer!` (Forth-2012), and the call returns true.
  3. A hand-written lf-rt word of an exported name is a second definition. It is reported (`--stats`:
     "exports shadowed by runtime words N", listed with `--verbose`) and never kept silently.
  4. Otherwise, the not-yet word is set, as now.
  ```forth
  \ The runtime's stand-ins for Lean exports (io.cpp's extern "C" declarations).
  wordlist constant lf-rt-hooks
  : export-hook ( "name" -- ) get-current >r lf-rt-hooks set-current defer r> set-current ;
  : rt-bind ( xt c-addr u -- flag ) lean-code-sealed? if 2drop drop false exit then
    2dup lf-rt-hooks search-wordlist if nip nip defer! true exit then
    2dup lf-rt search-wordlist if drop shadowed+ 2drop drop false exit then
    2dup rt-need lf-rt-missing search-wordlist drop >body cell+ ! true ;
  ```
  `[rt]` and `rt-xt` must search lf-rt-hooks too. I found no other collision on my probe seed's X
  records (string-any, string-isprefixof, io-error-to-string have no lf-rt word).
- Also, dump_ir.lean `exporters` keeps the last module's entry when two modules export one C name.
  Lean's link would refuse that. Make it refuse (exit 1).

### M3 (medium, step 4a): closed-term cells are written after the seal, with no lock
`src/il/emit.fs` `once` writes `info-cell` and `info-lazy` of the sealed image at the first read,
during a run. This is new module-level mutable state that a run changes. emit.fs's header says
"one thread, so no lock". Lean's once cells are process globals too, but `lean_obj_once_cold`
takes `tok->lock` (object.cpp 2941-2950). heap.fs's header says the runtime writes after loading
only to the context record and three process flags. The closed-term cell is a fourth one. Its value is
allocated in whichever context reads it first, so with part P6's contexts a torn-down context's heap
would hold it.
- Fix: record it as a step-4a exception after Lean's process globals, as the S1 fix round's L3 did for
  the panic switches: heap.fs's header, RUNTIME.md "State" and emit.fs. Add a plan row before P6: a
  lock as `lean_obj_once_cold`'s, and the value allocated in a heap that outlives contexts, or every
  closed term computed before the first `context-new`.

### L1 (low): a task priority is not cast to `unsigned` as Lean's
`src/rt/tasks.fs:75` `prio-level` gives `unbox 9 min`. Lean passes `lean_unbox(prio)` as an
`unsigned`, so 2^32-1 is `LEAN_SYNC_PRIO`: the task runs at once on the spawner (`enqueue_core`).
2^32+k is level k.
- Reproduction: `prioSyncValue 0`: `asTask (prio := 4294967295) (log "task")`, then `log "main"`. Lean
  prints `["task", "main"]` in 5 of 5 runs. LeanForth prints `["main", "task"]`, which no Lean run gives.
- Fix:
  ```forth
  : prio-level ( prio -- level ) dup scalar? 0= if drop dedicated exit then
    unbox $ffffffff and dup $ffffffff = if drop sync-prio exit then dedicated min ;
  ```
  Add a test for prio 2^32-1 and 2^32+3.

### L2 (low): `closedTerm?`'s name rule takes a user's `_closed_N` declaration for a closed term
`scripts/dump_ir.lean:244-247` treats an imported `X._closed_N` with no parameters as a closed term.
- Reproduction (my probe): CA.lean has `initialize Foo._closed_1 : IO.Ref Nat ← IO.mkRef 7` and
  `def Bar._closed_2 : Nat := ...`. CB.lean imports CA and reads both. Native Lean prints `8 45`.
  LeanForth prints `INTERNAL PANIC: unreachable code` (status 5): the seed has `L Foo._closed_1` and
  that declaration's N record.
- Fix: exclude declarations with an init fact (`getInitFnNameFor?`, `isIOUnitInitFn`). Probably also
  require `!env.contains f`: the compiler's closed terms are IR declarations with no kernel constant.
  I did not verify this second condition. H1's loader refusal covers the seed side.

### L3 (low): `fifo-remove` of the head costs the queue's length; waits in spawn order are quadratic
`src/lib/fifo.fs:81` `fifo-remove` finds the cell, then calls `slab-remove`, which moves every later
cell down. `tasks.fs` `work` removes the task waited for, and that is the head when tasks are waited
in spawn order (the usual pattern). Bench (gforth-fast): removing 10,000 / 40,000 / 160,000 cells
in order takes 6 / 93 / 1534 ms. The same number of pops takes 0 / 0 / 2 ms.
- Fix: take the head's cell with `fifo-take`.
  ```forth
  : fifo-remove ( x fifo -- flag ) tuck fifo-find dup 0< if 2drop false exit then
    over fifo-head @ over = if drop fifo-take drop true exit then
    swap fifo-cells slab-remove true ;
  ```
- FORTH_LIBRARY.md "Algorithm and why" and "Callers" are wrong on two counts:
  - Lean never erases a task from the middle of its deque. A deleted task stays queued until
    `run_task` frees it.
  - LeanForth's removal is demand-first's `work`, not a deletion.
- Add the in-order case to the profile's speed line.

### L4 (low, step 4a): `kind-del!` writes a global table without the seal check
`src/rt/object.fs:270` writes `kind-dels`. It is called only while tasks.fs and sync.fs load, but
nothing stops a later call. Fix: the project's convention, `: kind-del! ( xt tag -- ) context-sealed?
abort" object.fs: a kind's del set after context-new" tag-promise - kind-dels xt-table! ;`.

### L5 (low): `run-closure` leaves the scheduler's state wrong when a task THROWs
`src/rt/tasks.fs:134` saves `current-task` and the heartbeat count (run-worker) on the return stack.
A THROW out of a task's closure restores neither, and the task stays "running", its closure taken.
A run ends at such a THROW. A caller that catches and goes on does not: tests/rt/tasks.fs's
`refused`, and `show-error-by`. Fix: restore through lib/bounds.fs `finally`, or say in the header
that the context's task state is undefined after a THROW out of a task.

### L6 (low, test gap): no unit test checks that a closed term's value is marked persistent
My fault Fc (`once` without `persistent`) survives tests/il/il.fs. It is caught only by the e2e
tests/il/run-fixtures.py (pretty, quoted, bindChain: THROW -9). Fix: in il.fs, after the Lz seed's first
read, `s" Lz.k" lazy-of ... rc@ -> 0`. Plant it as a p3b fault.

### L7 (low, docs): rule 5's order is legal only for a Lean with enough workers
Demand-first (running the waited task out of turn) gives an order some Lean run can give, but only one
with at least as many workers as tasks queued ahead of it. Lean's default is the hardware concurrency.
- Reproduction (`droppedRef 4`): two dropped tasks add to a ref, then main waits a third task. Lean
  prints `"8"` in 5 of 5 runs. LeanForth prints `"0"`.
- Fix: say this in RUNTIME.md's "Where a multi-threaded Lean may differ".

### L8 (low, outside the range, pre-existing since e297f416): `--no-init NAME` reports a result
`run --no-init --seed init-fail.seed useK 5` prints `5` with exit 0, from constants that were never
initialised. `--keep-going` gets the owner's rule for development flags (exit 5, no NAME); `--no-init`
should follow the same rule: refuse a NAME, or exit 5 after it.

## What the questions found

1. **Fixes**: see section 1. All five reverts were caught.
2. **tasks.fs against object.cpp**, rule by rule:
   - Each matches Lean: spawn (keep-alive count, `alloc_task`), pure, map and bind (`at-once?` = `!g_task_manager || (sync && t->m_value)`), `task_map_fn`, `task_bind_fn1`/`fn2` (continue-as, then `add_dep` of the inner task in `finish`), `run_task` (deleted, keep-alive `dec_ref` only when `v`, deleted after the run), `resolve_core`/`handle_finished` (canceled inherited, newest dependent first, deleted ones freed, sync run at once), `deactivate_task_core` (deleted, canceled, deps freed, closure let go, the task kept), `resolve` (second value let go), `deactivate_promise`, `cancel`, `check_canceled` (flag or shutting down), `get_task_state`'s three values, `wait_any_check`'s list order, the sync `Task.get` panic text, and the finalizer's drain (`~task_manager`: workers run the queues dry).
   - Dedicated tasks are queued at level 9, not started at once. That is legal on one thread.
   - Priorities: L1.
   - Rule 7 is an invention. Its values are legal, but its runs deadlock (M1).
   - Rule 5 cannot give an output that no Lean run gives: a queued task can always have started first when a Lean has enough workers. With the default count, it gives orders that such a run would not (L7).
   - My 20 programs (not in Tasks.lean) and 2 more:
     - 18 of the 20 were stable in 5 native runs.
     - LeanForth agrees on 15 of the 18: chainWait, bindSyncChain, promiseInSyncMap, cancelInner, cancelOuter, asTaskErrors, pollState, syncOrder ([c, b, a, main]: newest sync dependent first), mapSpawnsWaits, bindInnerPromise, syncBindPromise, waitAnyAllPending, cancelBeforeRun, prioMix and mapListPromise.
     - It differs on 3: droppedRef (L7), stateThenResolve and isResolvedPoll (M1).
     - waitAnyLater and droppedNeverRun were unstable natively; LeanForth's answers are among the native ones.
     - Of the 2 more: prioSyncValue differs (L1). syncGet agrees: the panic text, then 5; Lean adds a backtrace, which was accepted before.
3. **Lazy closed terms**:
   - `lazy@`/`once` match `lean_obj_once_cold`: computed once, marked persistent, then read.
   - One closed term that reads another: k's three closed terms give 11.
   - A panic in a closed term returns Lean's default, which is then kept, as in Lean. A THROW leaves it unread, and the run stops.
   - EmitC.lean:1003 skips closed terms and simple ground declarations. LeanForth skips only closed terms and still initialises ground ones at load. They are pure literals, so there is no observable difference.
   - The name rule: L2. Malformed L records: H1. Re-entrancy: M3.
4. **Extern to export**: M2.
5. **`--keep-going`**: `init-check` runs before `run-name` and gives 5 whenever `load-failed` is not 0. `first-failed` keeps the first failure, so `--keep-going` with `--stats`, `--verbose`, `--missing`, a NAME or no NAME exits 5. A seed without failures runs NAME as usual. No path gives exit 0 or runs NAME after a failure. `--no-init` is the exception (L8).
   - Seed refusals (10 seeds of my own): these are refused at the line (status 4):
     - an L with an extra field;
     - an L of a function;
     - a Y of an undeclared name;
     - an N of an unknown kind;
     - an X with a third field;
     - an M whose import count is too high.

     These are not refused: an L after its F, an L in a later seed, an L of an initialised declaration, and an L of an undeclared name (H1).
6. **fifo.fs**:
   - Its interface, outcomes, header example and profile are present.
   - Removal cost and the profile's reasons: L3.
   - Duplication: lib/pqueue.fs is a min-heap, not stable, with no removal. slab.fs is its base. synth.fs's `slab-2push` is a stack. No other FIFO exists in src/.
   - Callers: tasks.fs only. `check-lib-callers.py` passes.
   - Module-level state:
     - seed-read.fs's new tables (`lean-types`, `init-kinds`, `shapes`) are written only by load-time phrases, which is accepted.
     - emit.fs's sixth global is `rt-needs mark-persistent`, a load-time lookup, which is accepted. Its closed-term cells are M3.
     - heap.fs's three task fields are in the context record. Each context gets its queues from `context-setup` and frees them in `context-teardown`. The two-context test passes.
7. **Faults of my own** (each in its own scratch copy):
   - Fa: `kept-alive` calls `dec-ref` when v is 0. tests/rt/tasks.fs catches it (exit 1, `ck-live` in `dec-ref`).
   - Fb: `io-check-canceled` ignores shutdown. tests/rt/tasks.fs catches it (`finalize-task-manager log@ ...`).
   - Fc: `once` without `persistent`. tests/il/il.fs misses it; tests/il/run-fixtures.py catches it (L6).
   - Fd: a second `task-resolve` keeps v. tests/rt/sync.fs catches it (`dead? -> 0 box true`).

## Reuse (step 3a)

Searched FORTH_LIBRARY.md's inventory, src/lib (pqueue, slab, task, xt-table, bounds), src/rt
(closure, ctor, array, string), and src/bridge for Lean List walks, closure builders, queues and FIFOs,
by name (`fifo`, `queue`, `list-`, `alloc-closure`) and by shape (`scalar? 0= while`).
`scripts/check-duplicates.py` reports 187 baseline groups and none new. `scripts/check-lib-callers.py`
reports every lib file used.

- **R1 (blocking, small)**: `list-first` (tasks.fs:181) is a general walk over a Lean List, buried
  in tasks.fs. bridge/names.fs:27 is the same walk with a key. Move it to src/rt/ctor.fs, beside
  `list-cons`, as `list-first ( list xt -- x | 0 )` (the code as it is). names.fs's keyed walk can use
  it once the key is a field of the xt's data, or it stays and cites a plan row.
- **R2 (low)**: `fixed-1` and `fixed-2` (tasks.fs:105-107) are Lean's `mk_closure_2_1` and
  `mk_closure_3_2`, the runtime's closure builders. They belong in closure.fs beside `alloc-closure`.
  tasks.fs is their only caller today.
- New library: `fifo.fs` has a caller, a profile and faults, which is accepted (L3 aside).
- `counted{ counted+ }counted` and `err-labelled` have callers in facts.fs, sync.fs, load.fs,
  decls.fs and bridge/words.fs.

## Forth style

`python3 scripts/forth-metrics.py --words 10` on the ten changed files gives 710 words:
- Length: 84% of 1-2 lines, 15% of 3-5, none over 5. Every word has a stack comment.
- Globals: 30 (CREATE 12, RT-NEEDS 8, VARIABLE 1, XT-TABLE: 9), with 1 context member.
- Shuffles: 40 deep shuffles and 233 return-stack operations.
- tasks.fs: 87 words, 85 of 1-2 lines; 0 globals; 8 deep shuffles, 34 return-stack operations.
- fifo.fs: 13 words, all of 1-2 lines; 0 globals.
- The longest definitions are 5 lines (emit.fs's `note-size`, `prepare`, `start-word`, `abandon`, `emit-forward`; load.fs's `load-seed`; run.fs's `seed-failed`, `loader-switch`, `.stats`, `run-cli`).

- **S1**: the phrase "a task's closure taken, 0 left" appears twice, in `run-closure` and in
  `deactivate` (`dup imp-closure @ 0 rot imp-closure !`). Name it:
  ```forth
  : take-closure ( imp -- c ) dup imp-closure @ 0 rot imp-closure ! ;
  : run-closure ( t -- v ) current-task @ >r dup current-task ! 0 heartbeats!
    imp take-closure 0 box swap apply-1 r> current-task ! ;
  : deactivate ( todo t -- todo' ) imp true over imp-deleted ! true over imp-canceled !
    dup free-deps take-closure dec-child? ;
  ```
- **S2**: `task-bind-core` (tasks.fs:228) takes five items, after Lean's C signature, which is
  accepted. Its `>r swap r>` is `rot swap`, and the "now or later" tail repeats `task-map-core`'s:
  `>r map-prio rot swap 2dup at-once? if drop r> drop bind-now exit then r> bind-later`.

## What was run

- **Scratch copy**: `git archive 74077e1c` (src, bin, scripts, tests/{il,rt,lib,support,mutants}, the baselines).
- **Engine**: Gforth 1.0.0, gforth-fast only, every run under `timeout`.
- **Unit tests**: tests/rt/tasks.fs, tests/lib/fifo.fs and tests/rt/sync.fs pass. tests/il/il.fs and bridge-calls.fs were run only under reverts and faults.
- **Pinned Lean 4.35.0**:
  - `lean -c` and `leanc` on my Probe.lean (20 cases), Probe2.lean (2), and CA/CB (two modules); each native case run 5 times.
  - `lean --run scripts/dump_ir.lean OUT --file FILE` for each.
  - `bin/leanforth run` on each seed.
- **Malformed seeds**: 10 of my own.
- **Reverts and faults**: 5 reverts, 4 faults, and tests/il/run-fixtures.py under fault Fc.
- **Checks**: check-duplicates.py, check-lib-callers.py, forth-metrics.py, and a fifo bench.
- **Not run**: `make` targets, the tier, Gforth (non-fast) or 0.7.3, `make cover-changed`, seed-fresh.py (M4's fault), the Init/Std/Lean seeds.

## Uncertainties and remaining test gaps

- M1's fix: a repeated look can still deadlock in a contrived loop that resolves the polled task's
  dependency only after several looks.
- L2's `!env.contains` test is unverified.
- M3's heap-ownership risk is inferred from heap.fs's header, not observed (one context today).
- Test gaps beyond the findings:
  - No meta sweep (`heap-throw-sweep`) over the task words' allocations; one queue refusal only.
  - No test of `run-closure` after a THROW.
  - No scaling test of `fifo-remove`.
- AI review does not replace the owner's review of trusted semantics.
