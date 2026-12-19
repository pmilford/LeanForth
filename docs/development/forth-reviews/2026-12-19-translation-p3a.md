# Forth review: translation route part P3a (branch tr-p3a)

Range reviewed: `eafac3be..eeed5ca5` (11 commits, head eeed5ca5). Logged range `eafac3be..da3a0caf`: the review's
range, then its fix round on branch tr-p3b (`6759cf2f..da3a0caf`, after the merge of tr-p4d, whose commits are logged
in their own rows), through the last commit that changes Forth source.
Findings: 1 high, 4 medium, 5 low; reuse: 1 blocking (R1), 1 low (R2); style: 2 (S1, S2).
Verdict: **changes requested**. H1 is a wrong answer where Lean's is different. M1-M4 are differences from Lean: in each, Lean completes and LeanForth stops or skips initialisers. R1 blocks under step 3a.

Scope: src/rt/facts.fs, src/rt/sync.fs, src/bridge/options.fs, src/bridge/profile.fs, the changes to src/il/load.fs,
src/rt/io.fs, src/rt/object.fs and src/load, scripts/dump_ir.lean (init order, init chains, `--own`, runtimeCalls),
tests/rt/{facts,sync}.fs, tests/il/bridge-calls.fs, tests/il/LeanCalls.lean, tests/il/lean-calls.py,
tests/mutants/faults.d/p3a.toml, the baseline and small-copies rows. Compared against lean.h, runtime/{object,io,
mutex,openssl,libuv,platform,memory,interrupt}.cpp, util/{options,ffi}.cpp, library/{elab_environment,time_task}.cpp
of the pinned source (eb6cafb7), and Lean/Compiler/LCNF/EmitC.lean, Lean/Shell.lean, Init/System/Promise.lean of the
pinned toolchain.

## Fixes (branch tr-p3b)

Each finding was fixed in its own commit, with a test that fails without it and, for H and M, a planted fault
(the implementer's record; the fix commits were not re-read by the reviewer):

| Finding | Fixed in | Test | Fault |
| --- | --- | --- | --- |
| H1 an unresolved promise's task reads as finished | 18659dfd (the state from the task's value), 519e38bc (S1's layout); 527356bf moves it to src/rt/tasks.fs | Sync.lean `promiseState`; tests/rt/sync.fs | p3b-promise-state-finished |
| M1, M2 tasks waited on before they ran; `IO.wait` and `waitAny` on a task not yet finished | a3ad3a3c (lib/fifo.fs, the queues), 527356bf (src/rt/tasks.fs: Lean's task manager, object.cpp 722-1352, on one thread) | tests/rt/tasks.fs, tests/lib/fifo.fs, Tasks.lean (49 cases against the compiled program, five runs) | p3b-map-runs-at-once, p3b-wait-any-head, p3b-queue-lowest-first, p3b-spawn-runs-at-once, p3b-wait-not-demand-first, p3b-cancel-not-inherited, p3b-finalize-no-drain, p3b-dropped-task-not-deleted, p3b-fifo-* |
| M3 closed terms run at initialisation | 95819984 (L records, seed format 2, lazy@), 4a1e1c89 (the bridge's seed remade) | tests/il/il.fs (Lz seeds), Tasks.lean `closedPromise` | p3b-closed-term-initialised, p3b-closed-term-not-kept, p3b-closed-term-read-as-cell, p3b-closed-function-accepted, p3b-seed-format-unchecked |
| M4 the file mode drops the initialisers of a file's imports | c8560c8c (importedInits; `--reached` for options.seed and bridge.seed) | InitImports.lean with InitOrderA.lean; tests/il/seed-fresh.py | p3b-file-mode-drops-import-inits |
| L1 OpenSSL version | d781c0bb | comment only | none |
| L2 the overrides' reason | c45498cc | comment only | none |
| L3 borrow tests | d60a5426 | tests/il/bridge-calls.fs | p3a-profileit-opts-taken, p3a-error-text-error-taken |
| L4 show-error's other paths | a3b3c431 (`show-error-by`) | tests/il/bridge-calls.fs | p3a-show-error-without-export, p3a-show-error-throw-passed-on |
| L5 the order wording | a80b67be (SEED.md) | docs only | none |
| R1 no-manager's copy of internal-panic | 15ce6954 (lib/bounds.fs `counted{ counted+ }counted`) | tests/lib/lib.fs, tests/rt/sync.fs | p3b-counted-piece-uncounted, p3b-counted-unaligned, p3a-text-piece-uncounted |
| R2 the labelled stderr line | 385134b3 (lib/bounds.fs `err-labelled`) | tests/il/bridge-calls.fs, tests/lib/lib.fs | p3b-err-labelled-label-last |
| S1 promise-fields' raw offset | 519e38bc | tests/rt/sync.fs | p3a-freed-promise-unresolved |
| S2 profileit's four items | no change needed (the review's own conclusion) | | |

The final checks of the branch found three more, each fixed in its own commit: emit-words.py refused
`postpone lazy@` (b62a262b: `lazy@` listed as a glue word in RUNTIME_WORDS.md), `make
cover-changed` found `rt-last-missing`'s empty case never run (9083d3bf, a test), and pre-tier's duplicate checks
found `listed?` and seed-read.fs's `names` copying existing words (da3a0caf: `cell-pair@`, `skip`).

The same branch also has 77a21098 (`run --keep-going`), 74b98af3 (seed records with a field too many or a name
never declared refused) and 956fd6a1 with 8ea8005b (a file's seed brings the Lean function that exports an
extern's C name), asked for by the coordinator. The style baseline was raised for src/il/seed-read.fs (globals 6 to
9, 74b98af3: the type and shape tables) and src/il/emit.fs (globals 5 to 6, 95819984: `rt-needs
mark-persistent`), and lowered for src/il/run.fs (9 to 8).

**Still to do:** the fix commits above, and part B's new code (src/rt/tasks.fs, src/lib/fifo.fs and the task
words of io.fs, object.fs, heap.fs and sync.fs), need a re-check by the Forth reviewer before the branch merges.

## Findings

### H1 (high): an unresolved promise's task reads as finished
`src/rt/io.fs:127` `io-get-task-state ( t -- u8 ) drop 2` predates this branch, and it was right while every task was
finished. sync.fs now makes tasks that are not resolved: `io-promise-new` calls `0 task-pure`. Lean's
`lean_io_get_task_state_core` (object.cpp 1294-1298) answers 1 ("running/promised") for a promise's task, because
`m_imp` is set and its closure is null. It answers 2 only once the task is resolved. So `IO.getTaskState`,
`IO.hasFinished` and `Promise.isResolved` give "finished" for an unresolved promise. This is a wrong value, not a stop.
- Reproduction (a probe of my own; seed made by `scripts/dump_ir.lean --file`):
  `promiseState n := pureIO (do let p : IO.Promise Nat ← IO.Promise.new; let a ← IO.hasFinished p.result?;
  p.resolve n; let b ← IO.hasFinished p.result?; return [a, b]) []`. Pinned Lean compiled natively
  (`lean -c`, `leanc`) prints `[false, true]`. `bin/leanforth run --seed ... promiseState 1` prints `[true, true]`.
- Docs that are now false: io.fs:15 ("the state is always finished (2)") and RUNTIME.md:177 ("every task is
  finished").
- Fix: `: io-get-task-state ( t -- u8 ) task-m-value @ 0<> 1 and 1+ ;` (2 resolved, 1 promised, as Lean's). Add a
  Sync.lean case `promiseState 1` and a fault that restores `drop 2`.

### M1 (medium): a task mapped or bound from an unresolved promise stops the run; Lean's returns at once
`src/rt/io.fs:117-122`: `task-map`, `task-bind`, `io-map-task` and `io-bind-task` call `task-get-own`, which now
raises an internal panic on an unresolved task (io.fs:115). Lean does not wait in map or bind. It registers a
continuation and gives a new task. `Promise.result!` is `promise.result?.map (sync := true) Option.getOrBlock!`
(Promise.lean 70-72), and `Promise.resultD` is a map too. So taking `p.result!` before `p.resolve` (the usual order)
stops the run.
- Reproduction: `promiseLate n := pureIO (do let p ← IO.Promise.new; let t := p.result!; p.resolve n; return t.get) 0`.
  Lean native prints `7`. LeanForth prints `INTERNAL PANIC: a task waited for before its promise is resolved` and
  stops with status 5.
- The deadlock rule fails closed for `Task.get`, `IO.wait`, the lock words and `Condvar.wait`. The docs
  (sync.fs:101-102, io.fs:12-15, RUNTIME.md's sync.fs row) say "Lean's would block", but that is not true of map or
  bind. Two more cases where Lean completes and LeanForth stops come from running tasks eagerly: a spawned task
  (`IO.asTask`, `Task.spawn`) that needs a lock the spawner holds, and one that needs a promise the spawner resolves
  later.
- Fix: keep a list of continuations on an unresolved task. `task-map` and `task-bind` on one make a new unresolved
  task and record `(f, t')`. `io-promise-resolve`, and the resolve with none in `promise-fields`, then run the
  recorded continuations in order, on the one thread. If that waits for a later slice, correct the four comments,
  pin the panic with a test, and cite the plan row.

### M2 (medium): `IO.waitAny` stops when the list's first task is unresolved
`src/rt/io.fs:124` `io-wait-any ( tasks -- v ) 0 ctor-get task-get dup inc` takes the list's head. Lean waits for
whichever task finishes first (`wait_any`, object.cpp 1301).
- Reproduction: `waitAny2 n := pureIO (do let p : IO.Promise Nat ← IO.Promise.new;
  let v ← IO.waitAny [p.result!, Task.pure n]; p.resolve 0; return v) 0`. Lean native prints `4`. LeanForth stops
  with an internal panic. Part of this is M1: `p.result!` already stops. With `p.result?` in its place, the head
  rule alone still stops.
- Fix:
  ```forth
  \ The first task of a List whose value is set, or 0.
  : first-done ( list -- t | 0 )
    begin dup scalar? 0= while dup 0 ctor-get dup task-m-value @ if nip exit then drop 1 ctor-get repeat drop 0 ;
  : io-wait-any ( tasks -- v ) first-done dup 0= if unresolved then task-get dup inc ;
  ```

### M3 (medium): closed terms are run at initialisation; Lean 4.35 reads them lazily
`src/il/load.fs:114-116` (`init-one`, and the header's "every other constant is evaluated") runs every constant
while the module initialises. That includes the compiler's `_closed_N` terms. In Lean 4.35, `emitDeclInit` skips
`isClosedTermName` and `isSimpleGroundDecl` declarations (EmitC.lean:1003). It reads a closed term on first use
through `lean_closed_term_read` and a once token (EmitC.lean:629-634). The behaviour itself predates this branch.
This branch makes it reachable: `io-promise-new` refuses while the initialisers run, and the IO error is now
printed from the initialiser path.
- Reproduction: the promise probe above, with `def main := do IO.println (repr (promiseState 1)) ...` added. Lean
  native prints all three results. LeanForth prints the `IO.Promise.new` INTERNAL PANIC, then `the initialisation of
  main._closed_0 failed`. In my init-order probe with a `main`, `main._closed_1` needs `string-isempty`, which is
  not written. In LeanForth the whole initialisation fails. Lean never computes that term before `main` runs.
- The same holds for a closed term that panics (its message comes at initialisation instead of at first use, or
  never) and for one that is costly and never used.
- tests/il/LeanCalls.lean:8-9 says Lean's compiler would "compute [a closed term] in the module's initialiser".
  For 4.35 that is LeanForth's behaviour, not Lean's.
- Fix: the dumper marks closed terms (`isClosedTermName env n`, a field or record). The loader leaves them out of
  `inits`, and emit.fs reads them through a once cell. This is a design step with a plan row. Until it is done,
  correct the load.fs header and LeanCalls.lean's comment.

### M4 (medium): the dumper's file mode drops the initialisers of a file's imports
`scripts/dump_ir.lean` `dumpFile` keeps only the imported declarations that `Main` reaches, and filters each
module's N records by them (`keep`). An imported module's IO Unit initialisers, and init constants that Main does
not read, are dropped. Lean's `main` runs every imported module's initialiser.
- Reproduction (two modules of my own): OrdA has `initialize logA ← IO.mkRef []`, `initialize pushA "A1"`,
  `builtin_initialize pushA "A2"` and `initialize kA ← do pushA "A3"; pure 10`. OrdB imports OrdA and has
  `initialize pushA "B1"` and `initialize cB ← do pushA "B2"; return (← logA.get).length + kA`. Native Lean prints
  `["A1", "A2", "A3", "B1", "B2", "15"]`. LeanForth on the file-mode seed prints `["A3", "B1", "B2", "13"]`, and
  the seed has no N record for A1 or A2.
- Fix: seed `closure` with every init declaration and init function of every imported module (`initEntries` of
  both attributes), together with `runtimeCalls`. Otherwise refuse with exit status 1 when an import that the seeds
  do not cover has initialisers. Say which in SEED.md.

### L1 (low): the OpenSSL version in facts.fs's comment is wrong
`src/rt/facts.fs:11` says "1.48.0 and 3.5.0". The value 811597824 is 0x30600000, which is OpenSSL 3.6.0
(`OPENSSL_VERSION_NUMBER` is 0xMNN00PP0L). The value is pinned Lean's own (facts-values.txt); only the text is
wrong. Fix: "3.6.0". 77824 is 0x13000, so libuv 1.48.0 is right.

### L2 (low): options.fs gives the wrong reason for the empty overrides
`src/bridge/options.fs:178-182` says the overrides are "the options a run's command line set (`lean -D`), which no
compiled program has". Lean's docstring (Lean/Shell.lean:203) and options.cpp:60 (`get_option_overrides()`, from
`stdlib_flags.h`) say they are the overrides Lean was built with: stage-0 bootstrap options, none in a release
build. The value `[]` is right. Fix the sentence.

### L3 (low): two committed tests miss planted faults on borrowing
I planted four faults, F1-F4 below. F3 and F4 survive:
- F3: `profiler?` without `dup inc` (profile.fs:219), so `profileit` consumes its borrowed opts. tests/il/bridge-calls.fs
  passes, because its opts is the persistent `Options.empty` and its count never shows.
  Fix: a test with a fresh Options of count 1 (for example `0 box` as field 0 and the uint8 0, made with
  `alloc-ctor`), with `rc@ -> 1` after `profileit`.
- F4: `error-text` without `dup [rt] inc` (load.fs:93), so `io-error-to-string` frees the error that r still holds.
  bridge-calls.fs passes; its test reads only r's count.
  Fix: `T{ boom dup ' show-error rs-checked 0 ctor-get rc@ -> 1 }T`.
- Add both to faults.d/p3a.toml, with faults for H1 and M2.

### L4 (low): no test reaches show-error's two other paths
`show-error`'s paths "no IO.Error.toString in the seed" (`drop`) and "the export THROWs" (`2drop`) have no test
in bridge-calls.fs. I did not run `make cover-changed`. It reports these lines if they are never run. Fix: one test
with the export's name hidden, one with a to-string xt that THROWs.

### L5 (low): the order of modules and of initialisers is close to Lean's, not Lean's
- Within a module, the roots mode's order is rebuilt from source lines. It is exact only within one attribute's
  chain (`initChain`).
- Across modules, loading init.seed, then std.seed, then lean.seed initialises all of Init, then all of Std, then all
  of Lean. `initialize_Lean` instead runs each Std module at its first import, between Lean modules. This is a valid
  topological order, but not Lean's.
- No difference was observed: Init, Std and Lean initialise with failed 0.
- SEED.md should say "an order of the same dependencies", not Lean's order, and name both ways it differs.

## What the questions found

1. **Facts.**
   - Each value matches the C++ and pinned Lean's measurement: closure-max-args 16, max-small-nat 2^63-1, the
     believer trust level 1024, debug 0, multi-thread 1, sanitizer 0, verbose 1, max heartbeat and max memory 0,
     "Release", and the flag texts with `ROOT`.
   - The build's values are the library versions (libuv 1.48.0, OpenSSL 3.6.0: L1), the flags, the build type and
     the defaults. LeanForth links neither library. facts.fs's header says so.
   - `internal-get-hardware-concurrency` is the user's machine, as in Lean. task-cores reads the cores online, as
     libc++'s `hardware_concurrency` does through sysconf. Its test compares task-cores with itself, which is a
     tautology, but acceptable for a machine value.
2. **Init order.**
   - I built three probes of my own.
     - Order1: one module. `[init]` and `[builtin_init]` IO Unit initialisers and init constants are interleaved, and
       each appends to an IO.Ref. LeanForth equals native Lean: `["a".."f", "7"]`.
     - OrdA/OrdB: two modules. They differ (M4).
     - Prom: promises. It differs (H1, M1, M2, M3).
   - The `builtin` kind: in the import closure of `Lean` I counted 4988 `[builtin_init]` entries, none on a `meta`
     declaration, and 18 `[init]`, 6 of them `meta`. EmitC's runtime phase runs both kinds. Its comptime phase runs
     only `[init]`, and only the meta declarations (EmitC.lean:986-1003, 1048).
   - So the loader's dropping of the kind, with the dumper's meta-last order, matches the legacy `initialize_M`
     (runtime, then comptime) for these seeds.
   - Not Lean's: closed terms (M3), the file mode (M4), and the order rebuilt from source lines (L5).
3. **sync.fs.**
   - Each lock and condition-variable answer matches mutex.cpp for one thread. Arguments are borrowed, as
     `b_obj_arg`.
   - The promise words match object.cpp 1305-1352: a second resolve lets its value go; result? is counted; a freed
     promise resolves its task with none (`deactivate_promise`).
   - `option-get-or-block` prints io.cpp 1642's text through the panic path and ends the run.
   - `io-promise-new`'s message and its refusal while the initialisers run equal `lean_promise_new`'s.
   - "Deadlock = internal panic" fails closed for get, wait, lock and the condition variable, but it hides the cases
     in M1 and M2 and gives a wrong value in H1.
   - Eager `Task.spawn` gives one of Lean's legal schedules for effects, so the printed order is fine. Waiting for
     another task's result is not.
4. **Error printing.** "uncaught exception: TEXT\n" on standard error equals `lean_io_result_show_error`.
   - Lean's `main` then exits with status 1. bin/leanforth run uses 5, its documented status for a failed
     initialisation (review tr-s1, H1). This is not new here.
   - Lean prints through `string_cstr`, which stops at a NUL byte. LeanForth prints the whole text. This only
     matters for an error message containing a NUL.
5. **Log isolation and the seal.**
   - options.fs and profile.fs look nothing up. Each has one `import:` cell, bound by bridge-bind during `load-bind`
     before the seal.
   - `show-error`'s `il-find` is in src/il, which the check allows.
   - tests/core/check_log_isolation.py passes.
6. **Re-entrancy.** New globals, each written only while loading:
   - `sync-class`: 2 cells, CREATEd.
   - facts.fs's five dictionary texts: leanc-extra, leanc-internal, linker-internal, linker-static, linker-shared.
   - The two `import:` cells (options-get-empty, get-profiler): written by bridge-bind before the seal.

   Nothing is written at run time. Lock and promise state lives in each object, and the objects live in the rt-heap
   record. The process-wide words read here predate the branch: `io-initializing` (externs.fs) and the panic
   switches. They stand for Lean's process globals. The two `globals: 1` baseline rows are those import cells. I
   accept them. I also accept both small-copies rows: entry points named by the runtime's rule, whose shared body is
   an accident.
7. **Tests.**
   - The 364 calls do reach the bridge: instantiate1, instantiate, instantiateRev, abstract, lift and lower, the
     loose-bvar tests, headBeta, beta, replace (the C++ `replace_rec_fn`'s place) and instantiateLevelParams. They
     do more than build constructors.
   - My own 28 calls, on Lean functions not in LeanCalls.lean, all equal pinned Lean's `#eval` (28 of 28; one run,
     18.9 s, 2.1 GB, gforth-fast):
     - Names: Name.quickLt prefix, number against string both ways, quickCmp, cmp, Name.hash.
     - Expressions: abstractRange, abstract under a binder, instantiateRange, replace under a binder, headBeta with
       2 arguments and partial, Expr.hash, looseBVarRange, liftLooseBVars under a binder.
     - Json numbers: `1.5e30`, `-0.000123E-20`, `12345678901234567890e-5`, an array with `1E+2`, `-0`, `7.25e-1`,
       and `1e40`.
     - Format at width 20: nested groups, a bracket of 8 items, nest 4 with groups.
     - Substring: drop past the end, drop/take over a 2-byte character, dropRightWhile, splitOn with empty pieces,
       trimLeft's bsize.

## Planted faults (scratch copies of src and tests; committed tests run on Gforth 1.0)

| id | fault | test | result |
|----|-------|------|--------|
| F1 | sync.fs `io-condvar-notify-one` lets its borrowed argument go (`dec` for `drop`) | tests/rt/sync.fs | caught: line 58 stops with error -4301 |
| F2 | sync.fs `io-promise-result-opt` gives the task without counting it | tests/rt/sync.fs | caught: line 68, INCORRECT RESULT |
| F3 | profile.fs `profiler?` without `dup inc` (opts consumed) | tests/il/bridge-calls.fs | **survives** (L3) |
| F4 | load.fs `error-text` without `dup [rt] inc` (the error freed under r) | tests/il/bridge-calls.fs | **survives** (L3) |

p3a.toml's 13 faults cover facts, the lock states, the promise rules, the overrides and profileit's profiler. None
covers io-get-task-state, io-wait-any, profileit's borrowing or show-error's count.

Coverage classes of the changed words:
- facts.fs has every class that applies: values against Lean, stack effects, Unit dropped, a fresh String each call.
- sync.fs lacks the Lean-accepted sequences M1 and H1 describe (class 8) and the order in which a promise is
  resolved and read (class 6).
- profile.fs lacks a test of the opts borrow (class 3).
- load.fs's show-error lacks the error object's count (class 6) and its two other paths (class 1).

## Reuse

What I searched:
- FORTH_LIBRARY.md, LIBRARY_WORDS.md and src/lib/bounds.fs: `cell-counted,`, `bytes,`, `cell-count`.
- src/lib/bytes.fs: `bytes-append`, `bytes-put`.
- `grep -rn` over src/ for `stderr write-file`, `stderr write-line`, `: err-type`, `: internal-panic`, text
  builders (`+t`, `text{`), `/promise`, `/task` and `task-m-value`.
- `scripts/check-duplicates.py`: 187 baseline groups, none new or grown.
- `scripts/check-lib-callers.py`: every lib file used.

Findings:
- **R1 (blocking).** `src/rt/sync.fs:153-157` `no-manager` re-implements `internal-panic` (object.fs:103-104): the
  "INTERNAL PANIC: " prefix, the newline and `rt-internal-panic throw`. It does this to print a message too long
  for one `s"`. facts.fs's `text{ +t }text` (facts.fs:55-57) already builds long texts at load time. Move the
  builder to lib/bounds.fs beside `cell-counted,`, where it would have two callers, and call `internal-panic`:
  ```forth
  \ lib/bounds.fs: a cell-counted text built at HERE from pieces
  : counted{ ( -- addr ) here 0 , ;
  : counted+ ( addr c-addr u -- addr ) dup >r bytes, r> over +! ;
  : }counted ( addr -- addr ) align ;
  \ sync.fs
  counted{ s" `IO.Promise.new` called before the task manager is running; this typically" counted+
    s"  happens when called (directly or transitively, e.g. via `IO.CancelToken.new`)" counted+
    s"  from an `initialize` block. Construct lazily on first use instead." counted+ }counted
    constant no-manager-text
  : no-manager ( -- ) no-manager-text cell-count internal-panic ;
  ```
- **R2 (low).** The phrase `s" LABEL" stderr write-file drop ... stderr write-line drop` appears three times:
  load.fs:94-95 (new), il/decls.fs:146-147 and bridge/words.fs:80-81. Name it once, for example
  `: err-labelled ( c-addr1 u1 c-addr2 u2 -- ) 2swap stderr write-file drop stderr write-line drop ;` in lib/bounds.fs,
  and use it in all three places.
- No new general-purpose word is left without a caller. sync.fs's `take` and `reader` are specific to the lock
  states.

## Forth style

`python3 scripts/forth-metrics.py --words 10` on the 7 changed Forth files: 299 words. Lines 1-2: 262 (87%).
Lines 3-5: 37 (12%). 6 lines or more: 0. No stack comment missing. Globals 11 (CREATE 7, IMPORT: 2, RT-NEEDS 1,
XT-TABLE: 1). Locals 0. Deep shuffles 28 (io.fs 21, load.fs 5, object.fs 2; the new files have 0). Return-stack
operations 57. Lines over 90 characters 0. The longest are load-seed and no-manager, 5 lines each; R1 removes
no-manager. The new files have 0 long words and 0 shuffles.

- **S1.** `src/rt/object.fs:253` `promise-fields` reads the promise's task with a raw `cell+ @`. The layout is
  `/promise` in sync.fs:151, which is private and loads after object.fs. Define `/promise` in object.fs beside
  `/task` and `/external`, and name the resolve:
  ```forth
  begin-structure /promise field: promise-header field: promise-m-result end-structure
  \ A task never resolved, resolved with none (Lean's deactivate_promise).
  : resolve-none ( task -- ) task-m-value dup @ if drop else 0 box swap ! then ;
  : promise-fields ( o -- addr n ) dup promise-m-result @ resolve-none value-field ;
  ```
- **S2.** `profileit ( category opts fn decl -- r )` takes four items. That is Lean's C signature, fixed by the
  calling convention, so no change is needed. The other new words are one or two lines with simple stack effects,
  `take`/`take!`/`reader` read well, and the synonyms for the twin lock words are the right form.

## What was run

- Pinned Lean 4.35.0: a count of init attributes over `import Lean` (`lean --run`). The probes Order1, Prom, OrdA/OrdB
  compiled natively (`lean -c`, `leanc`) and run. `lean --run scripts/dump_ir.lean OUT --file F [--own]` for each probe
  and for my 28 calls, and `lean` on the same calls with `#eval`.
- bin/leanforth run (GFORTH = gforth-fast 1.0.0) on the probe seeds, and one run of the 28 calls on the branch's
  seeds of Init, Std and Lean plus my own seed.
- Gforth 1.0.0: tests/rt/sync.fs, tests/rt/facts.fs and tests/il/bridge-calls.fs, unchanged (all pass), then with
  F1-F4 planted one at a time in a scratch copy.
- Read-only checks in the worktree: forth-metrics, check-duplicates, check-lib-callers and check_log_isolation.
  All pass, and the worktree was left clean.
- Not run: the 364 calls (the implementer's recorded run), `make cover-changed`, the tier, Gforth 0.7.3, other hosts.

## Uncertainties

- I did not read `lean_initialize` (src/initialize is not in the source archive). I am assuming that it calls the
  legacy `.all` initialiser of Init, Std and Lean.
- I did not check that every Init and Std module that Lean imports is in init.seed or std.seed (the dumper's prefix
  filter).
- M1's fix is a design choice: continuations on one thread, or a documented refusal. The owner's rule is 100% Lean
  by default.

AI review does not replace the project's required human review of trusted semantics and interfaces. These are
runtime and test-tool changes, untrusted, with no kernel semantics.
