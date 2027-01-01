# The Lean runtime in Forth (`src/rt/`)

Part P1 of the translation route ([TRANSLATION_ROUTE.md](../design/TRANSLATION_ROUTE.md),
sections 3 and 4 and appendix C): Lean 4.35.0's object model and runtime functions as Forth
words, the word list `lf-rt` that translated Lean code (part P2) calls. It is untrusted: a
fault here makes a computation wrong, never a proof accepted. It is on `src/lib/` alone
(`scripts/check-layers.py`, rule `rt`), loaded by `src/load/rt.fs`; `src/main.fs` and the
checker do not load it.

Status (2026-12-19, branch `tr-p1b`): groups 1 to 9 written and tested alone (`make
test-rt`, 2767 values of pinned Lean). Nothing calls it yet (P2 is the first caller).

The runtime's word lists are never left in the search order: each file of `src/rt/` opens
with `rt-open` and closes with `rt-close` (`words.fs`), so its names (`floor`, `fabs`,
`append`, ...) cannot hide Forth's or the library's in files loaded later. Emitted code and
tests select it themselves: `lf-rt order+` (`tests/rt/order.fs` checks the order after
`src/load/rt.fs`); short words are compiled in place there, see "Inline forms".

## Names

Lean's C name without `lean_`, with `-` for `_`: `lean_nat_add` is `nat-add`,
`lean_array_push` `array-push`, `lean_ctor_get` `ctor-get`, `lean_apply_2` `apply-2`. Where
`.claude/work/il-speed-kept/rt.fs` had a name for the same thing, that name is kept as well
(`proj`, `set-field`, `obj-alloc`, `persistent-ctor`, `nat-declt`, `u64-add`, ...). Helpers
are in `lf-rt-private`. Argument order is the C order; application puts the function last:
`a1 a2 f apply-2`, `a1 .. an f n apply-n`. Results that are `uint8_t` in C (the `dec-`
words, `is-exclusive`) are 0 or 1, not Forth flags.

### Exports and runtime words

A C name that Lean's own code exports (`@[export lean_stream_of_handle]`) is defined by that
export, as Lean's link resolves the C++ runtime's `extern "C"` declaration to it (review
tr-p3b M2). `src/il/decls.fs`'s `rt-bind` decides it for each `X` record of a seed: a hook
of the runtime (a DEFER in `lf-rt-hooks`, made by `export-hook`: `stream-of-handle`) is set
to the export; a name `lf-rt` lacks gets a not-yet word that runs the export; a word of
`lf-rt`'s own of that name is a second definition, which stays and is reported
(`bin/leanforth run --stats`: `exports shadowed by runtime words N`, each named with
`--verbose`). `scripts/dump_ir.lean` refuses two declarations that export one C name.
Every such word is reviewed: deleted, so that Lean's own runs, or kept with its reason here.
On the seeds of Init, Std and Lean (2026-12-19) there were 2, both deleted; now 0 are
shadowed and 223 exports are bound:

| Runtime word | Lean's export | Decision | Reason |
| --- | --- | --- | --- |
| `mk-io-user-error` | `IO.userError` (`lean_mk_io_user_error`) | deleted | Lean's own is the translation; the runtime does not call it |
| `mk-io-error-eof` | `IO.Error.mkEofError` (`lean_mk_io_error_eof`) | deleted | the same |

## The files

| File | What | Lean source |
|---|---|---|
| `words.fs` | the word lists, the checking switch, the inline table (`rt-macro:`, on `src/lib/macro.fs`), the template generator (`gen-macro`, `gen-table`) | — |
| `heap.fs` | the runtime's state: one record per context (`rt-heap`), its field words | — |
| `object.fs` | header bits, tags, boxed scalars `n*2+1`, allocation by size class, heartbeats, counts (`inc`, `dec`, `is-exclusive`, `is-shared`, `mark-persistent`), frees by worklist | lean.h 120-700, object.cpp `lean_del_core` |
| `ctor.fs` | constructors, scalar fields (`ctor-get-uint8` .. `ctor-set-float32`), boxing of `UInt32`/`UInt64`/`USize`/`Float` | lean.h 700-900 |
| `closure.fs` | `alloc-closure`, `apply-1` .. `apply-16`, `apply-n`, exact, under- and over-application | lean.h 900-1000, apply.cpp |
| `nat.fs` | `Nat` and `Int`: fast paths and big paths (`nat-big-add` ...), shifts, `pow`, `gcd`, `log2`, decimal text, conversions | lean.h 1615-2135, object.cpp 1393-1800 |
| `fixed.fs` | the ten fixed-width families, `Bool`, `Char`, from one template table | lean.h 2136-3075 |
| `float.fs` | `Float` and `Float32` as bit patterns: arithmetic, comparisons, saturating conversions | lean.h 3076-3416 |
| `array.fs` | `Array`, `ByteArray` and `FloatArray` with the in-place rule; `Array.mk` and `toList`, `copySlice`, `ByteArray.hash`, `nat-to-size-t` | lean.h 1030-1400, object.cpp 500-510, 2600-2760 |
| `string.fs` | `String` (UTF-8, length in code points, byte positions), `Substring`'s slices, decimal text, string literals as persistent objects, `Name`'s hash | lean.h 1398-1510, 3238-3252; object.cpp 2031-2598, 2820-2853 |
| `io.fs` | thunks, `ST`/`IO` references, panics on a `String`, IO results and `IO.Error`, handles on files, time, random bytes, the environment, exit; `dbgTrace`, `dbgTraceIfShared`, `dbgSleep`; the refusals of processes and directories | lean.h 1510-1585, 3160-3235; object.cpp; io.cpp |
| `math.fs` | `Nat.powMod`, `Float.toString`, `frExp`, `scaleB`, the C math functions (`sin` .. `pow`, `sinf` ..) | lean.h 1807, 3076-3085; object.cpp 1629, 1922-2010 |
| `ir.fs` | the IR forms' own words beyond the groups: `del-object` (`del`), `internal-panic-unreachable` (`unreachable`) | lean.h `lean_del_object`, EmitC.lean |
| `externs.fs` | externs that Init, Std and Lean call and the groups lack (slice S1): the borrowed array reads, `ByteArray.beq`, the linear marks of arrays, scalar arrays and strings (`markLinear`, `propagateMark`; copies do not panic on a marked object, as Lean's profiling aid does), `mixHash`, `Int64.toInt`, strict `or`/`and`, pointer and object tests, `Expr.data`, `IO.initializing` and its end, the build's facts (version, platform, githash, the manual's root, lean.h's object limits); values against pinned Lean in `tests/rt/externs-values.txt` (`tests/rt/externs_values.py`) | lean.h 348-3497, io.cpp 76-84 and 1612-1634, platform.cpp, version.h |
| `facts.fs` | the build's facts that Lean's initialisers read (part P3a): `closureMaxArgs`, `maxSmallNat`, the libuv and OpenSSL versions, the machine's core count (`lib/task.fs`), the debug, thread and sanitizer flags, the default verbosity, heartbeat and memory limits, trust level and build type, leanc's and the linker's flags; values against pinned Lean in `tests/rt/facts-values.txt` (`tests/rt/facts_values.py`) | lean.h, platform.cpp, options.cpp, Lean/Compiler/FFI.lean, Lean/Shell.lean |
| `tasks.fs` | Lean's task manager run by one thread (part P3b): `Task.spawn`, `map`, `bind`, `get`, `IO.asTask`, `mapTask`, `bindTask`, `wait`, `waitAny`, `cancel`, `checkCanceled`, `getTaskState`, with their priorities, dependents, deletion and cancellation, and the manager's start and end around `main` ([below](#tasks-on-one-thread)); against pinned Lean's compiled program by `tests/il/fixtures/Tasks.lean` | object.cpp 722-1303, io.cpp 1545-1600, EmitC's main |
| `region.fs` | Lean's compacted regions, the memory image of a module file (`.olean`, slice 5a): `compacted-region-read` and `-free`; the header's checks with Lean's IO errors, the parts' base addresses, the one walk over a file's objects that relocates their pointers and rewrites big numbers from GMP's layout, and every malformed file refused with a userError; the format's facts once, shared with the writer ([MODULE_FILES.md](MODULE_FILES.md)); against pinned Lean's answers by `tests/rt/region_fixture.py` | compact.cpp 472-686, module.cpp 106-206 and 440-660 |
| `region-ahead.fs` | the parts of one module read, hashed and walked in a job of the pool, with `region.fs`'s own words, and handed to `compacted-region-read` when Lean asks for that file with the same earlier parts (`ahead-new`, `ahead-read`, `ahead-ready`, `ahead-left`; `bridge/load-ahead.fs` drives it, [ADR 0041](../adr/0041-loading-with-workers.md)) | module.cpp's `readModuleData`, its reading half |
| `region-write.fs` | the writer of module files (OWN_BUILD slice 1): `compacted-region-save`, byte for byte as Lean writes, the parts of one module in one chain; the word `saves-held!`, with which a caller keeps the parts in memory until it knows whether they may be written; against pinned Lean by `tests/elab/elab_output.py` | compact.cpp 150-470, module.cpp 268-430 |
| `share.fs` | `lean_sharecommon_quick`: a copy of an object in which equal constructors, arrays, scalar arrays, strings and big numbers are one object (`sharecommon-quick`); tables of `lib/htab.fs` and `lib/memo.fs`, empty between calls | sharecommon.cpp 285-478 |
| `interp.fs` | the IR interpreter's exports that an import reaches (slice 5a): `run-mod-init-core` (a module's initialiser compiled in the program: the seed's `I` records) and `eval-const` (a constant's value or a function's closure, from the program image, `src/il/image.fs`, or compiled from the environment's IR at its first call, `src/il/program.fs`, slice M1) and `run-init` (an imported `[init]` declaration run and its value kept), with Lean's errors as exceptions that carry their text (`rt-exception`, -4315: a `sorry`, an unknown declaration, an `extern` without native code when called, and when read as a constant, an `[init]` value read too early, a struct's "not implemented yet"); the option `interpreter.prefer_native` goes to the program with each call (`code-native!`; false: the environment's IR runs, not the image's code, cpp 848) and is registered as Lean's C++ does (`options-ready`); without a loaded image, code is refused (`rt-no-interpreter`, -4313); so is the initialiser of a module whose `--reached` seed cut it (a `P` record: `rt-init-cut`, -4314) | ir_interpreter.cpp 273 (`box_t`), 1160-1200 (`run_boxed`, `lean_eval_const`, `lean_run_mod_init_core`) |
| `sync.fs` | mutexes (base, recursive, shared), condition variables and promises for one thread (part P3a): a lock's state in its external object; a held lock and a condition are waited for like a task; a wait that nothing can end, `IO.Promise.new` while the initialisers run and a dropped promise's `result!` are internal panics; a promise's task is a task of `tasks.fs` that is never queued (Lean's promised state), resolved once, with `none` when the promise is freed unresolved (`del-promise`); against pinned Lean by `tests/il/fixtures/Sync.lean` | mutex.cpp, object.cpp 1305-1352, io.cpp 1637-1649 |

## Objects and memory

The header cell is Lean's: count in bits 0-31, `m_cs_sz` 32-47, `m_other` 48-55, tag 56-63.
The runtime needs 64-bit cells and a little-endian host, as Lean's own on x86-64 and
AArch64 (the scalar fields and Float32's bits are read by byte offset); `src/rt/object.fs`
refuses to load on any other. A size memory cannot hold (`mk-array` of 2^62, a capacity that
is not a scalar) and a failed `ALLOCATE` are Lean's out-of-memory panic (`out-of-memory`).
A count of 0 marks a persistent object (`mark-persistent`, which walks its children with a
stack, not recursion, marks an object when it is pushed and never pushes one that is marked
already, a module file's among them); `inc` and `dec` leave it alone. Small objects (up to
4096 bytes) come from 512 size classes of 8 bytes, each with a free list and a bump pointer in
64 KiB pages carved from 4 MiB `ALLOCATE` chunks; a page's first cell holds its class size, so
a freed object's size is found from its address and the header's low 48 bits can hold the free
worklist's link, as Lean's `lean_del_core` does. Larger objects use `ALLOCATE`. One heartbeat
is counted per small allocation (`lean_alloc_small_object`: constructors, mpz numbers), none
for `lean_alloc_object` (closures, arrays, scalar arrays). Freeing is a loop over a worklist,
never recursion, so a list of a million cells frees in constant stack.

The runtime's state is one record, `rt-heap` (`heap.fs`), a member of `lib/context.fs`'s
context, reached through one pointer, the user variable `lf-context`: the size classes, the
chunk being carved, the heartbeat count, mark-persistent's stack, the big-number arena, the
apply frame, getLine's byte and the cached standard streams. A task
that selects a context of its own (part P6's workers) has a heap of its own, set up by each
file's `context-setup` word as the main one was after loading; `context-free` frees its arena
and marking stack (not yet its pages). Three flags are the process's, as Lean keeps them,
so that every task reads what the main task set: the two panic switches `panic-messages` and
`exit-on-panic` (`heap.fs`; Lean's `g_panic_messages` and `g_exit_on_panic`, `object.cpp`)
and IO.initializing (`externs.fs`; `g_initializing`, `io.cpp`). A fourth is the compiled
program's closed terms (`src/il/emit.fs`'s `once`, Lean's `lean_obj_once`): each cell is
written at its first read, during a run (review tr-p3b M3). Lean takes the once token's lock
there (`lean_obj_once_cold`, `object.cpp` 2941-2950) and its heap outlives every thread;
LeanForth takes no lock, and the value is allocated in the heap of the context that reads it
first, so until part P6 adds the lock and a heap that outlives contexts (or computes every
closed term before the first `context-new`), one task alone runs compiled code. The program
image is the process's too, one program for every context: the words of `lean-code`, the
loader's info records and the hooks of `lf-rt-hooks` are written while seeds load, before
`lean-code-seal`, after which no declaration is added (`rt-bind` refuses once sealed; review
tr-p3c I1). A body is compiled at its first use, during a run too (`src/il/stubs.fs`,
2026-12-21): that writes the dictionary, the function's info record and its stub without a
lock, so two tasks must not reach a stub at once. The same rule excludes it: one task alone
runs compiled code (`tasks.fs` runs every task on one thread) until part P6, which must give
the compiler the heap's lock or compile every body before the first second thread (`load-all`).
A return stack that overflows while a body compiles gives THROW -5 and the body compiles at its
next use; at some depths Gforth itself does not come back from such an overflow (seen with a
file read under two CATCHes and no LeanForth code; review of 2026-12-21, A9).
Nothing else is written after loading: the tables,
the inline table and the generator's buffers are load-time only, and Float bit patterns move
through the data stack's own top cell (`sp@`), not a scratch cell. Each field word (`classes`,
`frame`, `streams`, ...) is one fetch of `lf-context` and one literal, compiled in place
on Gforth 1.0 (`opt:`): `tests/rt/timings.fs` changed by -8 % to +5 % against the module
variables of before (partial application +5 %, allocation +3 %, Float +0 %, gforth-fast).

The in-place rule: a word that changes an object (`array-push`, `array-uset`, `ctor-set` on
a reused cell) changes it in place when it is exclusive (count 1); a shared one is copied
first, its children counted up and its own count down. `array-push` of a full exclusive
array copies to capacity (cap + 1) * 2, moving the elements without counting.

## Numbers

A `Nat` is a scalar up to 2^63-1, else an mpz object (tag 250: header, sign, a
`lib/bignum.fs` number inline); an `Int` a scalar for -2^31 .. 2^31-1 holding its 32-bit
pattern, else an mpz. Results are normalised as Lean's. Big paths run `lib/bignum.fs` and
`lib/bigint.fs` in one scratch arena that doubles and runs the operation again whenever it is
full (1 MiB at first). Lean's edge cases hold: truncated `Nat.sub`, `x / 0 = 0`,
`x % 0 = x`, `Int.div`/`Int.mod` truncating, `Int.ediv`/`Int.emod` Euclidean, `MIN / -1 = MIN`
for the fixed widths; an exponent or shift above 2^32-1 is an internal panic (Lean's message
on stderr, `THROW rt-internal-panic`) unless the result is 0 or 1. Fixed-width values are
unboxed bit patterns (`Int8` as its `uint8_t`, as lean.h holds it); `Float` and `Float32`
are bit patterns moved through memory to Gforth's float stack.

## Inline forms and the checking variant

`rt-macro: NAME ( in -- out ) BODY ;macro` is the library's `macro:` (`src/lib/macro.fs`,
[FORTH_LIBRARY.md](FORTH_LIBRARY.md#short-words-compiled-in-place)) with a table
beside it: it defines `NAME` as `: NAME BODY ;` and, in `lf-rt-inline`,
an immediate `NAME` that compiles `BODY` in place, for the bodies of other
entries and the tests: compiled Lean code does not search it, it gets the body from the
reference ("On Gforth 1.0", below). `BODY`'s words are resolved once, when `rt-macro:` runs, in
the order the reference is compiled in with `lf-rt-inline` first (Gforth's `]] ... [[`), so an
inline use compiles the same code whatever the search order where it is used
(`tests/rt/inline.fs` puts a word list with its own `and`, `+` and `unbox` first), and an
entry's body holds the inline forms of the entries it uses (`nat-add` compiles `1 rshift`, not
a call of `unbox`). An inline use takes about 1.7 µs to compile (7.8 µs with the EVALUATE at
each use of before) and dictionary space as its code does: a definition of `ctor-get`,
`nat-add` and `uint64-add` inline takes 240 bytes, one of five plain words 56. Gforth 1.0 has
7.3 MiB of dictionary free after the runtime loads (7.5 MiB at the start), about 30,000 such
definitions; emitted code at Mathlib's scale starts Gforth with a larger dictionary, `gforth
-m 1G` (`--dictionary-size`; 4G works on gforth-fast).

On Gforth 1.0 the reference is compiled in place as well: its optimizer (Gforth's `set-optimizer`)
compiles `BODY` wherever `COMPILE,` or the text interpreter meets `NAME`, so the runtime's own
words, the kernel bridge and the code made from Lean's seeds (`src/il/emit.fs`) hold the body
and not a call; `' NAME` is still an ordinary word. On Gforth 0.7.3 they call it. Because a
body lands inside another word, `rt-macro:` refuses one that uses `EXIT`, `RECURSE`, the return
stack, a loop's index, locals or an immediate word but the control flow (THROW `macro-unsafe`, -4104).
While Gforth counts coverage the uses are calls too, so that every block of a body is counted
where it is written. Which words are entries is a matter of size: each
file compiles the bodies it needs at their first use, about 0.4 µs a
cell, so a body in place must be about as short as the call or fold with the literal before
it (`3 ctor-get` is one fetch). `inc`, `dec`, `inc-ref` and `dec-ref` are longer: with them in
place Lean's part of `Mathlib/Order/MinMax.lean` took 6.6 s, with a call of a word that calls
nothing itself 5.5 s (measured 2026-12-22, processor seconds).

**What it gains, and how to measure a change here.** On six Mathlib files (2026-12-25, first
copies of `elab --all`, processor seconds, one after the other on a busy machine) the words in
place, with the emitter's literals and values passed on the stack and the shorter marking
walk, take 25 and 31 % off Lean's own code and 17 and 22 % off the whole first copy (two
rounds, each scaled by the kernel's part, whose work is the same). Seconds on a busy machine
differ by 3 to 10 % from run to run, so a small change is judged by the processor's count of
instructions (`perf_event_open`, user mode, children included), which repeats to 0.02 %:
1,034.7 G instructions before, 854.7 G after. By that count the marking walk gives 4.0 %, the
four array, string and name reads added last 0.3 %, `obj-tag` in place -0.1 % (so it is a
call), and shorter paths in `alloc-small`, `dec-child` and `inc-cells` 0.24 %, too little to
keep. What is left is flat: the dearest word, `inc`, has 3.6 % of Lean's part.

Each entry has one of three forms, the replaceable boundary, chosen before the runtime loads
(`src/rt/words.fs`, "Forms"): inline (the default), reference (`rt-form-reference NAME`: its
inline form compiles a call of the reference) and code (`xt rt-form-code NAME`: `NAME` is an
alias of `xt`, a Gforth `code` or `abi-code` word or any definition of the entry's stack
effect, and its inline form compiles a call of it). Every caller compiled afterwards, the
runtime's own (`nat-succ` of `nat-add`, `array-push` of `is-exclusive`) and emitted code,
gets that form; a switch after the entry exists throws `rt-form-late` (-4307), so a
replacement loads before `src/rt/words.fs`'s callers. `tests/rt/forms.fs` makes `uint64-add`
an AMD64 `abi-code` word, `is-exclusive` another definition and `nat-add`'s inline form a
call, then replays all of `tests/rt/lean-values.txt` with them. All fixed-width and float words
are entries, with `is-exclusive` and `is-shared`, boxing, `ctor-get`/`ctor-set`, the scalar fields `uint8` and
`uint64`, `closure-get`/`-set`/`-fun@`, the array reads and sizes and Nat's fast paths (384 in
all); `tests/rt/inline.fs` runs those on numbers against their references, 64 random trials
each, the 18 on objects by hand, and fails on an entry with no argument rule. Defining `lf-rt-check`
before loading gives the checking variant behind the same names: tag, count, index and size checks (THROW codes -4301 ..
-4305), freed objects poisoned (tag 255) and never reused.

## Tests and measurements

`make test-rt` (unit, Gforth and gforth-fast): one test file per group, the state record,
the checking variant, the inline forms, their forms, and the replay of
`tests/rt/lean-values.txt`. `make reference-rt`
(end to end) makes the fixture again with pinned Lean (`tests/rt/lean_values.py --check`,
2767 calls: Nat and Int small and big, every fixed width at its edges, the conversions at
their edges (Nat and Int to and from every width, across widths, and the signed and unsigned
division, shifts and products at their edges: 630 rows), Float and its saturating
conversions; strings on non-ASCII text, 200 `String.hash` and 200 `Name.hash`;
Array and ByteArray operations, `copySlice` and `ByteArray.hash`; `Nat.powMod`, 215
`Float.toString`, `frExp`, `scaleB` and the math functions) and fails on any difference.
`cbrt` and the 23 Float32 functions are checked to one unit in the last place: `cbrt` is
made of `pow` and a Newton step, and the Float32 ones are computed in binary64 and rounded
once, not by C's `sinf` ..; 4 of those 30 rows are one unit off. Every other row is bit
for bit. Planted faults: `tests/mutants/faults.d/rt.toml` (39, each caught).

Hand-written callers (`tests/rt/timings.fs`, run by hand), 2026-12-19, this machine (two
runs each, the same to 8 ms):

| Run | gforth | gforth-fast |
|---|---|---|
| 1e6 × `apply-2` of an exact closure | 64 ms | 16 ms |
| 1e6 × `apply-1` making a partial closure, then `apply-1` of it | 250 ms | 74-82 ms |
| 1e6 × `array-push` from an empty array | 32 ms | 13 ms |
| freeing that array (1e6 elements, worklist) | 6 ms | 2 ms |
| make and free a chain of 1e6 constructors (group 1) | 69-75 + 56 ms | 23 + 16-22 ms |
| 1e6 × `string-push` of a character onto one string | 51 ms | 19 ms |
| 1e6 × `string-append` of a two-byte string onto one string | 50 ms | 19 ms |
| make 1e5 strings `key-0` .. `key-99999` | 58 ms | 20 ms |
| `string-hash` of those 1e5 strings | 5 ms | 1-2 ms |

These are not compared with Lean yet: Lean's own times for the same loops come with P2's
compiled callers.

## Lean's behaviour kept, and where it is approximated

- `Float.toString` is Lean 4.35.0's `std::to_string` (printf's `"%f"`: six decimals, ties to
  even from the exact binary value, `NaN` for every NaN), not a shortest round trip.
- `Float.toBits` and `ofBits` give every NaN as the one quiet NaN, as `object.cpp`'s do.
- `ByteArray.get!` and `set!` out of bounds are quiet (lean.h's give 0 and the array
  unchanged without a message); `Array`'s print Lean's message.
- Tasks follow Lean's task manager on one thread ([below](#tasks-on-one-thread)). A thunk
  forced while another task computes it is waited for, as in Lean; one that forces itself is a deadlock (Lean's never ends).
- IO: `isTty` is false; `lock` does nothing; `setAccessRights` is the system's `chmod`; `metadata` and `symlinkMetadata` ask the system's `stat`, as Lean does, and never open
  the file (refused and noted on a host that is not x86-64 Linux); `IO.sleep` waits by the system's `poll` and its monotonic clock (`sleep-until`), since Gforth's
  `ms` executes what stands in its event pipe; `IO.monoMsNow` and `IO.monoNanosNow` read the same clock, in microseconds; `getenv`'s
  empty value reads as unset; `get-stdout` and the other streams need Lean's
  `IO.FS.Stream.ofHandle` (`stream-of-handle`, a hook that the seed's export sets). `IO.getTID`
  (`io-get-tid`) is the process id in `main`, as Linux gives the main thread, and the
  process id plus 1 in every task: one id for all tasks and not main's, as a Lean with one
  pool worker gives (Lean's is the calling thread's, an OS number; under `lean --run` main
  is not the process's thread either; the elaborator keeps it only for its trace).
  `IO.Process.getPID` (`io-process-get-pid`) is the process id. Processes, directories and symbolic links give
  `unsupportedOperation`; each one refused is noted by its Lean name (`io-refused-each`, `io-refused-clear`, `io.fs`'s table
  `missing-ops`), since Lean code can catch the error: `elab` reports it and gives 2 ([ELAB.md](../user/ELAB.md#what-a-files-code-can-do)).
  The bridge notes a refused question to the kernel in the same list (`io-asked-noted`). The
  network has no words.
  A program can keep files from the Lean code that it runs (`io-closed!`, a question about a name): opening one but to
  read, renaming to or from it, removing it and saving a module file over it then give Lean's error for a file that one may not write,
  and this is noted (`io-closed-tried?`). `elab` closes the kept proofs so ([ADR 0029](../adr/0029-kept-results.md), K10). A `~` at the
  beginning of a name is a character, as for Lean, though Gforth's file words read it as the home folder. An error of a rename names both files.
  A program can also be told each name that the code asks about without opening it, before the answer (`io-asks!`: its metadata), and each that it is about to change (writing, saving
  a module, removing, renaming, rights), as `bytes-wanted!` tells the openings; `build` records them (ADR 0025, W9; every word in [FILE_WORDS.md](FILE_WORDS.md)).
- `ShareCommon.shareCommon'` (`sharecommon-quick`, `share.fs`) makes equal sub-objects one object, as
  Lean's C++ (`sharecommon_quick_fn`); the elaborator calls it before each definition
  (`shareCommonPreDefs`), and a module file's bytes show it where numbers of 2^63 and more occur. `ShareCommon.State.shareCommon`
  (`state-sharecommon`, behind `Lean.ShareCommon.shareCommon`, which of Lean's own code only `bv_decide` calls) gives
  the object and the state as they are, again its Lean definition; without the sharing a later walk
  that remembers nodes by address can take longer, and a module file of what it gave can have other
  bytes than Lean's, where numbers of 2^63 and more are in it.
- `cbrt`, `exp2`, `log2`, `ceil` and `round` are made of Gforth's float words; the Float32
  functions are computed in binary64 (above).

## Tasks on one thread

`tasks.fs` (part P3b of the translation route, 2026-12-19) is `object.cpp`'s task manager
with one thread doing all the work. Lean's `main` (EmitC's `emitMainFn`) initialises the
modules, then calls `lean_init_task_manager`, runs `main`, then
`lean_finalize_task_manager`; `bin/leanforth run` does the same around NAME. The rules:

- **No manager** (the initialisers, before `init-task-manager`): spawn, map and bind run
  at once and give a finished task, as Lean's do; `IO.Promise.new` is Lean's panic.
- **Spawn** (`Task.spawn`, `IO.asTask`) queues the task, first in first out within its
  priority, the highest of 0 to 8 and the dedicated level (9 and above) first
  (`lib/fifo.fs`, one queue each), and the spawner goes on, as Lean's does while a worker
  starts. A task of `LEAN_SYNC_PRIO` runs at once.
- **Map and bind** of a task not finished add a dependent to its list (newest first, as
  `m_head_dep`); when it finishes each dependent is queued, or run at once by the thread
  that finished it when it was made with `sync := true`. Of a finished task, with sync,
  they run at once.
- **Waiting** (`Task.get`, `IO.wait`, `IO.waitAny`; `suspend ( x test demand -- )`): the waiter keeps the stacks it is on, and
  a loop on stacks of its own ([lib/area.fs](FORTH_LIBRARY.md#areas)) goes on. It asks the waiters, the newest first, whether their wait
  is over, and goes back to the first such; else it runs a task, which can wait in its turn. So waits may end in any order, as with
  Lean's threads, and there are as many areas as tasks that wait, at most 4,000 (`waiters-most`; beyond it, or without memory
  for one more, a message and the THROW `rt-many-waits`, status 3 of `elab`). An area has the sizes of the main program's stacks.
  The loops' areas are kept and used again.
- **Which task** the loop runs: for the newest waiter the task waited for itself when it is queued, else the one it waits for
  (followed), else the next of the queues; for a wait inside a task the first one whose dependency has finished comes
  before those just spawned. Lean's threads give no order between the two; the woken one may
  be of a lower priority. Each choice that passes over the first of the queues counts: a task waited for, a woken one, a waiter that
  goes on. After 256 of them (`passed-most`, a judgment, well under `waiters-most`) the waiter that has waited longest goes on, if its wait is over, and then the
  queues' first has its turn: a chain of tasks that map a finished one until a spawned task stops them, or two tasks that wake
  each other by turns, would else keep it waiting for ever. While 2,000 or more tasks wait (half of `waiters-most`) no woken task goes before
  the queues' first: each task of such a chain can wait too, and several chains need several turns before there are too many waits. (A look that runs a task never takes the count back, so tasks that look now and then
  do not keep the longest waiter waiting.) After a million waits ended with no task begun a line on standard error says so.
- **What a task finds**: each runs as a pool worker would: its heartbeat
  count from 0 and on standard streams of its own (Lean's are per thread), the waiter's
  kept, `IO.checkCanceled` reading its flag. A THROW that a task does not catch goes to the newest waiter. With nothing left to run and
  no wait over, the program is deadlocked: a message and the THROW `rt-deadlock`, which
  `elab` reports with status 2.
  `IO.waitAny` gives the first task of the list that has finished, as `wait_any_check`.
- **Gforth 0.7.3** has no guarded areas (`areas?`): there a wait runs the tasks on the waiter's own stack, one above the other, and a
  task that waits for what only a waiter below it would do is a deadlock.
- **`IO.getTaskState`** (and `IO.hasFinished`, `IO.Promise.isResolved`) only reads the
  state, as Lean's `lean_io_get_task_state` does. In Lean the tasks progress because its
  worker threads run between two looks; here nothing runs unless the one thread runs it.
  So after `look-patience` (16) looks at unfinished tasks, of any task, with no task run
  since, a look runs one step of the queues (review tr-p3c M1): a loop polling one task
  or several in turn ends, and a program that looks fewer times before it makes what the
  task waits for reads what Lean reads. The looker is put aside for it like a waiter, until a task has run or another waiter has gone on, or nothing
  else is there to go on. So the 16 looks are one of the orders that Lean's threads can give: a task that a look began may wait for the looker. Still
  different: a task that runs until it is canceled, begun by a look, runs for ever where Lean's poller goes on; and so does a loop that only reads a reference until another task writes it, as it neither waits, looks nor sleeps. (On Gforth 0.7.3 the
  task runs on the looker's own stack.) Lean's front end looks once and then waits or goes another way
  (`traceBlock`, `SnapshotTask.get?`, `AddConstAsyncResult.commitCheckEnv`); only the
  server's loops poll.
- **`IO.sleep`** outside `unswitched` puts the sleeper aside until its time is up (`sleeps`); others run meanwhile, and with nothing
  left to run the process sleeps until the first sleeper is due. So a loop that sleeps until another task has written something, or until
  `IO.checkCanceled`, ends. The time is the system's monotonic clock (`steady-us` in `lib/process.fs`): a clock set back or forward changes no sleep, and a signal does not start one again
  (on a host without the system's calls, Gforth 0.7.3 among them, it is the wall clock). Inside `unswitched`, or with no other task there, it only sleeps: by the system (`sleep-ms`), as Gforth's
  `ms` would execute what stands in Gforth's event pipe. A sleep can be longer than asked, by what the others take.
- **What a waiting task has**: a thunk it computes, a reference it has taken out (`ST.Ref.modify`), and a lock are waited for in the same way
  (`fill-wait` in `io.fs`, `sync.fs`). A recursive mutex knows the stack that has it, as one stack stands for one thread of Lean's: a `sync` task that runs on the holder's stack has it too, another task waits, and its `tryLock` gives false. (On Gforth 0.7.3, with one stack, it knows the task.)
  Who lets a lock go, or puts a reference back, steps aside if a task that waits for it could go on: he becomes one more who waits for it, and the one who has waited longest goes first. Else he could take it again at once, for ever (`steps-aside`; the whole rule: [SUSPENDABLE_TASKS.md](../design/SUSPENDABLE_TASKS.md), section 6). Two tasks that lock and unlock a million times by turns, while no task begins, bring the line `tasks only wake each other, and none begins` on standard error once; the run goes on, and no status depends on it. C++ promises no such order, but in Lean the other gets it in practice. `Condvar.wait` lets the lock
  go, waits for the next notification and takes the lock again; `notifyOne` ends every wait, which C++ allows: Lean's callers ask
  their condition again, and a program that calls `wait` without asking can see the difference. A closed term is not waited for: two tasks at once compute it twice, with the same value, where Lean's second one waits. A wait there would be refused inside a kernel check.
- **Deletion and cancellation**: a task whose last count goes before it finished is
  canceled and its closure let go unrun (unless it keeps itself alive: `IO.asTask`,
  `mapTask`, `bindTask`); its record is freed when its queue, its dependency or its run
  reaches it. `IO.cancel` sets the flag, which the dependents inherit when the task
  finishes; `IO.checkCanceled` is the running task's flag, and true while the manager
  shuts down. `lean_finalize_task_manager` runs every task still queued, and every waiting task to its end; one that can never go on
  is a deadlock.

- **Work that no task may cut into** (LeanForth's, not Lean's): while `unswitched ( i*x xt -- j*x )` runs xt, no task runs.
  A wait for a task not finished is an internal panic, a look only reads, and a `sync` task that is woken is
  queued at the highest level, to run at the next wait. No waiter goes on either, and a switch counts like a task run. A wait while
  Forth compiles is refused in the same way. The kernel bridge runs each check so
  ([BRIDGE.md](BRIDGE.md#no-other-task-runs-in-a-check)). `pin-broken?` says for good that one ran or was to run.

**State.** The queues, the task being run and the manager's state are fields of the
current context's `rt-heap` record (`heap.fs`), so two contexts (part P6's workers)
schedule independently; a queue's block is made by `context-setup` and freed by
`context-teardown`. A task not finished holds an imp record (`lean_task_imp`), a small
object of its own that is never counted. The process-wide state stays the three flags
above (the panic switches and `IO.initializing`) and the closed terms' cells, as Lean keeps
them.

**Where a multi-threaded Lean may differ.** A result that depends on timing: the order
in which two tasks' effects happen (two tasks printing), a state read while a task runs
(`IO.getTaskState` gives running only for the task being run, never for a queued one a
worker has started), and how far a canceled task got before it checked.
Demand-first waiting (the task waited for run out of turn) gives an order that some Lean run
can give, but only a Lean with at least as many workers as tasks queued ahead of it; Lean's
default is the hardware's concurrency, so a program may print what its usual run does not
(review tr-p3b L7: two dropped tasks that add to a ref, then main waits a third: Lean prints
`8` in five of five runs, LeanForth `0`, the dropped tasks not yet run). The
fixture `tests/il/fixtures/Tasks.lean` holds only programs whose output pinned Lean's
compiled program prints the same in five runs (`scripts/il_fixtures.py`); its 54 cases
(one a closed term that makes a promise, computed at its first read) agree
(`tests/il/run-fixtures.py`).

**A file that needs it.** `Mathlib/Analysis/LocallyConvex/WithSeminorms.lean` stopped with a deadlock until 2026-12-23. With LF the folder
of LeanForth and GFORTH the path of `gforth-fast`, in the folder of a built Mathlib for the pinned Lean (4 GB of memory, 6 to 8 minutes):

```sh
B=.lake/build/lib/lean F=Mathlib/Analysis/LocallyConvex/WithSeminorms P=$(dirname "$(dirname "$(readlink -f "$LEAN")")")/lib/lean:$B
for p in LeanSearchClient Qq aesop batteries importGraph plausible proofwidgets; do P=$P:.lake/packages/$p/.lake/build/lib/lean; done
"$LF"/bin/leanforth elab -D pp.unicode.fun=true -D autoImplicit=false -D maxSynthPendingDepth=3 --seeds "$SEEDS" --lean-path "$P" \
  --json --compare $B/$F.olean $F.lean; echo "status $?"
```

It ends with status 0 and `"same":true`, 187 constants `equal` and none `different`.

**Another order of the tasks.** Any order is one that Lean's threads allow, so a file's status and constants must not depend on it. The elab corpus is
run once more in a copy N of the repository in which the queues give their newest task first (a change for this test only):

```sh
mkdir "$N" && git archive HEAD | tar x -C "$N"
sed -i 's/if fifo-pop dup unlisted/if dup [ lf-lib-private >order ] fifo-live [ previous ] 1- cells + @ dup rot fifo-remove drop dup unlisted/' "$N"/src/rt/tasks.fs
for i in 1 2; do python3 "$N"/tests/elab/elab_corpus.py --seeds "$SEEDS" --lean "$LEAN" --gforth "$GFORTH" --part $i/2 > newest-$i.log 2>&1 & done; wait
```

A run that differs from the plain corpus must differ only in the order of what tasks print. Three cases end
otherwise: `woken-chain`, `woken-chain-that-waits` and `ten-woken-chains` make a new task at every look and end only when an older
one has run, which this order never reaches: the first does not end, the other two stop with status 3 (all 208 runs, 2026-12-24).

## Not here yet

`fma` and `fmaf` (Gforth has no fused multiply-add); `runtime-mark-multi-threaded`
(`Runtime.markMultiThreaded`, Lean's `lean_mark_mt`, which makes every count of an object
graph negative so that no object of it is exclusive again: refused as a runtime word not
written yet until P6, `externs.fs`, since leaving the object as it is would answer
`isExclusiveUnsafe` otherwise than Lean); the per-task arenas and heaps of part P6 (the
runtime is single-threaded, so `sync.fs`'s locks never wait and a promise's task is
resolved by the one thread or never, and `tasks.fs` runs every task on it). The words no initialiser of Init, Std or Lean calls
(slices 4a and 5a, 2026-12-19: 191, listed by `bin/leanforth run --seed ... --missing`; 204
at part P3a): LLVM's 82, libuv's 77, the elaborator's C++ (`mk-cases-on`, ...; slice 4a wrote
`add-decl`, `elab-add-decl`, their without-checking twins, `kernel-check`, `kernel-whnf` and
`kernel-is-def-eq`, [BRIDGE.md](BRIDGE.md) "Adding declarations"), `dynlib`, the profiler's
totals, `ShareCommon`, `timeit` and `allocprof`, `dbgStackTrace` and the setters of
`internalSetMaxHeartbeat` and the like (186 on 2026-12-22; [ELAB.md](../user/ELAB.md#what-a-files-code-can-do) has those a file's code can name). Of the module files (slice 5a, [MODULE_FILES.md](MODULE_FILES.md)):
writing version 3 files, reading by `mmap` at the saved base
address (every file is read and relocated), and version 3 files (closures as
code). In place of Lean's IR interpreter, `src/il/program.fs` compiles (slice M1); one known
difference: Lean remembers for the whole process, by name alone, which declaration its
executable holds, so with two environments in one process, after a module without a package
has used the executable's `Lean.Json.renderString`, a package's own function of that name runs
the executable's code too. LeanForth runs the package's own, as Lean does when that module is
imported alone (review of slice M1, L2). `Int`'s bit
operations, `Float.ofScientific` and `ByteArray.toList` are Lean code in 4.35.0 (no
`extern`), translated by part P2 onto these words.
