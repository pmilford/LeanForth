# Forth review: the fix round of the slice S1 re-check (66872f49..5ed6684e)

Range: `66872f49..5ed6684e` (`git diff 66872f49..5ed6684e -- src tests/core/check_log_isolation.py`:
14 Forth files, about +200/-130 lines, and the log-isolation check).

Findings: 0 high, 1 medium, 3 low. The medium one blocks by rule because it differs from Lean's C.
Verdict: changes requested. Fix M1 before the merge, or record it as a plan row with the
`--keep-going` option. L1 to L3 are small and can be fixed in the same branch.

## What I ran (my own probes; no suites)

- I copied `src`, `bin`, `scripts`, `tests/il`, `tests/rt` and `tests/support` into a scratch tree.
  All runs used gforth-fast 1.0.0.
- Baseline: `scripts/with-scratch.sh gforth-fast tests/il/il.fs` exits 0.
- Probe of the initialiser-failure path:
  `bin/leanforth run --seed tests/il/fixtures/init-fail.seed --verbose --stats useK 5` exits 5. Its
  output is in M1.
- Planted fault F1 is in `src/il/load.fs` `c-callable?`, which then ignores a void parameter in the
  middle (L4 undone): `: c-callable? ( info -- flag ) info-kind @ info-function = ;`.
  - tests/il/il.fs did not fail. It hung until the 120 s timeout, exit 124.
  - Cause: `voids,` got -1 and `0 ?do` ran for about 2^64 steps (see L2).
- Planted fault F2 is in `src/il/emit.fs` `walk-alts`, which then walks only the first alternative
  (`dup items 1 min 0 ?do`). tests/il/il.fs caught it at line 218 (`Unit.pick` did not compile:
  "no such word"), exit 1.
- `python3 scripts/forth-metrics.py --words 10` on the 14 files. Its summary is below.
- `scripts/check-duplicates.py`: "187 baseline groups, each with a reason, none new or grown".
- `scripts/check-lib-callers.py`: "every src/lib/ file is used outside lib/ or listed with a plan row".
- Lean's side: I read EmitC.lean from the pinned toolchain's `src/lean/Lean/Compiler/LCNF/EmitC.lean`,
  `withErrRet` and `emitDeclInit` at lines 978-1000 and `main` at lines 1120-1151.
  - I did not run pinned Lean. The init-fail fixture's expected values were already recorded.
- Not run: `make test`, `make tier`, `make cover-changed` and the fault runner. The implementer's
  recorded runs stand, and a done check was running in the checkout.

## Medium

**M1. After a failed initialiser, `inits` keeps going.**
- Where: `src/il/load.fs:111-114`.
- Later initialisers run on cells that hold no value. Lean stops at the first error.
  - EmitC's `emitDeclInit` wraps every `initialize`/`builtin_initialize` action and every constant
    with an init function in `withErrRet`: `res = ...; if (lean_io_result_is_error(res)) return res;`.
  - `main` then runs `lean_io_mark_end_initialization()`, shows the error and returns 1. No later
    initialiser runs.
  - The fix round added the stop before NAME (status 5, `init-check`). That part is right, and so is
    its order after `io-mark-end-initialization`, as in Lean's `main`.
  - But `inits` still runs every pending initialiser after the first failure.
- Observed (the probe above):
  ```
  initialisation failed: k._closed_1 (THROW -4410)
  initialisation failed: kn._closed_1 (THROW -4410)
  initialisation failed: kn (THROW -9)
  initialised 4 failed 3
  leanforth run: the initialisation of k._closed_1 failed
  ```
  - `kn`'s initialiser read its failed auxiliary's empty cell as an object and got THROW -9 (an
    invalid address).
  - `k`'s initialiser read 0 from `k._closed_1`'s cell and was counted as initialised, holding a wrong
    value.
  - On a host that does not trap a null read, this is a crash rather than a THROW.
  - A later `initialize` action with an effect would run in LeanForth and not in Lean: printing, a
    file, an `IO.Ref` write.
- The run still stops with status 5 and prints no result. So this is not a wrong result, but the
  effects and memory accesses before the stop differ from Lean.
- Fix: stop at the first failure.
  ```forth
  \ Initialise one declaration; false when it failed: the rest are not run (EmitC's
  \ emitDeclInit returns at the first error, withErrRet; main then stops).
  : init-try ( ld info -- ld go? )
    dup ['] init-one catch ?dup if nip init-failed false exit then
    nip if 1 over ld-init-ok +! then true ;
  : inits ( ld -- )
    dup ld-pending slab-data cells bounds ?do i @ init-try 0= if leave then cell +loop drop ;
  ```
  - Correct run.fs:20-22 and RUN.md. "--verbose names every failed one" becomes "the one that failed".
  - If counting failures across all of Init is wanted for measuring, add an option such as
    `--keep-going`, documented as unlike Lean, as the re-check suggested.
  - Test: pin `--stats` on init-fail.seed to "failed 1".
  - Fault: drop `0= if leave then`.

## Low

**L1. The log-isolation exemption in `tests/core/check_log_isolation.py:91` is wider than the three
layers need.**
- For the kernel today it holds:
  - Kernel files are still checked for log words beyond the protocol and for every word in
    `NAME_LOOKUP`.
  - `evaluate-in` is now in `NAME_LOOKUP`, so no kernel, core, import, present or cli file may name it.
    `src/lib/module.fs` is exempt only for its own `evaluate` and `evaluate-in`.
  - rt, il and bridge are still refused any log word by name (the last line of `layer_problems`).
  - `bin/leanforth run` loads only `src/load/rt.fs` and `src/il/run.fs` (`scripts/leanforth-run.sh:140`),
    so no process holds the kernel and a layer that runs text.
- Three things weaken it:
  - (a) `bridge` is exempt before it exists. TRANSLATION_ROUTE.md makes `src/bridge/` the P4 kernel
    bridge, the one layer that will share a dictionary with the kernel by design. Text it runs could
    reach a log word by a string the token check never sees.
  - (b) `il` is exempt from every word, but it uses only `search-wordlist`, on its own word lists.
  - (c) The comment's claim that "scripts/check-layers.py keeps the kernel, core and import layers from
    loading them" covers only the listed entries. `FOLDER_RULES` (check-layers.py:52) has no row for
    `il`, so nothing stops an il file from requiring a kernel file.
- Fix:
  ```python
  RUNS_TEXT = {"author", "program", "rt"}
  # il looks up its own word lists only (lean-decls, lf-rt, lf-rt-missing)
  LAYER_LOOKUPS = {"il": {"search-wordlist"}}
  ```
  - Check `lookups - LAYER_LOOKUPS.get(layer, set())`.
  - Leave `bridge` out until its design review decides.
  - Add `"il": {"lib", "rt", "il"}` to check-layers' `FOLDER_RULES`.

**L2. A -1 in a count field turns a missed guard into a hang (planted fault F1).**
- Where: `info-voids` (decls.fs:83) holds "-1 when a void one comes before another".
- `export-xt` (load.fs:145-146) trusts it to be a count, and `voids,` loops `0 ?do` on it.
- Only `c-callable?` keeps -1 away. Without that guard, il.fs hangs rather than failing.
- Fix: make the word that uses the count refuse it, so the guard sits at the point of use.
  ```forth
  : export-xt ( info -- xt ) dup info-voids @ 0< if decl-failed-throw throw then
    dup info-voids @ 0= if info-xt @ exit then
    >r :noname r@ info-voids @ voids, r> info-xt @ compile, postpone ; ;
  ```
  - Alternatively keep the count a count and add a flag field `info-no-c` (no C form).
  - Either way, `c-callable?` stays as the filter that keeps the bind count right.

**L3. Re-entrancy (step 4a): two new module-level cells are written at run time.**
- The cells: `create panic-messages true ,` and `create exit-on-panic false ,` (heap.fs:99-100).
- The writers: io.fs:81-82 `set-panic-messages` and `set-exit-on-panic`, called by Lean code through
  `lean_set_panic_messages` and `lean_set_exit_on_panic` from any task, at any time.
- This follows Lean, which keeps one of each for the process (object.cpp `g_panic_messages`,
  `g_exit_on_panic`). It is the option the re-check's L2 offered, and the same exception the re-check
  accepted for `initializing`.
- heap.fs's header and RUNTIME.md now list them. The baseline for heap.fs starts at globals 2.
- Two gaps:
  - Record it as a step-4a exception in the log row.
  - Add a test that pins the behaviour: a context made after `false set-panic-messages` still reads
    false. Nothing tests this yet; tests/rt/io.fs:46 and 148 set and reset the switch within one
    context.
  ```forth
  T{ false set-panic-messages  <make and enter a new runtime context>  panic-messages @
     <leave it>  true set-panic-messages -> false }T
  ```

## The re-check's items: each was applied as written or better

| Item | Applied |
|---|---|
| H1 a failed initialiser | stop with status 5 before NAME (`init-check` and `init-stop`, run.fs:243-248), first failure kept (`first-failed`), fixture InitFail.lean with pinned statuses, faults for init-check and first-failed; the remaining gap is M1 |
| H2 mix-hash | `uint64-mix-hash` is `mix-hash`; `mix-m` deleted |
| H3 array copies | `in-array?` used; one `sarray-span` in array.fs; `sarray-text` gone from string.fs and io.fs; `copy-bytes` as written |
| M1 the seal | load-seed, load-init and rt-bind refuse once sealed; faults planted for each; `load-init` now returns an outcome |
| L1, L2 | heap.fs's sentence fixed; panic switches made process-wide (L3 above) |
| L3 mark-multi-threaded | removed, so a call fails closed as a runtime word not yet written; the header explains why |
| L4 void in the middle | `export-voids` gives -1 and `c-callable?` refuses the bind; tested at il.fs:441-444 (see L2) |
| L5 file seeds | `.twice` names the twice-declared name and points to RUN.md; `load-twice` tested at il.fs:389-391 |
| L6 `slice-into` | the locals version, as written |
| emit.fs REFACTOR | `walk-alts`, `walk-in`, `walk` (em xt kept; `walk-decl` adds the `2drop`), `kept-arg,` and `kept-args,` with `item-bounds` in il.fs, `emit-decl`: as written. `joined` is gone: `ty-word` and `apply-word` use `em-text` and the library's `bytes-append`, the ruling's `text+` moved into lib/bytes.fs (better: reuse) |
| load.fs REFACTOR | `bound+`, `bind`, `r-export` (`c-name` named `export-cname`), `.init-failed`, `inits`: as written; `init-failed` keeps `2r> drop first-failed`, which H1 needs |
| run.fs REFACTOR | `s-array` as written |
| object.fs and array.fs REFACTOR | `err-type` (lf-rt-private), `internal-panic`, `panic-line`: as written |
| words.fs and module.fs REFACTOR | `named-in` and `evaluate-in` in lib/module.fs, `rt-form` and `inline-entry` as written. `named-in` drops the old `-rot` (`get-current >r >r set-current nextname r> execute r> set-current`), behind `[defined] nextname` |

The dead check removed from `call,` (emit.fs:270-272) is really unreachable:
- Its only caller is `fap,` (emit.fs:287). It takes the record from `callee` (emit.fs:262-263), which
  emit-fails on 0 and on `info-none`.
- Between the two, only `ys-fit`, an `info-skip` read and `kept-args,` run, and none of them writes
  `info-kind`.
- `pap,` has its own checks and does not call `call,`.

No new difference from Lean's C in the other changed words:
- `io-result-get-error` is `io-result-get-value`, `0 ctor-get`, which matches lean.h's
  `lean_ctor_get(r, 0)` for both.
- The panic switches' defaults (true, false) match object.cpp.
- `main`'s order is right: end of initialisation marked, then the result checked.
- Status 5, not Lean's 1, is run's own documented code for a run that stops.

## Reuse (step 3a)

What I searched:
- the library's word index in FORTH_LIBRARY.md;
- `src/` for the shapes of `bytes-append` (`2over +`, `bytes-put`), `item-bounds`
  (`cell+ swap ... cells bounds`, `cell-count cells bounds`) and `err-type` (`stderr write-file`);
- `named-in` and `evaluate-in` by name;
- `check-duplicates.py` (nothing new or grown) and `check-lib-callers.py` (all good).

What I found:
- `bytes-append` reuses `bytes-put`. Its callers are emit.fs's `ty-word` and `apply-word`, and its
  tests are at tests/lib/bytes.fs:187-189.
- `named-in` and `evaluate-in` have three callers (decls.fs, emit.fs, words.fs) and tests at
  tests/lib/module.fs:25-37.
- `item-bounds` equals `cell-count cells bounds` (lib/bounds.fs). The array accessor `items` reads
  better here, so this is not a finding.
- decls.fs:137 writes a missing word's message to stderr with `drop` on the ior. That is a different
  policy from `err-type`, which is private to rt, so this is not a copy.

No blocking reuse finding.

## Re-entrancy (step 4a)

New module-level state, and who writes it:
- `panic-messages` and `exit-on-panic` (heap.fs:99-100): io.fs's switch words, at run time (L3).

Unchanged:
- `sealed` (decls.fs), written once by `run-name`; accepted by the re-check.
- `initializing` (externs.fs); accepted.

New loader fields `ld-first-failed` and `ld-twice` are in the loader record, not globals.

## Forth style

Metrics (`forth-metrics.py --words 10`, the 14 files): 905 words.

| Measure | Value |
|---|---|
| Words of 1-2 lines | 744 (82%) |
| Words of 3-5 lines | 161 (17%) |
| Words over 5 lines | 0 |
| Without a stack comment | 0 |
| Globals | 34 (CREATE 18, RT-NEEDS 7, XT-TABLE: 5, VARIABLE 2, 2VARIABLE 2) |
| Locals | 44 |
| Deep shuffles | 101 |
| Return-stack operations | 318 |
| Lines over 90 characters | 0 |

- The longest words are 5 lines: emit.fs `note-size`, `prepare`, `start-word`, `abandon` and
  `emit-forward`; load.fs `load-seed`; run.fs `seed-failed`, `.stats` and `run-cli`.
- Per file against the re-check's ruling:
  - load.fs: shuffles 5. The ruling's `export-cname` and `r-export` have 2; `r-forward`, `sig-keep`,
    `r-sig` and `load-seed` were accepted earlier.
  - load.fs: rstack 24. The ruling's code, with `2>r` in `init-failed`, `>r` in `bind` and `r-export`.
  - emit.fs: shuffles 7, rstack 58. As the ruling estimated.
  - run.fs: globals 9 (the rt-needs lines, accepted).
  - words.fs: shuffles 7 (accepted).
  - heap.fs: globals 2 (L3).

Style notes (not findings):
- words.fs `inline-text` traded the one-value `here >r .. r>` bracket for a local `{: start :}`. The
  ruling did not ask for this. Either form is fine; FORTH_STYLE §4 asks that the review say why a
  local helps. Here it lowers the return-stack count by two, with no gain in clarity. Accept.
- `initialise` drops `load-init`'s outcome. The comment explains why it is always ok there
  (`run-name` seals after `ready`), so this is not a status used as a flag.
- `twice`'s comment says emit-decl's `outcome-invalid` means a second declaration. That holds because
  load-seed refuses a sealed program at its entry, and `decl-try` returns only ok or unsupported. A
  new invalid reason in emit-decl would make run's message wrong; keep the comment beside
  `emit-decl`.

## Uncertainties and remaining test gaps

- No test pins the text of run.fs's `.twice` and `init-stop` messages. The run-cli tests and fixtures
  check the statuses, and il.fs checks `load-twice`'s name.
- `named-in` exists only on hosts with Gforth's `NEXTNAME` (0.7.3 and 1.0 have it). On another
  Forth-2012 host, decls.fs, emit.fs and words.fs fail to load rather than misbehave. The dependency
  is isolated and documented in lib/module.fs.
- `evaluate-in` does not restore the compilation word list on a THROW (documented, tests/lib/module.fs:5).
  Its one caller runs at load time, where a THROW ends the load.
- I did not run pinned Lean on a fixture with two `initialize` actions, a failing one before one that
  prints. M1 rests on EmitC's source and on the LeanForth probe above.
- This AI review does not replace the owner's review of trusted semantics. M1 concerns the run's
  behaviour against Lean's `main`, not the kernel.

## Fixes (branch tr-s1d; read by the coordinator, not re-reviewed)

| Finding | Commit | Test that fails without it |
|---|---|---|
| M1 | `ffa1ec14` | tests/il/il.fs: Unit.bad's failing IO action moved to the end of its seed, Unit.afterBad after it left uninitialised and `load-inits` 9 1; tests/il/run-fixtures.py: `run --stats` on init-fail.seed prints `initialised 1 failed 1` (it printed `initialised 4 failed 3`); fault `s1-inits-past-first-failure`. No `--keep-going` option. run.fs and RUN.md now say `--verbose` names the one that failed; RUN.md's table: Init, Std and Lean 37,703 initialised, 1 failed (`Lean.Level.data._override._closed_0`, at `level-mk-data`) |
| L1 | `7223cf87` | tests/core/test_check_log_isolation.py (in `make test-log`): il may not name `evaluate`, the bridge not `search-wordlist`, the kernel not `evaluate-in`; tests/scripts/test_check_layers.py: an il file loading the kernel fails |
| L2 | `48dfc4fd` | tests/il/il.fs: `c-voids` THROWs decl-failed-throw on Exp.mid's -1 and gives Exp.two's 2; faults `s1-c-callable-ignores-voids` (F1 above, now caught at the seed load in under a second) and `s1-export-xt-takes-negative-voids` |
| L3 | `b40cda08` | tests/rt/io.fs: after `false set-panic-messages` and `true set-exit-on-panic`, a new context reads false and true (fails when either switch is a field of the context); the step-4a exception is named in the log row |
