# Forth re-check: slice S1 (branch tr-s1, head 66872f49) after the P1 and P2 fix rounds

Ranges read: runtime fixes `4f2c1665..b1dd89dc` (merge cb2b8401), IL fixes and integration `06f96078..66872f49`
(first parent), and the new files src/rt/heap.fs, src/rt/externs.fs and src/rt/ir.fs. Worktree
agent-afa668fb53231a24a, read-only. Reviewer: Forth reviewer (AI), 2026-12-19.

Findings: 3 high (all block the merge: one is a difference from Lean, two are reuse), 1 medium, 6 low.
The ratchet ruling is in section 3.

**Verdict: not ready to merge.** Every finding of the two earlier reviews is fixed, or fixed apart from a
small remainder (section 1). All 6 fixes I reverted are caught by their tests, and all 5 probes print
what pinned Lean prints. Three things block the merge:
- New H1: when a constant's initialisation fails, `run` prints a wrong value with exit status 0.
- New H2 and H3: externs.fs re-implements hash64's `mix-hash` and two array.fs words.
- The emit.fs and load.fs shuffles: the P2 locals fix (S1) swapped locals for `pick`/`rot`. The factorings
  are in section 3.

## What I ran (my own probes; no suites)
- `python3 scripts/forth-metrics.py --words 10` on the 22 files of src/rt, src/il and src/lib/bounds.fs.
- `check-forth-quality.py`'s `ratchet()`, run in a scratch `git archive` copy of 66872f49. The script itself
  needs a git checkout, so I called the function directly. I also made a per-word comparison against
  4f2c1665 (rt) and 06f96078 (il).
- `python3 scripts/check-duplicates.py`: exit 0, "187 baseline groups, none new or grown". It misses H2
  and H3.
- 6 planted reverts in the scratch copy, each run with gforth-fast through scripts/with-scratch.sh on the
  test file that should catch it (section 1).
- Pinned Lean 4.35.0 (absolute toolchain path):
  - `lean Probe.lean` and `lean K.lean` for the expected values.
  - `lean --run scripts/dump_ir.lean OUT --file F` for the seeds.
  - `bin/leanforth run` with GFORTH=gforth-fast.
- Init's seed alone: `run --seed init.seed --stats` reports 37,742 bodies, 20,069 initialised, 0 failed,
  63 exports bound, 19 runtime words missing (19 uses). `--missing` lists them: sharecommon x4, promises
  x3, fma/fmaf, dbg-* x4, chmod, io-get-tid, io-allocprof, io-timeit, option-get-or-block,
  internal-get-hardware-concurrency.

## High

**H1. A failed initialisation leaves the constant's cell 0, and `run` then reports a wrong result with
exit status 0.** This is a difference from Lean's C.
- Where: load.fs:91 and 101-103 (`init-try` counts the failure and goes on), emit.fs:285 (a constant read
  is `cell @`, compiled as a literal address) and run.fs:233-235 (`initialise` never looks at
  `load-inits`).
- Lean: EmitC's `emitDeclInit` ends each initialiser with `if (lean_io_result_is_error(res)) return res;`,
  and `main` stops before user code runs.
- Reproduction (scratch probe/K.lean, a seed made with `--file`):
  ```lean
  def k : UInt64 := dbgSleep 1 fun _ => 42
  def useK (n : Nat) : UInt64 := k + n.toUInt64
  ```
  - Pinned Lean: `#eval useK 5` gives 47.
  - `bin/leanforth run --seed k.seed useK 5` prints "runtime word not yet written: dbg-sleep" on stderr,
    then **5, with exit 0**. `--stats` says "initialised 4 failed 3".
  - An object-typed constant (`kn : Nat`) stops with THROW -9 (exit 5) instead.
  - So any constant whose initialiser reaches one of the 19 missing words can give a silent wrong value.
- Fix (recommended): keep compiled code unchanged and fail closed. `initialise` runs `load-init`, then, when
  `load-inits` reports failures, prints the first failed name and exits with status 5 before NAME, as
  Lean's main does. Make `--verbose` list all of them.
  - If a mode that keeps going is wanted, use a `--keep-going` option documented as unlike Lean. A better
    version also sets each failed constant's info to `info-failed`, so that `run NAME` refuses a NAME that
    reads it.
  - Add the K.lean case as a fixture with a pinned exit status, and plant a fault that ignores the failure
    count.

**H2. Reuse (blocks by rule): externs.fs:86-89 re-implements lib/hash64.fs's `mix-hash`.** This is the
same copy that P1's H2 removed from std-hashmap.fs.
- `$c6a4a7935bd1e995 constant mix-m` and `: uint64-mix-hash ( h k -- h' ) mix-m * dup 47 rshift xor mix-m
  xor xor mix-m * ;` compute hash64.fs:65 `mix-hash`, which string.fs:280 already uses.
- check-duplicates misses it because hash64 factors out `shift-mix`.
- Fix:
  ```forth
  require ../lib/hash64.fs
  : uint64-mix-hash ( h k -- h' ) mix-hash ;
  ```
  Delete `mix-m`, and add externs.fs to hash64's callers in FORTH_LIBRARY.md.

**H3. Reuse (blocks by rule): externs.fs copies two array.fs words. This includes the duplicate the brief
names.**
- externs.fs:59-60 `in-bounds? ( a i -- a i flag )` is array.fs:75 `in-array?`, which does the same scalar
  test and `unbox` test against `array-size`. Use `in-array?` in `array-get-borrowed` and delete
  `in-bounds?`.
- `sarray-span` (externs.fs:65), `sarray-bytes` (array.fs:150) and `sarray-text` (string.fs:254) overlap.
  The one shared word, in array.fs's lf-rt-private section, which every rt file sees:
  ```forth
  \ A scalar array's data and its length in bytes (size times element size).
  : sarray-bytes ( a -- n ) dup sarray-m-size @ swap sarray-elem-size * ;
  : sarray-span ( a -- c-addr u ) dup sarray-cptr swap sarray-bytes ;
  ```
  - Replace string.fs's `sarray-text` everywhere with `sarray-span`: string.fs:257-259 and io.fs:209
    and 225, where the element size is 1, so the value is the same.
  - Delete externs.fs's private copy.
  - `copy-bytes` (array.fs:154) becomes `2dup >r sarray-span r> sarray-cptr swap move`.

## Medium

**M1. The seal of P2's M4 is partial: three record kinds and `load-init` still write after
`lean-code-seal`.**
- `emit-decl` (emit.fs:503) and `emit-forward` (emit.fs:483) refuse after the seal.
- These do not:
  - `r-sig` and `r-init` (load.fs:125-129) make words in `lean-decls` through `info-make`.
  - `r-export` (load.fs:140) binds a not-yet word through `rt-bind` (decls.fs:169).
  - `load-init` writes constant cells.
- A seed that holds only X, Y or N records loads after a run without complaint. decls.fs:49 says "nothing
  is written after it".
- Fix: refuse once, at the entry: `: load-seed ... lean-code-sealed? if 2drop 2drop outcome-invalid exit
  then ...`, and the same check at the start of `load-init` and `rt-bind`. Add a test: an X-only seed after
  a run is refused.

## Low
- **L1.** heap.fs:4 says "every cell the runtime writes after it has loaded is a field of this record".
  externs.fs:105's `create initializing` is written at run time by `io-mark-end-initialization`.
  - It is right that it stays process-wide: Lean's `g_initializing` (io.cpp:78) is a process global, and a
    worker must see the main task's value.
  - Fix the heap.fs sentence, and list the exception in RUNTIME.md's state list.
- **L2.** The panic switches in the record (heap.fs:66-67, set up by `panic-setup` for each context) are
  process globals in Lean (`g_panic_messages`, `g_exit_on_panic`). A context made later starts with the
  defaults, not with what the main task set. This only matters from P6 on; record it in RUNTIME.md or
  make the switches process-wide.
- **L3.** `runtime-mark-multi-threaded` (externs.fs:98) does nothing. In Lean, `lean_mark_mt` makes the
  count negative, so `isExclusiveUnsafe` is false afterwards. Here the object stays exclusive. Only that
  query can see the difference; say so in the header next to "one thread".
- **L4.** `export-xt` (load.fs:133) supplies only trailing void parameters, while `kept-args,` drops every
  void parameter at an extern call. An export with a void in the middle, like il.fs:405's `Exp.mid`,
  binds one argument short, which unbalances the stack.
  - Fix: refuse the bind (count it as not bound) when the declaration has a void parameter that is not
    trailing.
  - I did not count whether any 4.35.0 export has one.
- **L5.** A `--file` seed carries its own copies of Init's declarations. Loading it after `--seed
  init.seed` is refused at its line 3 (Nat.add declared twice, exit 4). So user code cannot run on top of
  Init's seed, and the brief's "with Init's seed" probe setup was not possible.
  - My probes ran on the file seeds, which are self-contained (runtime: the real src/rt).
  - Say in RUN.md that file seeds are standalone, or give dump_ir a mode that leaves out imported modules.
- **L6.** P1's L1 is only partly fixed. `slice-into` (array.fs:210) still takes 5 items, with two
  `2 pick`s and a `rot`. The locals version is in section 3.

## 1. The earlier findings

**P1 (runtime):**
- Fixed:
  - H1: b63ba3ea; check-duplicates exits 0.
  - H2: b63ba3ea; std-hashmap.fs:63 uses `mix-hash` (but see the new H2).
  - H3: 252572d0; the heap record.
  - H4: 141c8858. **Reverted F1 (dec-child): tests/rt/object.fs fails.**
  - M1: 44622e46; `ck-room` and friends. **Reverted `?ck ck-room` in append: tests/rt/checking.fs fails**
    (`append refused -> rt-no-room`).
  - M2: 0fc1384c; the inline form is resolved at `macro:` time with `]] [[` in lf-rt-inline's order.
  - M3: d57f70f1; `field!`, `ctor-1` and `ctor-2`.
  - M4: 4f49fb34; conversion rows.
  - M5: 0fc1384c; `rt-form-reference`/`rt-form-code` before loading, `rt-form-late` after.
  - L2: b1dd89dc; generated by `gen`.
  - L3: tests/rt/forms.fs:56.
  - L4: b1dd89dc; `little-endian?` at object.fs:62.
  - L5: `array-count` uses `nat-to-size-t`.
- Partly fixed: L1, in d57f70f1. `add-bytes`, `set-char` and `nat-powmod` were split up; `slice-into`
  remains (new L6).

**P2 (IL), fixed in 0cd0ecd4 unless named:**
- Fixed:
  - H1. **Reverted `dropped?` to the erased test alone: il.fs fails.**
  - M1. **Reverted the `1 xor`: il.fs fails** (`Unit.shared`).
  - M2, by `ys-fit` and `ys-fewer`. **Reverted `ys-fit`: il.fs fails.**
  - M3, by `amount` and `index`. **Reverted `index` to `num`: il.fs fails.**
  - M5: `keepBoth` and fault il-reset-shared-reuses.
  - L1: emit.fs:360-362.
  - L2: `del-object`, with src/rt/ir.fs.
  - L3: `kept?` and `skip-bit` with `cell-bits`.
  - L4: il.fs:171-187, ap16 and ap17.
  - L5: the version and githash refused (il.fs:302); the depth check in `checked-call`.
  - L6: fields.fs:20-23.
  - L7: il.fs:163.
  - R1 and S3: `cell-counted=` in bounds.fs:199.
  - S2: `typed-need`, `apply-need`.
- Partly fixed:
  - M4: the seal exists, but see M1.
  - S1: the locals were removed, but traded for picks (section 3).
- Expanded, not read in full: L9, SEED.md (+74 lines). It names ToIR, ExplicitRC, ir_interpreter,
  struct/union, a folder per version, the internal dump_ir APIs and test-il-run-e2e.

All 6 sampled reverts are caught by the test the fix added.

## 2. The new code

**Module-level cells in src/rt and src/il, each classified:**
- Load-time tables: kind-sizes, kind-fields, lead-sizes, nat-kind, int-kind, errno-rows, handle-class,
  std-class, open-modes, ty-suffixes, rt-used, inc-names, why-names, lean-types, type-names, expr-names,
  entry-names, entry-fields, the xt-tables and the rt-needs lines.
- Load-time generator state: `macros` (words.fs:91), gen-text, gen-a and gen-b (words.fs:166-168), `from`
  and `conversion` (fixed.fs:103-104) and `kind` (float.fs:78). None is sealed: P1's "consider a seal for
  `macro:`" still stands.
- Defers set once at load: apply-rest, stream-of-handle, walk, body, body, and deeper.
- Heap fields: every cell P1's H3 listed, now in `rt-heap`, a context-record member (heap.fs:54-98).
- The compiled image: word lists, info records and constant cells, guarded by `lean-code-seal` (decls.fs).
  The guard is partial (M1).
- Violation, though defensible: externs.fs:105 `initializing`, written at run time (L1).
- The seal flag itself: decls.fs:108 `sealed`, written once, by run-name.

**The heap record:** it is right.
- Field words fetch `lf-context` (a user variable) and add an offset, compiled inline with `opt:` on 1.0.
- `context-setup` zeroes the record and `context-teardown` frees what it owns.
- Pages are not given back when a context is freed; this is stated (P6).

**The form switch (M5):**
- `rt-form` refuses after the word exists.
- A code form makes the reference an `alias` and the inline entry a call.
- `]]`/`[[` are Gforth words, not Forth-2012. They are used in words.fs alone; daily 0.7.3 coverage is not
  rechecked here.

**X records and deferred initialisation:**
- Binding to a not-yet word's body cell is sound, and lf-rt's own word wins, as Lean's linker would give.
- Compiling everything before any initialiser matches Lean's linking (load.fs:8-12).
- Differences found: H1 and L4.

**externs.fs against lean.h and io.cpp:**
- `array-get-borrowed` (def borrowed: dropped in bounds; out of bounds it goes through array-get's inc and
  panic) matches.
- These match: `sarray-dec-eq`, `void-mk`, `expr-data` (the IR marks e borrowed: lean.seed:69118),
  `runtime-forget`/`hold`, `is-scalar`, `ptr-addr`, the linear mark bit (bit 7 of m_other = bit 55) and
  the propagate functions.
- `io-initializing` starts at 1, as `g_initializing`.
- Differences: L3 (mark_mt). The rest is reuse (H2, H3).
- ir.fs: `del-object` skips scalars, as lean.h:591 does; `internal-panic-unreachable` prints
  object.cpp:102's message. Both match.

## 3. The style ratchet: a ruling for every file over its baseline

| File: count | Ruling | Reason or replacement |
|---|---|---|
| il/emit.fs: shuffles 16>1 | **REFACTOR** `walk-alts`, `kept-args,`, `joined`/`apply-word`, `emit-decl`. ACCEPT `sets,`, `num,`, `extern-rt` and `ty-word`'s 2 | Code below; afterwards about 7 should remain, and the baseline goes to that number |
| il/emit.fs: rstack 52>42 | ACCEPT | one-value `>r..r>` brackets left where S1's locals were removed (unbox, extern-done, decl-try, self-call?) |
| il/load.fs: shuffles 10>4 | **REFACTOR** `bind`, `r-export`, `init-failed`, `inits` | Code below; 0-2 remain |
| il/load.fs: rstack 18>11 | ACCEPT | export-xt's and load-seed's brackets around `:noname` and the loader |
| il/run.fs: shuffles 2>0 | **REFACTOR** `s-array` | Code below |
| il/run.fs: globals 9>6 | ACCEPT | the new rt-needs lines are load-time name lists |
| il/decls.fs: rstack 10>9 | ACCEPT | rt-name's refusal path drops its buffer from the return stack |
| il/decls.fs: globals 1>0 | ACCEPT | the seal flag M4 asked for, written once |
| lib/bounds.fs: shuffles 6>5, rstack 24>22 | ACCEPT | `cell-exchange` is the classic exchange (P1's H1); `cell-counted=` is R1's word |
| rt/array.fs: rstack 71>66 | ACCEPT the brackets of `src-slice` and `copy-bytes`. **REFACTOR** `slice-into` (L6) | Code below |
| rt/ctor.fs: rstack 20>18 | ACCEPT | `field!`, `u32-field!` and `u64-field!` are P1 M3's own factoring |
| rt/math.fs: rstack 25>18 | ACCEPT | the powmod state words keep m across one step: P1 L1's split |
| rt/object.fs: rstack 17>10 | **REFACTOR** `internal-panic` (and array.fs `panic-line`, the same phrase). ACCEPT `object-bytes` | `stderr >r .. r@ .. r>` is an emulated local; `object-bytes`'s bracket guards an overflow check |
| rt/string.fs: rstack 49>45 | ACCEPT | brackets of the L1 splits (put-bytes, extract-range, prefix, suffix, name-mk-*) |
| rt/words.fs: shuffles 7>6, rstack 10>4 | **REFACTOR** `rt-form` and `inline-entry` with a shared library word (also reuse: decls.fs `named-in` is the same bracket). ACCEPT alias-text's `-rot` and `macro:`'s `2 pick` | Code below |
| rt/nat.fs: shuffles 11>10 | ACCEPT | `arena-try`'s `2over 2over` keeps the four inputs of a retry (P1 H1's merged word) |
| rt/heap.fs: shuffles 1>0 | ACCEPT | heap-field's `2swap` orders two texts for gen-names |
| rt/fixed.fs: globals 2>1 | ACCEPT | `conversion` is load-time generator state, like `from`, which P1 accepted |
| rt/externs.fs: globals 1>0 | ACCEPT | `initializing` is Lean's process flag (L1: fix the heap.fs sentence) |

**emit.fs.**
- `walk` keeps em and xt, so the alternatives need no picks. The callers of `walk` add one `2drop`.
  ```forth
  defer walk ( em xt node -- em xt )
  : walk-alts ( em xt cs -- em xt )
    dup items 0 ?do dup i triple alt-body @ swap >r walk r> loop drop ;
  : walk-in ( em xt node -- em xt )
    dup node-kind @ il-jdecl = if node-v @ walk exit then
    dup node-kind @ il-case = if node-cs @ walk-alts exit then drop ;
  :noname ( em xt node -- em xt )
    begin dup while >r 2dup r@ swap execute drop r@ walk-in r> node-next @ repeat drop ;
  is walk
  ```
- The mask shifts with the arguments: at the mask's width it is 0, so every later parameter is kept,
  exactly as `kept?` does now. `item-bounds` goes in il.fs beside `items`.
  ```forth
  : item-bounds ( array -- end start ) dup cell+ swap items cells bounds ;
  \ y compiled unless bit 0 of skip leaves it out; skip moved on to the next parameter.
  : kept-arg, ( em skip y -- em skip' ) over 1 and if drop else >r over r> arg, then 1 rshift ;
  : kept-args, ( em ys skip -- ) swap item-bounds ?do i @ kept-arg, cell +loop 2drop ;
  ```
- Texts are built in the buffer with one word (the names are at most 16 bytes; em-buf holds 255).
  ```forth
  : text+ ( buf u1 c-addr u -- buf u1+u ) 2over + swap dup >r move r> + ;
  : em-text ( em -- buf 0 ) em-buf 0 ;
  : ty-word ( em c-addr u ty -- c-addr' u' ) >r rot em-text 2swap text+ r> ty-name text+ ;
  : apply-word ( em n -- c-addr u ) >r em-text s" apply-" text+ r> u>decimal text+ ;
  ```
  `joined` is gone. Its 4 shuffles plus apply-word's 1 become ty-word's 2 and text+'s 1.
- ```forth
  : emit-decl ( em decl -- outcome )
    lean-code-sealed? if 2drop outcome-invalid exit then
    dup declared-before? if 2drop outcome-invalid exit then
    over em-fwd 0 swap ! decl-info dup decl-xt decl-try ;
  ```

**load.fs.**
- ```forth
  \ xt bound as the runtime word of C name c-addr u (named in ld's buffer); counted when bound.
  : bound+ ( ld flag -- ld ) if 1 over ld-bound +! then ;
  : bind ( xt c-addr u ld -- ld )
    dup >r ld-name rt-name if rt-bind else drop false then r> swap bound+ ;
  \ X NAME CNAME: the rest's next field, the first one dropped.
  : c-name ( c-addr u -- f-addr f-u ) rest-field 2swap 2drop ;
  : r-export ( ld -- ld ) >r
    r@ ld-seed seed-rest rest-field exported ?dup
    if export-xt -rot c-name r> bind exit then 2drop r> ;
  ```
  The 5 shuffles of `bind` and `r-export` become 2.
- ```forth
  : .init-failed ( info code -- )
    ." initialisation failed: " swap info-name@ type ."  (THROW " 0 .r ." )" cr ;
  : init-failed ( ld info code -- ld )
    2>r dup ld-verbose @ if 2r@ .init-failed then 2r> 2drop 1 over ld-init-failed +! ;
  : inits ( ld -- ) dup ld-pending slab-data cells bounds ?do i @ init-try cell +loop drop ;
  ```

**run.fs.**
```forth
: s-array ( x t tu prec -- ) drop ty-arg {: x et etu :} x [rt] tag-array object-of {: a :}
  ." #[" a [rt] array-get-size [rt] unbox 0 ?do i comma a i et etu s-element loop ." ]" ;
```

**array.fs (L6).** These are the locals that FORTH_STYLE allows for Lean's 6-argument `copy_slice`.
```forth
: slice-into ( addr u dest doff exact -- r ) {: addr u dest doff exact :}
  dest doff dest-off {: off :} off u + over sarray-size max exact grown
  addr u rot off slice-move ;
```

**object.fs and array.fs.** This removes 7 return-stack operations.
```forth
: err-type ( addr u -- ) stderr write-file throw ;
: internal-panic ( addr u -- )
  s" INTERNAL PANIC: " err-type err-type s\" \n" err-type rt-internal-panic throw ;
: panic-line ( addr u -- ) err-type s\" \n" err-type ;   \ array.fs:44
```

**words.fs, with decls.fs's `named-in` moved into lib/module.fs.** decls.fs then uses the library copy.
```forth
\ lib/module.fs: define c-addr u in wid by xt; evaluate text with wid current.
: named-in ( c-addr u wid xt -- )
  get-current >r swap set-current -rot nextname execute r> set-current ;
: evaluate-in ( c-addr u wid -- ) get-current >r set-current evaluate r> set-current ;
\ words.fs
: inline-entry ( entry -- ) dup inline-body rot macro-name inline-text
  lf-rt-inline order+ lf-rt-inline evaluate-in order- ;
: rt-form ( x "name" -- )
  parse-name 2dup lf-rt search-wordlist if drop rt-form-late throw then
  lf-rt-forms ['] constant named-in ;
```
`nextname` is Gforth's; it is already used in decls.fs, and lib/module.fs is the place to isolate it.

## 4. Duplicates
- The brief's `sarray-span`/`sarray-bytes`/`sarray-text` group: H3, with the one shared word.
- Two copies the tool does not see: H2 (`mix-hash`) and H3 (`in-array?`).
- The repeated phrases `stderr >r .. r> write-file throw` and `get-current >r .. set-current`: section 3.
- `check-duplicates.py` lists no new group.

## 5. Probes on the real runtime, compared with pinned Lean

Seed: `--file` of scratch probe/Probe.lean (self-contained; see L5). gforth-fast.

| Probe | Pinned Lean | LeanForth run |
|---|---|---|
| `refProbe 50`: ST refs, `runST`, two refs, `modify` in a loop | 50040425 | 50040425, exit 0 |
| `strProbe 3`: "aé€😀"×3, length, drop and take, toUpper (ASCII only), utf8ByteSize, splitOn "€", "ÀÉ".toLower | "12 😀aé€ Aé€😀Aé€😀Aé€😀 30 4 ÀÉ" | same, exit 0 |
| `bigProbe 200`: 2^n, 3^(n/2), 7^n, division and mod by 10^40+7, gcd, truncated subtraction, log2 | 1606938044258990275545848745042769240220337563277865326214562 | same, exit 0 |
| `arrProbe 5`: a shared `a` kept while `set!`, `modify`, push, pop and swapIfInBounds copy | "[0, 1, 2] [99, 1, 2] [99, 101, 2] [2, 101, 99] 5 5" | same, exit 0 |
| `closProbe 9`: `pickOp b x y` over-applied (arity 1 returns a closure), paps of add3 folded and mapped | 2629 | 2629, exit 0 |
| (H1) `useK 5`: a constant whose initialisation fails | 47 | **5, exit 0** |

## Forth style: metrics
`forth-metrics.py --words 10` on 22 files (src/rt/*.fs, src/il/*.fs, src/lib/bounds.fs):
- 1,206 words: 996 of 1-2 lines (82%) and 210 of 3-5; none over 5 lines; every word has a stack comment.
- Globals 41 (CREATE 20, RT-NEEDS 7, XT-TABLE: 7, 2VARIABLE 5, VARIABLE 2), 1 context member
  (CONTEXT-RECORD:), 155 constants and 42 locals words.
- 154 deep shuffles, 424 return-stack operations, no line over 90 characters.

Other style observations:
- No emulated locals other than `internal-panic`'s stderr.
- No raw field offsets: heap.fs uses `begin-structure`, and heap-field compiles the context offset as a
  literal.
- No status codes used as flags.
- The THROW ranges are -4301..-4311 (rt) and -4410..-4412 (il).

## Reuse (step 3a)

What I searched:
- lib/hash64.fs, array.fs and string.fs for every externs.fs word.
- `grep` across src/ for `mix-hash`, the murmur constant, `stderr write-file`, `get-current >r`,
  `sarray-cptr`, the index tests and exchange.
- check-duplicates (passes, but misses H2 and H3).
- I did not run check-lib-callers.

Results: H2, H3, and the two repeated phrases of section 3.

## Re-entrancy (step 4a)
- New state is in the heap record, except externs.fs `initializing` (L1, a process flag as in Lean).
- Compiled-image writes after the seal: M1.
- The load-time generator cells are not sealed (unchanged since P1).

## Uncertainties and gaps
- I did not run any suite, Gforth 0.7.3, or a probe on Std's or Lean's seed.
- I did not count exports with a void parameter that is not trailing (L4), and did not read SEED.md in
  full.
- The 0.75 s load of Init's seed was not examined.
- This AI review does not replace the owner's required review.

Scratch (under tr-s1-recheck/, the reviewer's scratch folder, not kept):
- copy/: the scratch copy.
- mut.sh, mut-*.log: the planted reverts.
- probe/Probe.lean, probe/probe.seed, probe/K.lean, probe/k.seed: the probes.
- perword.py: the per-word ratchet comparison.
