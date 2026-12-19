# Forth review: translation route part P2 (branch tr-p2)

Range reviewed: 74c06ed6..06f96078 (9 commits, worktree agent-a65431e3395f3010c, head 06f96078).
Findings: High 1 (H1), Medium 5 (M1-M5), Low 9 (L1-L7, L9, and R1, the reuse finding, which blocks by rule; L8 only sums up section 5). Verdict: **changes requested.** Fix H1, M1 and M2
and the reuse finding R1 before the merge. Record M3, the re-entrancy decision, in the design. Add the
tests of M4 and L4. The rest can become plan rows.

Scope: src/il/{il,decls,frame,seed-read,emit,load,run}.fs, src/lib/fields.fs, src/il/RUNTIME_WORDS.md,
docs/development/SEED.md, docs/user/RUN.md, tests/il/, tests/mutants/faults.d/il.toml. This code is untrusted:
it never accepts a proof, so no finding touches the theorem trust boundary.

What the brief gets wrong about its reference: pinned Lean 4.35.0 has no `Lean/Compiler/IR/EmitC.lean`.
The C emitter is `src/Lean/Compiler/LCNF/EmitC.lean`, which runs on impure LCNF. `IR/ToIR.lean` lowers that LCNF to the IR
the seed holds, and `src/library/ir_interpreter.cpp` runs that IR. I read emit.fs against LCNF/EmitC.lean
(lines 560-905), IR/Basic.lean, ToIR.lean, ExplicitRC.lean, ir_interpreter.cpp and lean.h. They were taken from the
pinned source archive into scratch. SEED.md already names LCNF/EmitC.lean correctly.

## 1. Differences from pinned Lean (probes first)

Probes: two scratch Lean files with 25 functions, dumped with `lean --run scripts/dump_ir.lean OUT --file F`.
They were run with the branch's `bin/leanforth run` (gforth-fast, stub runtime) and compared with `lean F` `#eval` output.
The functions cover:
- big Nat literals at 2^63 and 2^64-1;
- a UInt64 literal 2^64-1 that wraps;
- a `partial` tail call that swaps its parameters (gcd), and a tail loop that swaps them;
- a scalar enum case on a `@[noinline]` constructor function;
- join points (`classify`);
- `List.map` closures, and a partial application taken in two steps;
- a closure applied to 17 arguments (apply-m);
- mutual recursion through Q records;
- a 3-constructor type passed through reuse with a constructor change;
- a structure with UInt8/UInt32/Nat fields;
- a UTF-8 String literal, and a Char literal;
- an Option do-block;
- a StateT loop;
- a function that returns a closure, applied to more arguments than its arity.

**Every probe that ran printed the same as pinned Lean** (19 cases):
- false, false, 4, 6, 2, 20, 12, 5;
- [11, 12, 13], 47, 10, 330, some 12, none;
- false, 253, 243, 45, 17.

The rest stopped on stub gaps, not emitter faults: `uint8-to-nat`, `uint8-dec-eq`, `array-fswap`, `int-mul`,
`string-utf8-at-end`, and the stub's lack of big Nat (`cstr-to-nat` THROWs -4330).

I checked the 2^63 literal by hand: `lit` keeps a value in a cell only below 2^63 (`digits>u` stops at max-n), so
`num,` never boxes past max-n. A UInt64 literal past 2^63 goes through `decimal>u` and is right.
So no probe showed a difference. The differences below come from reading the code and cannot show on the stub.

### H1 (High). An extern call passes its `void` arguments; EmitC leaves them out. Each such call will leave one extra cell on the stack once P1's runtime exists.
- Where: src/il/emit.fs:416-418 (`erased-mask` tests `ty-erased` only), used by `kept-args,` at 278-279.
- Lean: LCNF/EmitC.lean:644-646 filters `p.type.isVoid || p.type.isErased` for a `standard` extern.
- Scale: in 4.35.0 the IO and ST world token is `void`. Init's seed has 73 externs with a void parameter, for example
  `E ST.Prim.Ref.get tobj 4 ... erased ... erased ... tobj ... void ... lean_st_ref_get`.
- The C call is `lean_st_ref_get(r)`; lean.h:3230 declares it `lean_st_ref_get(b_lean_obj_arg)`.
- The emitted Forth pushes `r` and the world, then calls `st-ref-get`. A P1 word with C's stack effect
  ( b:r -- x ) leaves the world under the result.
- Impact: this breaks every ST and IO extern, including the `IO.mkRef` calls of Lean's 5,005 init facts, as soon as P1's words
  replace the not-yet stubs.
- Fix: `dup i triple param-ty @ dup ty-erased = swap ty-void = or if`. Add a test with a void-parameter extern and its own
  fault, and update RUNTIME_WORDS.md:51-52 ("erased" becomes "erased or void").

### M1 (Medium). `isShared` compiles `is-shared`, but under the naming rule that name means `lean_is_shared`, which behaves differently.
- Where: emit.fs:311; RUNTIME_WORDS.md:44.
- EmitC.lean:693-695 emits `!lean_is_exclusive(x)`. lean.h:771 `lean_is_shared` returns rc > 1 for a
  single-threaded object and **false** for persistent and multi-threaded objects, where `!lean_is_exclusive` is **true**.
- Why it matters: load.fs:76-78 marks every constant persistent. A P1 written by the rule would therefore report a constant's object as
  not shared, and the reuse that follows would overwrite that constant in place.
- The stub (tests/il/stub-rt.fs:59) is right, so no test can show it.
- Fix: compile `is-exclusive` and then `1 xor`, adding `xor` to the compiled-word list and to emit-words.py. Or name the word
  `not-exclusive`. Do not leave it as a name that the rule maps to another C function.

### M2 (Medium, malformed seed fails open). Arities are never checked: a jump, a call or a pap with the wrong number of arguments compiles and runs with an unbalanced stack.
- Where: emit.fs:373-375 (`jmp,`), 325-326 (`params!` stores |xs|, and the arguments pushed are |ys|), and 280-283 (`fap,`).
- `fap,` pushes |ys| for a callee of `info-arity` parameters; `pap,` at 286-289 allows nfixed >= arity.
- EmitC.lean:897-898 throws "invalid jump"; the C compiler catches the others.
- Reproduction (scratch bad/jmp.seed):
  `F f tobj 1 1 0 tobj / J 2 1 3 0 tobj / R 3 / G 2 2 1 1`. `bin/leanforth run --seed jmp.seed f 3` prints 3 and exits 0.
- bad/papfull.seed (a pap with every argument) compiles, and run prints "a Nat beyond a cell" (exit 2).
- Fix: in `jmp,` and `fap,`, test `ys items` against the parameter count or `info-arity` and refuse with
  `why-other emit-fail`. Check `pap` the same way, refusing `ys items >= arity`. Add three refusal tests to tests/il/il.fs.

### M3 (Medium, malformed seed). Variable and join-point indexes are unbounded; `em-size cells` wraps and the maps are written out of bounds.
- Where: seed-read.fs:66 (`num`, no bound), emit.fs:148 (`bigger`), 157 (`slot-cell`), 182 (`map`).
- Mechanism: with a variable 2^61, em-size is 2^61+1 and `map` allots (2^61+1)*8 mod 2^64 = 8 bytes. The `in-range` check
  then admits every index, and `slot-cell` writes up to 8*index bytes past the map. That lands in the arena or the heap, or
  becomes a -9 that is caught as "malformed body".
- Reproduction (scratch bad/hugevar.seed): `V 2305843009213693952 tobj num 5 / V 10000000 tobj num 6 / R 10000000`.
  It compiles, and `run g 3` prints 6 with exit 0, after a write 80 MB past an 8-byte map.
- Fix: read indexes with `amount` (below seed-count-limit) at seed-read.fs:116, 153, 155, 157-165, 177, 180 and in `arg`
  (92). Or refuse in `bigger` when n >= seed-count-limit. Add a test.

### M4 (Medium, re-entrancy, step 4a). The compiled program is module-level mutable state that a run writes, and nothing seals it.
The globals and their writers:
- decls.fs:53-55: `lean-code`, `lean-decls` and `lf-rt-missing` are word lists that `emit-decl` and `rt-need` add to during `run`.
- Each `/lean-info` record is written at load: kind, xt, `info-declared`, init facts.
- The not-yet use counters (decls.fs:120) are written while bodies compile.
- Constants' cells are written by load.fs's `init-constant` at each module end.

decls.fs's header says "one task loads at a time", but nothing enforces it. A second `load-new` in the same process shares
everything, and `declared-before?` refuses its declarations.
- Why I do not count it as blocking: compiled code is a process image by nature, as Lean's own is.
- Still required: record the decision in TRANSLATION_ROUTE.md (one compiled image per process, loaded before any run, read-only
  afterwards). Add a seal, `lean-code-seal`, after which `emit-decl` and `emit-forward` refuse. Then parallel runs can rely on it.
- Constant cells are written only by the loader.

### M5 (Medium, test gap: state and rollback). No test reaches the shared path of reset/reuse.
- Planted fault `reset-shared-reuses`: emit.fs:254 yields `x` instead of `box 0` when the object is not exclusive, so the reuse
  overwrites a shared object.
- It **survived** tests/il/il.fs, tests/il/run-cli.fs and run-fixtures.py, where 43 fixtures agree.
- Add a fixture that keeps the old value alive and reads both, for example
  `def keepBoth (xs : List Nat) : List Nat × List Nat := let t := xs.foldl Tree.insert .leaf; ((t.insert 0).toList, t.toList)`.
  Add the fault to il.toml as well.

### Low
- **L1. The `persistent` flag of inc and dec is ignored** (emit.fs:347-352).
  - EmitC.lean:789-793 emits nothing when it is set: `fap c []`, all global constants, ExplicitRC.lean:287.
  - Behaviour is the same only because load.fs marks constants persistent, and a runtime's inc and dec do nothing at rc 0.
  - Fix, for speed and fidelity: `dup node-persistent @ if nip node-next @ exit then` at the top of `inc,` and `dec,`.
- **L2. `del` compiles `free-object` (lean_free_object), where EmitC.lean:820 and ir_interpreter.cpp:754 use
  `lean_del_object`.** That version skips scalars (lean.h:591). Use `del-object` (the naming rule) and give the stub a
  scalar check.
- **L3. `erased-mask` / `kept-args,` index the mask with `1 i lshift` for any i** (emit.fs:279).
  - A shift of 64 or more is ambiguous in Forth-2012; on x86-64 Gforth parameter 64 tests bit 0.
  - The comment's claim that "a parameter past 63 is passed" is false.
  - Fix: `i 64 < if skip i ty-bit and 0= else true then`.
- **L4. The 16-argument boundary (closureMaxArgs) is not pinned.** Fault `apply-m-at-16` (`16 >` changed to `15 >`) survived
  every test. Add an `ap` of exactly 16 and of 17 arguments to il.fs that checks the word compiled.
- **L5. The header's Lean version and githash are read but never compared** (seed-read.fs:225-226), so a seed of another Lean
  loads silently. Also, `run` does not check the data-stack depth after the call (run.fs), which would have caught M2.
  Fix: compare the depth before and after `execute`, and report status 5 on a difference.
- **L6. fields.fs:20-22 says field-number reads "at most a cell's worth", but `digits>u` stops at max-n (2^63-1).** Correct
  the comment and FORTH_LIBRARY.md's row.
- **L7. Fault `box-u64-plain` (UInt64 dropped from own-boxes, emit.fs:234) is caught only by a segfault** (exit 139) of
  il.fs. Add a test that checks a UInt64 box at or above 2^63 by value.
- **L8. Planted faults: 3 of my 5 were caught.** Results are in section 5; L4 and M5 come from the two that survived.
- **L9. Gaps in SEED.md** (section 4).

## 2. Malformed seeds (my own, scratch tr-p2-review/bad/)

| Seed | Result |
| --- | --- |
| A call of an undeclared extern (`fap Nat.add`) | refused, "a call of a name with no usable declaration", exit 5 |
| `R 5`, an unbound variable | refused, "a malformed body", exit 5 |
| A struct type nested 200,000 deep in one line | read and dropped. `ty` recurses with no depth limit, but `run`'s 16M return stack held it; at Gforth's default it would be a -3/-5 THROW rather than a named outcome. Bound it with the same `deeper`. |
| A variable declared twice | accepted, the last store wins; harmless |
| jmp with the wrong arity, an index of 2^61, pap with every argument | **fail open**: M2 and M3 |

The implementer's own refusal tests (end count, depth, a name declared twice, bad escape, version) are in il.fs, and their faults
are in il.toml.

## 3. Forth style

Metrics, `python3 scripts/forth-metrics.py --words 10` on the eight files:
- 391 words: 300 of 1-2 lines and 91 of 3-5; none longer than 5 lines;
- every word has a stack comment;
- 20 globals (CREATE 9, RT-NEEDS 4, XT-TABLE: 7), 95 constants;
- 51 locals words, 32 of them in emit.fs;
- 18 deep shuffles and 137 return-stack operations;
- no line over 90 characters;
- longest words: note-size, prepare, abandon, emit-decl, option and run-cli, at 5 lines each.

The dispatch tables are real tables, each written once at load and indexed by kind or letter: expr-emitters,
stmt-emitters, expr-readers, stmt-readers, record-readers, parsers and showers. The 9 CREATE tables are read-only name
tables, so the raised baseline is justified. Factoring is generally good: the per-form emitter words are one or two lines,
and the arena and THROW-carried outcome is a clear design.

- **S1. Locals where nothing is compiled that touches the control-flow stack.** The file's own justification (emit.fs:35-38) covers
  only words that compile control words. The locals in `walk-alts`, `self-call?`, `typed-rt,`, `sets,`, `kept-args,`, `ap,`,
  `box,`, `unbox,`, `num,` and `cf-find` are not needed. For example:

  ```forth
  : ap, ( em e ty -- ) drop 2dup expr-x @ var, 2dup expr-ys @ args, expr-ys @ items apply, ;
  : box, ( em e ty -- ) drop 2dup expr-x @ var, expr-ty @ dup boxed-own?
    if >r s" box-" r> typed-rt, else 2drop s" box" rt, then ;
  : unbox, ( em e ty -- ) rot swap 2dup expr-x @ var, drop
    dup boxed-own? if >r s" unbox-" r> typed-rt, else drop s" unbox" rt, then ;
  ```

  (`unbox,` keeps em and ty in the order `typed-rt,` takes.)
- **S2. The `rt-used` table (emit.fs:110-131) lists by hand names that `typed-rt,` and `apply,` generate.** A new scalar type has to
  be added in two places. Generate it instead:

  ```forth
  : rt-typed-need ( c-addr u -- ) ty-suffixes begin dup c@ while 2 pick 2 pick ... rt-need counted-next repeat ;
  ```

  Or, more simply, put `apply-` and `ctor-get-`/`ctor-set-`/`box-`/`unbox-` × ty-suffixes in a loop in `rt-need-all`.
- **S3. `same-text?` (emit.fs:163) is a general operation: the equality of two cell-counted texts.** It belongs in
  src/lib/bounds.fs beside `cell-count` (see R1).
- **S4. The `IF` chains on kind in `walk-in`, `note-size` and `note-node`** (two cases each, then a default) are acceptable at
  two cases. If a third kind is added, use a table.

## 4. SEED.md: can a developer follow it for a new Lean without the author?

Mostly yes: the numbered steps, the commands, the sizes, the checksums, the determinism check and the dependency table are
there. Missing:
- (a) What to do when scripts/dump_ir.lean itself does not compile on the new Lean. It uses internal APIs
  (`declMapExt.getModuleIREntries`, `getModuleEntries`, the extern and init attribute data) that change between versions.
  Name them and the Lean files that define them.
- (b) seed_compare.py diffs IR/Basic.lean and lean.h names but not `LCNF/EmitC.lean`, `IR/ToIR.lean` (what the IR keeps,
  such as `persistent` and the dropped `objs?` of dec), `ExplicitRC.lean` or `ir_interpreter.cpp`.
  - Add at least a hash-and-diff of EmitC.lean and ToIR.lean, or a `git diff OLD NEW -- <files>` command.
  - Step 5 says to "read its diff" but not how to get it from the two source archives.
- (c) A name diff cannot catch a change in what a lean.h function does (M1 is exactly that). Say that the semantics of each word in
  RUNTIME_WORDS.md must be re-read against lean.h.
- (d) Keep the old seeds: `--seed OLD NEW` needs them, but step 3 overwrites `.claude/work/seed/`. Use a folder per version.
- (e) The EmitC rules emit.fs depends on are not listed: void and erased filtering, persistent, apply arity 16, the literal cut-over,
  ensureHasDefault. A version check needs that list.
- (f) Struct and union types are refused by the emitter, so a new version that uses them needs work. Say how to detect it: count
  `struct`/`union` in the new seed.
- (g) The fixtures step needs `make test-il test-il-run-e2e` named as the pass criterion.

## 5. Planted faults of my own (scratch copy of 06f96078, emit.fs only)

| Fault | il.fs | run-cli.fs | run-fixtures.py (43 runs) |
| --- | --- | --- | --- |
| reset-shared-reuses (shared reset yields x) | pass | pass | pass: **survived** (M5) |
| reuse-no-retag (updtHeader ignored) | fail | pass | pass |
| sset-offset-bytes (no `cells` on n) | fail | pass | pass |
| box-u64-plain (UInt64 boxed by `box`) | crash 139 | pass | pass |
| apply-m-at-16 (apply-m used from 16 arguments) | pass | pass | pass: **survived** (L4; equivalent on the stub) |

The implementer's 14 faults in il.toml cover fields.fs, the end count, the depth limit, rt-name, literal boxing, erased arguments,
the order of parameter stores, the case guard, IO errors, run's printing, a name declared twice and Option parsing. They do not
cover reset/reuse, persistent, void arguments, arities or the apply boundary.

## 6. RUNTIME_WORDS.md against the naming rule

| Name | Problem |
| --- | --- |
| `is-shared` | documented as `!lean_is_exclusive`, but the rule maps the name to `lean_is_shared`, which behaves differently (M1) |
| `free-object` | EmitC uses `lean_del_object`, so the rule gives `del-object` (L2) |
| `scalar?` | `lean_is_scalar` would give `is-scalar`. The rt.fs exception allows it, but the table should say so beside the word |
| `box` / `unbox` / `obj-tag` / `inc` / `dec` | match the rule or rt.fs |
| `cstr-to-nat` | named by the rule but takes ( c-addr u ), not a NUL-terminated string |
| `alloc-closure` | takes an xt, not a C function pointer. Both are fine, but say so |
| `box-float` / `unbox-float` | ( u -- o ): the float representation (bits in a cell, or the FP stack) is not stated, and P1 needs it |
| externs | `rt-name` truncates C names at 255 bytes (decls.fs:105), so two long names could map to one word. Refuse instead of truncating |

## 7. Reuse (step 3a)

What was searched:
- LIBRARY_WORDS.md and FORTH_LIBRARY.md (fields.fs's row and profile are present);
- `grep -rn` across src/ for text equality (`cell-count ... compare`, `text=`), field splitting (`byte-scan`, `field-next`),
  `counted-index` and `counted-nth`, and decimal reading (`digits>u`);
- `python3 scripts/check-duplicates.py` exits 0. The il words appear only in accepted false-positive shape groups, and their
  records do not list three new members: `emit-free` / `il-arena-free`, `rt-needs`, `load-inits`. Add them to the records;
- `python3 scripts/check-lib-callers.py`: every lib file has a caller; fields.fs's are seed-read.fs, load.fs and run.fs.

Results:
- The reader builds on lib/bytes.fs's line reader, xt-table.fs, counted tables, decimal.fs and bounds.fs's `cell-counted,`;
  it is not a new copy of the JSON or export readers.
- **R1 (blocking by rule, small):** `same-text?` (emit.fs:163) is cell-counted text equality buried in a module. Add
  `cell-counted= ( text1 text2 -- flag )` to src/lib/bounds.fs beside `cell-count`, with a test and a fault. ndjson.fs:914's
  `text=` has a different shape (a 2@ pair against c-addr u) and is not a copy.
- run.fs's comma splitter at depth 0 is specific to Lean's value syntax and stays where it is.

## 8. Portability

These Gforth dependencies are isolated:
- frame.fs uses the locals-stack primitives, with branches for 1.0 and 0.7.3 and an abort elsewhere;
- decls.fs uses `table`, `nextname` and `latestxt`;
- emit.fs uses `noname` and `clear-litstack` (the latter guarded).

`cs-roll`, `cs-pick`, `ahead`, `traverse-wordlist` and `name>interpret` are Forth-2012 Tools extension words. Only Gforth 1.0.0
(gforth-fast) was exercised. I did not run 0.7.3.

## Commands run

- Pinned Lean 4.35.0, by its absolute toolchain path:
  - `lean Eval.lean` and `lean Eval2.lean` for the expected output;
  - `lean --run scripts/dump_ir.lean OUT --file Probe.lean` and the same for Probe2.lean (in the worktree directory, writing
    to scratch only).
- `bin/leanforth run --seed ... NAME ARGS` with GFORTH=gforth-fast, for 25 probes and 10 malformed seeds.
- In a scratch `git archive` copy, 5 planted faults, each run against `tests/il/il.fs` and `tests/il/run-cli.fs` (through
  scripts/with-scratch.sh) and `python3 tests/il/run-fixtures.py`.
- forth-metrics, check-duplicates and check-lib-callers.

Not run: make test-il on the clean head, which the implementer recorded; Gforth 0.7.3; any pinned-Lean comparison suite; any
probe with a real runtime (P1 has not landed, so H1, M1 and L1 are inferred from reading the code).

This AI review does not replace the owner's required review.
