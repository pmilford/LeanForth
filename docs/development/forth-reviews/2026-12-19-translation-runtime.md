# Forth review: part P1 of the translation route, the runtime (branch tr-p1b)

Commit range reviewed: `74c06ed6..4f2c1665` (HEAD 4f2c1665b816b78531895d13d09c0ac5add51c11), worktree
`.claude/worktrees/agent-afb97ea22730cf631`, read-only. Reviewer: Forth reviewer (AI), 2026-12-19.

Findings: 4 high (blocking), 5 medium, 5 low (14 in all). Fidelity differences from pinned Lean: none found.

Verdict: not ready to merge. Two checks fail or block: `scripts/check-duplicates.py` fails (H1), and the
new hash library leaves an existing copy in place (H2). The runtime-state rule (H3) needs the owner's
decision or the state record below. Two of my planted faults survive (H4). The semantics are very close
to lean.h: 2,174 new edge rows agree with pinned Lean bit for bit, and the memory probes show no leak and
no use after free.

## What I ran (my own probes; I did not repeat the implementers' recorded runs)

- `python3 scripts/forth-metrics.py --words 10 src/rt/*.fs src/lib/hash64.fs`: summary in the style section.
- My own Lean script (`scratchpad/tr-p1-review/edge.py`) made 2,204 rows with pinned Lean 4.35.0
  (`lean --run`, 4 s). 2,174 of them are not in `tests/rt/lean-values.txt`. I replayed them through a copy
  of `tests/rt/lean-values.fs` on gforth, with 9 extra row kinds (`edge-kinds.fs`): **2174 replayed,
  0 differ**. A control file of 2 rows with wrong results was reported correctly (2 differ). The rows cover:
  - Nat at 0, 1, 2^62-1, 2^63-2, 2^64-2, 2^65 and 2^128-1, in every pair for add, sub, mul, div and mod,
    plus land, lor, xor and gcd.
  - shiftl and shiftr by 0..129, 2^32-1, 2^32 and 2^64 (Lean's "zero, else panic" path); 0 <<< 2^40.
  - pow with 0^(2^32), 1^(2^64), 0^(2^64), 2^63 and 2^64; log2 at the boundaries.
  - Int at ±2^31, ±2^31-1, ±2^63, 2^64 and -(2^64)-3, in every pair for tdiv, tmod, ediv and emod
    (zero and negative divisors), plus add, sub, mul, the comparisons, neg, natAbs, toNat, ofNat and negSucc.
  - Every fixed width: of-nat (to 2^100+7), of-int (±2^100), to-nat and to-int. The cross-width
    conversions u64<->u8, u16<->u32, i8<->i64, i16<->i32 and i64->isize. Signed div, mod, shifts, mul and
    lt at MIN, -1 and shift counts of width, width+1 and 2·width-1.
  - "aé€😀" at byte positions 0..13, 2^63-1, 2^63 and 2^64, for utf8-get, next, prev, at-end and
    is-valid-pos, for set with 'Z', 'é' and '😀', and for extract on 110 (b, e) pairs.
  - String.hash for lengths 0..17.
- Memory probe (`mem.fs`, gforth-fast). Arrays (shared uset, pop, swap, shared push), strings (shared
  self-append, push, set on the ASCII and multi-byte paths, extract), closures (under- and
  over-application, shared and exclusive, exact), big Nat and Int, refs, thunks and byte arrays, run
  together in a loop:
  - `page-next` was the same after a warm-up and after each of 5 rounds of 20,000 iterations, so no small
    object leaks.
  - In the checking variant (`: lf-rt-check ;` first), 2,000 rounds ran with no THROW and depth 0.
  - Freeing a 10^6-cell list and then a second one took 0 new pages.
  - The exclusivity probes are all right. A shared uset, append, ASCII set and byte set leave the original
    unchanged. An exclusive ASCII set returns the same object. A persistent object has count 0 after two
    decs.
- Planted faults: 6 of my own in a scratch copy (`mut/plant.py`), against the 13 `test-rt` files.
- Compile cost of inline forms: 20,000 definitions with 3 inline forms each took 431 ms (about 7 µs per
  inline use). The default Gforth dictionary overflowed 7,851 definitions further on: emitted code at
  Mathlib scale will need `gforth -m`.
- `python3 scripts/check-duplicates.py` (exit 1) and `python3 scripts/check-lib-callers.py` (passes).

## High (block the merge)

**H1. `scripts/check-duplicates.py` fails on the branch: 10 new duplicate groups and 2 groups with members
their record does not list.** To reproduce: `python3 scripts/check-duplicates.py; echo $?` gives 1. The
groups and their fixes:
- `nat-try`/`int-try` (nat.fs:87/188) and `big-binary`/`int-binary` (nat.fs:89/189): one word taking the
  converter, `: arena-binary ( x y op >num -- z )`, the retry loop written once.
- `exchange` (array.fs:62) is a copy of `src/lib/bignum.fs:827 exchange`. Make it a public library word
  (bignum's or a small cells library) and use it.
- `index?`/`sarray-index?` (array.fs:70/140): `: boxed-below? ( a i size -- a i flag ) over scalar? if
  over unbox u> else drop false then ;` with `dup array-size` and `dup sarray-size` at the callers.
- `kind-byte-size`/`other-fields` (object.fs:210/240): `: by-kind ( o table -- ... ) over ptr-tag
  tag-promise - cells + @ execute ;`.
- `dec-fields`/`dec-fields?`/`inc-cells` (object.fs:228/229/263), `sarray-ensure-exclusive`/
  `string-ensure-exclusive` (array.fs:148, string.fs:87): `: ensure-exclusive ( o copy-xt -- r ) over
  is-exclusive if drop exit then execute ;`.
- `box-uint64`/`box-usize` (ctor.fs:77/79): one is an alias of the other.
- `from-unsigned`/`from-signed` (fixed.fs:109/110).
- The unlisted members `macro-length` (words.fs:81), `macro-arity` (words.fs:109) and `ck-value`
  (object.fs:92). Each is either a coincidence of shape to record in the baseline with a reason, or shared.

Fix: use `--plan`/`--extract` per group, or record each true coincidence in the baseline.

**H2. Reuse: `src/lib/hash64.fs` is a copy of code that already exists in the front end, and the old copy is
not replaced.** `src/front/std-hashmap.fs:58-59` defines `lhm-m` (0xc6a4a7935bd1e995) and `: lean-mix-hash
( h k -- h' ) lhm-m * dup 47 rshift xor lhm-m xor xor lhm-m * ;`. That is word for word hash64's
`murmur-m` and `mix-hash`. AGENTS.md says that when a library lands, every existing copy is replaced in the
same branch. Fix: `require ../lib/hash64.fs` in std-hashmap.fs, delete `lhm-m` and `lean-mix-hash`, and
call `mix-hash`. std-hashmap carries `lhm-64?`: check that it is never meant to load on 32-bit, because
hash64 refuses to load there. Everything else I searched has no other murmur, mixHash or String.hash.

**H3. Re-entrancy: new module-level state written at run time (FORTH_REVIEWER step 4a).** None of it is
sealed. All of it is written by ordinary runtime calls, so two tasks cannot share the runtime. This is
exactly what blocks part P6's per-task heaps:
- object.fs: `classes` (152; the free lists and bump pointers), `page-next`, `page-limit` and `heartbeat`
  (157-159), and `marking` (274; the mark-persistent stack).
- nat.fs: `arena`, `arena-mem` and `arena-bytes` (41-43). They hold every big operation's scratch, and
  the text `nat>decimal` returns.
- closure.fs: `frame` (41; the apply argument buffer).
- float.fs: `float-cell` (30; every Float op moves bits through it).
- io.fs: `line-byte` (189) and `streams` (234).

Process-wide switches that Lean also keeps as globals are acceptable: `panic-messages` (array.fs:42) and
`exit-on-panic` (io.fs:79). Load-time tables are not findings: `kind-sizes`, `kind-fields`, `lead-sizes`,
`errno-rows`, `open-modes`, the classes and `macros`/`gen-*`/`from`/`kind`. The `apply-rest` and
`stream-of-handle` defers are fine if they are set only at load, but no seal enforces that.

Fix (small, and better now than in P6): one `begin-structure rt-heap` record with these fields, and one
pointer to the current heap (`rt-heap@`; under P6 a Gforth `user` cell or a context member). Every word
that touches the state reads it through that pointer; no inline form touches state directly today, so
emitted code does not change. At least cite the P6 plan row and the owner's decision. Under the 2026-11-18
rule this is not a note.

**H4. Two of my six planted faults survive every `test-rt` file. Both are silent memory corruption.**
- F1, object.fs:226 `dec-child`. Replacing `if tuck link! else drop then` with `drop tuck link!` puts a
  persistent (count 0) child on the free worklist. Probe: `s" lit" persistent-string constant L  0 1 0
  alloc-ctor dup 0 L ctor-set dec`. The unmutated runtime gives L count 0 and tag 249. The mutant gives
  count 7 and tag 0: a string literal laid down in the dictionary is freed and its header overwritten.
- F2, array.fs:92 `shared-grow?`. Replacing `2* 1+ u<` with `2* u<` changes Lean's `cap < 2*size+1` at
  cap = 2·size. Probe: `mk-empty-array dup dup inc 1 box array-push`. The unmutated runtime gives
  capacity 2. The mutant gives capacity 0 and size 1: the element is written past the object, and the
  checking variant does not see it either (M1).

Caught: F3 (prev past the end returns i) by string.fs and lean-values.fs; F4 (apply-1 of a scalar f leaks
its argument) by closure.fs; F5 (`int-low-bits` drops the sign of a big Int) by fixed.fs; F6 (the ASCII
set path ignores whether c is ASCII) by string.fs and lean-values.fs.

Fix: a test per fault, and both as faults in `faults.d/rt.toml`:
- `T{ L rc@ L ptr-tag -> 0 249 }T` after a freed parent.
- `T{ mk-empty-array dup dup inc 1 box array-push dup array-capacity swap array-size -> 2 1 }T`, plus the
  cap = 2·size case for a shared non-empty array.

## Medium

**M1. The checking variant checks reads and counts but never the room for a write.** `append`
(array.fs:96), `add-bytes`/`add-char` (string.fs:97/101) and `push-slot` (array.fs:157) write after the
size with no `?ck`, so a capacity bug (F2) corrupts the heap even in the checking variant, which the
RUNTIME.md text promises catches bounds faults. Fix: `?ck ck-room` in each, with `: ck-room ( a -- a ) dup
array-size over array-capacity u< 0= rt-bad-size and throw ;`, and the same for sarrays and strings.

**M2. Inline forms EVALUATE their body text in the search order of the place where they are used**
(words.fs:89 `inline-form,` `does> ... evaluate`). The claim that the two forms agree by construction holds
only when that order resolves the body's words as the reference did. A word list with its own `unbox`,
`and` or `both-small?` ahead of `lf-rt` silently changes the inline code. Fix: in the `does>` part, save
the order, set `lf-rt`, `lf-lib` and `forth-wordlist`, EVALUATE, then restore. Measure whether 7 µs per
use matters at P2's scale, and if it does, capture execution tokens at definition time.

**M3. The phrase `alloc-ctor tuck N rot ctor-set` is repeated 14 times** (ctor.fs:87-88; io.fs:93, 94, 121,
126, 128, 253, 266-267; math.fs:82, 88; string.fs:265). Name it:
```forth
: field! ( x o i -- o ) over >r rot ctor-set r> ;
: ctor-1 ( x tag -- o ) 1 0 alloc-ctor 0 field! ;
: ctor-2 ( x0 x1 tag -- o ) 2 0 alloc-ctor 1 field! 0 field! ;
: option-some ( x -- o ) 1 ctor-1 ;      : list-cons ( x tail -- l ) 1 ctor-2 ;
: io-result-mk-ok ( a -- r ) 0 ctor-1 ;  : io-result-mk-error ( e -- r ) 1 ctor-1 ;
: mk-io-user-error ( s -- e ) 18 ctor-1 ;  : pair ( a b -- p ) 0 ctor-2 ;
```
This also removes about 12 of io.fs's shuffles.

**M4. The committed fixture has no fixed-width to Nat or Int conversion rows and no cross-width rows.** Its
20 conversion rows are all float-to-*. Its fixed-width operations get 2-3 rows each. My rows show the
words are right, but nothing keeps them right. Fix: add the of-nat, of-int, to-nat, to-int, cross-width and
signed-edge parts of `edge.py` to `tests/rt/lean_values.py`.

**M5. The replaceable boundary is half there.** One `macro:` text defines both forms and `rt-macros` lists
them: good. But references are bound when their callers compile. Internal callers such as `nat-succ`,
which calls `nat-add`, and `mk-array`, which calls `inc-n`, and every inlined copy will not see a later
`code` replacement, and an entry has no way to say "now a code word: inline means `compile,`". Fix: a
replacement must load before the files that use the word (document this in RUNTIME.md). Give `macro:` a
`code-entry NAME` form that redefines the `lf-rt-inline` entry as a plain call.

## Low

- **L1. Words taking more than three items, or juggling them.**
  - `add-bytes` (string.fs:97, 4 inputs, `3 pick`/`2 pick`): take the object last, `( addr u n s -- s )`,
    and split off `: +length ( s n -- s ) over string-m-length +! ;`.
  - `set-char` (string.fs:212, 3 lines, 36 words, `r@` over 3 lines): build it from
    `prefix ( s n r -- r )`, `put-char` and `suffix`.
  - `clamp-length` and `new-size` (array.fs:193/196), `mk-name` (string.fs:264), `row,` (io.fs:135).
  - `nat-powmod` (math.fs:31-41: `4 pick` twice, `3 roll`): keep the modulus in a two-cell state, or
    use locals.
  - `byte-array-copy-slice` (array.fs:207): Lean's 6-argument interface is fine. Its body uses 8
    return-stack moves and `2swap` twice; Forth-2012 locals `{: src soff dest doff len exact :}` would be
    clearer, which FORTH_STYLE section 4 allows for such a word.
- **L2. `apply-2` .. `apply-16`** (closure.fs:108-122) are 15 per-case words. Generate them from one
  template with `gen`, as fixed.fs does.
- **L3. `rt-gen-long` (-4306, words.fs:125 `gen-at`) is never tested**: the fail class of the generator is
  missing. One test: a template longer than 512 characters.
- **L4. Endianness is assumed but neither checked nor documented.** Examples: `float32-put`
  (float.fs:36, `0 over ! dup sf! @`) and the scalar ctor fields. Refuse to load on a big-endian host
  next to the 64-bit check in object.fs:56.
- **L5. `mk-array` and `mk-empty-array-with-capacity` (array.fs:113/59) `unbox` a size that may be an
  mpz.** Lean panics "out of memory"; here ALLOCATE throws on a huge size. Use `nat-to-size-t`, which
  array.fs:38 already has.

## Lean fidelity notes (checked, no finding)

Header bits, tags and boxing match. The Int scalar holds the zero-extended 32-bit pattern, as
`lean_int_to_int` boxes `(unsigned)n`. inc, dec and is-exclusive match, including rc 0. The worklist link
keeps m_other and m_tag as `set_next` does. lean_mark_persistent matches.

The rest also matches:
- Heartbeats: one per small allocation (mimalloc.cpp:41); none for closures, arrays, strings or
  sarrays; the mpz object counts one and GMP's limbs none.
- Array push, pop, uset, swap, get and set, including the borrowed default of `lean_array_get` and
  `set_panic`'s dec of v. `copy_expand` gives (cap+1)·2; mk_array's inc_n(sz-1).
- sarray `ensure_capacity` (exact or 2·min) and `copy_slice`'s clamping.
- String push, append and `string_ensure_capacity` (cap+sz+extra, shared 2·(sz+extra)); every
  position function (next, prev, get, at-end, is-valid-pos, extract, set) and is_utf8_first_byte.
- lean_name_eq, MurmurHash64A and mixHash's `k ^= m`.
- Nat shiftl, shiftr and pow on huge exponents; fixed-width MIN/-1.
- apply: fix_args and the exclusive and shared exact paths.

## Reuse (step 3a)

I searched `docs/development/FORTH_LIBRARY.md` and `src/lib/` for every new general helper: exchange, the
index tests, ensure-exclusive, gcd (`cell-gcd` made public in bignum.fs: good, no other copy),
murmur/mix/FNV, the UTF-8 decoders (`utf8-length`, `utf8-decode`, `utf8-count` and `utf8-valid?` come from
lib/bytes.fs: good), decimal text (lib/decimal.fs: good), the slab stack (lib/slab.fs: good) and texts
tables (good). I also grepped all of `src/` by name and shape, and ran `check-duplicates.py` (fails: H1)
and `check-lib-callers.py` (passes: hash64 has callers in src/rt).
- Found: `src/front/std-hashmap.fs:58-59`, a copy of hash64 (H2).
- Found: `src/lib/bignum.fs:827 exchange`, copied as array.fs:62 (H1).
- No other branches in flight were named for comparison.
- hash64's profile in FORTH_LIBRARY.md has the method, genericity, cost and the 1e5-string measurement. It
  names src/rt as its caller; add std-hashmap once H2 is fixed.

## Re-entrancy (step 4a)

New globals and who writes them:
- At load time only (fine): the tables, generator buffers and defers listed in H3.
- At run time, by any runtime call: the allocator, the persistent marker, the big-number arena, the
  apply frame, the float transfer cell, the line byte and the stream cache (H3).

Within one task the runtime is re-entrant. No user word runs while the apply frame is live (exact-n
pushes everything before `execute`). Finalizers that call `dec` start their own worklist on the data
stack. The arena is reset per operation. One hazard remains: `nat>decimal` and `int>decimal` text is valid
only until the next Nat operation (documented).

## The search-order fix (item 4)

Sound. `rt-open` pushes `lf-rt` and `lf-rt-private` and saves the includer's compilation word list.
`rt-close` restores it and pops both. Every src/rt file brackets its definitions after its `require`s, so
nested loads never run inside a bracket. `tests/rt/order.fs` checks the three word lists are out of the
order and that `/string`, `floor` and `fabs` are Forth's. What it does not check: that the order's depth
and `get-current` after `require src/load/rt.fs` equal what they were before. Add `T{ get-current
order-depth -> saved }T`. A load that aborts half-way leaves the order dirty, but such a load has failed
anyway.

## Forth style

Metrics (`--words 10`, 12 files): 665 words.
- Length: 554 of one or two lines (83%), 111 of 3-5, none over 5; no word lacks a stack comment.
- 28 globals (2VARIABLE 4, CREATE 16, VARIABLE 8), 53 constants, 0 locals, 140 deep shuffles, 227
  return-stack operations, no long lines.
- Longest words, all 4 lines: byte-array-copy-slice, float-sat-s, unsigned-to, signed-to, nat-powmod,
  float-scaleb, float-to-string, dec-child, mark-one and set-char.
- The new-file limits are 0.15 shuffles and 0.5 return-stack operations per word; the project average
  outside src/rt is 0.11 and 0.40.

Verdict on each baseline raise the implementers ask for:

| File | Raise asked for | Verdict |
|---|---|---|
| string.fs | 26 shuffles / 93 words | Refactor `add-bytes`, `set-char`, `set-at` (`2 pick`/`3 pick` on the same three items: take `( s n c )` as `( c s n )`), `extract-end` and `string-utf8-extract` (`2>r 2r@ 2r>`: pass `( b e )` to one `extract-range` word). Accept the rest; about 16 shuffles should remain. |
| array.fs | 66 return-stack ops, 27 shuffles | Accept the return-stack ops: almost all are one-line `>r .. r>` brackets. Refactor `byte-array-copy-slice` and its helpers (L1), and `copy-bytes`' `3 pick` (move the object first). |
| io.fs | 35 shuffles / 112 words, 7 globals | M3's `ctor-1`/`ctor-2` removes about 12. Accept the 4 load-time tables and `exit-on-panic`; `line-byte` and `streams` go into the heap record (H3). |
| math.fs | 15 / 36 | Refactor `nat-powmod` and `pair` (M3). Accept `shift-out`/`round-even`: double-cell rounding needs `2swap`. |
| fixed.fs | 7 shuffles, 1 global | Accept; the global `from` is written only by the generator. Merge from-unsigned and from-signed (H1). |
| words.fs | 6 shuffles, 4 globals | Accept: load-time generator state. Consider a seal that aborts `macro:` after loading. |
| object.fs | 7 globals | Do not accept as module globals: they become the heap record (H3). |

Style findings, written out above:
- Repeated phrase (M3).
- Words of more than three items (L1).
- Per-case words that should be a table (L2).
- Duplicate shapes (H1).
- No emulated locals, no raw field offsets (every layout is `begin-structure`), no status-code translation
  words. The THROW codes are one range, -4301..-4311, and they are not used as flags.
- IF chains are short, and the kind dispatch already uses execution-token tables.

## Uncertainties and remaining gaps

- I compared semantics, not heartbeat counts: nothing yet reads heartbeats against Lean.
- I did not test the Float paths beyond the committed fixture, or io.fs's file errors and tasks.
- I did not measure ALLOCATE'd objects (over 4,096 bytes) in the leak probe: `page-next` sees only the
  size classes.
- No refusal sweep (`tests/support/meta-sweeps.fs`) covers ALLOCATE failing in `obtain`, `new-chunk` or the
  arena's `grow`, or `mark-push`'s "no room" abort.
- The runtime is untrusted (it cannot accept a proof), and nothing calls it yet. This AI review does not
  replace the project's human review.

Scratch files (in tr-p1-review/, the reviewer's scratch folder, not kept): edge.py, edge.lean,
edge.txt, edge-new.txt, edge-kinds.fs, replay.fs, mem.fs, memck.fs, probe12.fs, inl.fs, mut/ (the planted
faults, plant.py, run.sh).
