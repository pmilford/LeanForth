# The Lean runtime in Forth (`src/rt/`)

Part P1 of the translation route ([TRANSLATION_ROUTE.md](../design/TRANSLATION_ROUTE.md),
sections 3 and 4 and appendix C): Lean 4.35.0's object model and runtime functions as Forth
words, the word list `lf-rt` that translated Lean code (part P2) calls. It is untrusted: a
fault here makes a computation wrong, never a proof accepted. It is on `src/lib/` alone
(`scripts/check-layers.py`, rule `rt`), loaded by `src/load/rt.fs`; `src/main.fs` and the
checker do not load it.

Status (2026-12-18, branch `tr-p1`): groups 1 to 6 of the brief written and tested alone;
strings, `lib/hash64.fs`, thunks, references, tasks and IO (groups 7 and 8) are not written.
Nothing calls it yet (P2 is the first caller).

## Names

Lean's C name without `lean_`, with `-` for `_`: `lean_nat_add` is `nat-add`,
`lean_array_push` `array-push`, `lean_ctor_get` `ctor-get`, `lean_apply_2` `apply-2`. Where
`.claude/work/il-speed-kept/rt.fs` had a name for the same thing, that name is kept as well
(`proj`, `set-field`, `obj-alloc`, `persistent-ctor`, `nat-declt`, `u64-add`, ...). Helpers
are in `lf-rt-private`. Argument order is the C order; application puts the function last:
`a1 a2 f apply-2`, `a1 .. an f n apply-n`. Results that are `uint8_t` in C (the `dec-`
words, `is-exclusive`) are 0 or 1, not Forth flags.

## The files

| File | What | Lean source |
|---|---|---|
| `words.fs` | the word lists, the checking switch, the inline table (`macro:`), the template generator (`gen-macro`, `gen-table`) | — |
| `object.fs` | header bits, tags, boxed scalars `n*2+1`, allocation by size class, heartbeats, counts (`inc`, `dec`, `is-exclusive`, `is-shared`, `mark-persistent`), frees by worklist | lean.h 120-700, object.cpp `lean_del_core` |
| `ctor.fs` | constructors, scalar fields (`ctor-get-uint8` .. `ctor-set-float32`), boxing of `UInt32`/`UInt64`/`USize`/`Float` | lean.h 700-900 |
| `closure.fs` | `alloc-closure`, `apply-1` .. `apply-16`, `apply-n`, exact, under- and over-application | lean.h 900-1000, apply.cpp |
| `nat.fs` | `Nat` and `Int`: fast paths and big paths (`nat-big-add` ...), shifts, `pow`, `gcd`, `log2`, decimal text, conversions | lean.h 1615-2135, object.cpp 1393-1800 |
| `fixed.fs` | the ten fixed-width families, `Bool`, `Char`, from one template table | lean.h 2136-3075 |
| `float.fs` | `Float` and `Float32` as bit patterns: arithmetic, comparisons, saturating conversions | lean.h 3076-3416 |
| `array.fs` | `Array` and `ByteArray` with the in-place rule | lean.h 1030-1330, object.cpp 2614-2818 |

## Objects and memory

The header cell is Lean's: count in bits 0-31, `m_cs_sz` 32-47, `m_other` 48-55, tag 56-63.
A count of 0 marks a persistent object (`mark-persistent`, which walks its children with a
stack, not recursion); `inc` and `dec` leave it alone. Small objects (up to 4096 bytes) come
from 512 size classes of 8 bytes, each with a free list and a bump pointer in 64 KiB pages
carved from 4 MiB `ALLOCATE` chunks; a page's first cell holds its class size, so a freed
object's size is found from its address and the header's low 48 bits can hold the free
worklist's link, as Lean's `lean_del_core` does. Larger objects use `ALLOCATE`. One heartbeat
is counted per small allocation (`lean_alloc_small_object`: constructors, mpz numbers), none
for `lean_alloc_object` (closures, arrays, scalar arrays). Freeing is a loop over a worklist,
never recursion, so a list of a million cells frees in constant stack.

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

`macro: NAME ( in -- out ) BODY ;macro` defines `NAME` as `: NAME BODY ;` and, in
`lf-rt-inline`, an immediate `NAME` that compiles `BODY` in place; code that wants the inline
forms puts `lf-rt-inline` before `lf-rt` in its search order. All fixed-width and float words
are entries, with the counts, boxing, `ctor-get`/`ctor-set` and Nat's fast paths (363 in all);
`tests/rt/inline.fs` runs 351 of them against their references, 64 random trials each, the
12 on objects by hand, and fails on an entry with no argument rule. Defining `lf-rt-check`
before loading gives the checking variant behind the same names: tag, count, index and size checks (THROW codes -4301 ..
-4305), freed objects poisoned (tag 255) and never reused.

## Tests and measurements

`make test-rt` (unit, Gforth and gforth-fast): one test file per group, the checking
variant, the inline forms, and the replay of `tests/rt/lean-values.txt`. `make reference-rt`
(end to end) makes the fixture again with pinned Lean (`tests/rt/lean_values.py --check`,
740 calls: Nat and Int small and big, every fixed width at its edges, Float and its
saturating conversions) and fails on any difference. Planted faults:
`tests/mutants/faults.d/rt.toml` (13, each caught).

Hand-written callers, 2026-12-18, this machine (two runs each, the same to 3 ms):

| Run | gforth | gforth-fast |
|---|---|---|
| 1e6 × `apply-2` of an exact closure | 80 ms | 21 ms |
| 1e6 × `apply-1` making a partial closure, then `apply-1` of it | 280 ms | 80 ms |
| 1e6 × `array-push` from an empty array | 33 ms | 12 ms |
| freeing that array (1e6 elements, worklist) | 6 ms | 2 ms |
| make and free a chain of 1e6 constructors (group 1) | 48 + 50 ms | 16 + 14 ms |

Not measured: the string append loop (strings are not written). These are not compared with
Lean yet: Lean's own times for the same loops come with P2's compiled callers.

## Not here yet

Strings (UTF-8, `string-push`, `utf8-get`, `string-hash`) and `lib/hash64.fs`
(MurmurHash64A); thunks, `ST`/`IO` references, `panic` on a string object, `Task`, IO
(stdout, stderr, files, time) and IO results; `Nat.powMod`; `Int`'s bit operations;
`Float.toString`, `ofScientific`, `frexp`, `scaleb` and the math functions; `FloatArray`;
Lean's linear marks on arrays; `array-to-list`, `ByteArray.copySlice`, its hash; the
per-task arenas and heaps of part P6 (the runtime is single-threaded).
