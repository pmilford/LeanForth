# Forth review: tr-5a (module-file reader, interpreter exports, seed I records)

Range: `tr-p3c..tr-5a` = `9fc0d7d5..6c4676ec` (56 files, +3147 -102).
Findings: 1 high, 3 medium, 6 low (plus 2 informational notes).
Verdict: **changes requested**. H1 must be fixed before the merge. M1 and M2 are missing tests
and faults on risky words, which the no-coverage-debt rule says must be added in this branch.
M3 and the lows are small fixes. None is a trust-boundary problem.

## Answers that differ from pinned Lean (first)

I ran no pinned-Lean comparison myself. Reading compact.cpp, module.cpp and ir_interpreter.cpp
against the code, I found no difference on a file Lean's compactor can write. The header
checks, their order and texts, the own and dependency ranges, the overlap texts, the GMP limb
relocation, the CompactedRegion slots, `compacted-region-free`, box_t, type_is_scalar, the boxed
symbol preference and the Except constructors all match. The differences are on inputs Lean
treats as undefined behaviour, or are documented:
- A scalar root is refused (refusal 6). Lean would accept one, but `saveModuleData` never writes it.
- A base address near 2^64 (for example 2^64-200) is accepted. In Lean that is `lean_unreachable`.
- `eval-const` of a struct or union type gives "not implemented yet" without evaluating the
  constant. Lean runs `load` first and then `box_t` throws the same text. Only side effects
  differ.
- A `--reached` seed has no I records, so `run-mod-init-core` answers false where Lean's
  executable answers true (L6).

## Findings

### H1. An object with a nonzero reference count is accepted, and the run crashes when the object is released (demonstrated)
`src/rt/region.fs:181` (object-span) and `:218-219` (settle) never check the header's count
field. Lean's compactor writes every object with count 0 (persistent). Lean's reader only
asserts this, in debug builds.

Reproduction (scratch probe P1, the helpers of tests/rt/region.fs):
`img-reset 0 0 8 1 hdr-rc root! img-read` gives IO ok. Then dropping the pair (`region-done`:
`dup 1 ctor-get dup inc swap dec`) decrements the root to 0. `del-ctor` then runs `free-small`
on an address inside the region buffer, and Gforth stops with "Invalid memory address"
(object.fs:215 `@` <- free-small <- del-ctor <- dec-ref). A count of 2^32-1 is accepted too.

In a real import, the pair that `readModuleDataPartsOfMod` gets is destructured and released,
so this path is reached. It contradicts MODULE_FILES.md:81 and the region.fs header ("never a
crash or a wrong object").

Fix: in `settle`, `dup rc@ 0<> k ?refuse` before `mark`, with a new refusal text such as
"malformed region: an object with a reference count (a module file's objects are
persistent)". Add a test and a planted fault for it.

### M1. The 2^48 overflow guard in `elements` is untested: removing it passes every test and gives wrong objects
`src/rt/region.fs:139`. Planted fault F2 (`: elements ( fixed n unit -- bytes ) * + ;`)
passes tests/rt/region.fs. The existing test (:211) uses a capacity of 2^48. That product,
2^51, is refused by `room` anyway, so the test does not depend on the guard.

With F2 my probes P4 (array capacity 2^61), P4c (8-byte scalar array, capacity 2^61) and
P4d (string capacity 2^64-1) read as ok. The span wraps to a small number, so the result is
an object whose capacity is far larger than its bytes. Without F2 all three are refused.

Fix: add `T{ img-reset tag-array 0 1 obj root! 0 cell, 1 61 lshift cell, 0 refused? -> true }T`
and the string with capacity -1, plus F2 as a planted fault.

### M2. Erasing the object map is untested: removing it passes every test
`src/rt/region.fs:232-233` (region-memory). Planted fault F4 (`rot + 2drop r>`, no `erase`)
passes tests/rt/region.fs, because fresh allocations happen to be zero. With stale map bits, a
pointer into the middle of an object would be accepted.

A realistic trigger: read file A (objects at offsets 96 and 104), free it, then read file B
of the same size, where 104 is inside a 16-byte object and a pointer targets 104. The second
read is likely to get A's chunk back with A's bits still set.

Fix: add that test (or one that allocates, fills and frees a chunk of the same size before
the read), plus F4 as a planted fault.

### M3. Raw offsets for GMP's layout and CompactedRegion's slots (style and the writer's factoring)
- GMP layout: `gmp-size` `12 +` (:150), `gmp!` `12 + … 8 +` (:195), `gmp?` `2 cells +` (:215),
  `mpz-to-gmp` `2 cells + !` (:198).
- CompactedRegion slots: `1 ctor-get`, `2/3/4 ctor-get-usize` and `5 cells` in region-buffer
  (:248), region-view (:250), region-object (:277-279) and compacted-region-free (:320).

These are the format's facts that the writer will need, and today they are spread over seven
words. Proposed:
```forth
begin-structure /gmp-mpz   \ lean.h mpz_object under GMP: header, __mpz_struct
  field: gmp-header  4 +field gmp-alloc  4 +field gmp-size-field  field: gmp-limbs
end-structure
: gmp-size ( o -- n ) gmp-size-field s32-le@ ;
: gmp! ( alloc size o -- ) tuck gmp-size-field u32-le! gmp-alloc u32-le! ;
\ module.cpp 178-190: CompactedRegion's usize slots and isMemoryMapped byte
2 constant slot-size  3 constant slot-base  4 constant slot-offset  5 cells constant mmap-byte
: region-root@ ( r -- o ) 1 ctor-get ;
: region-size@ ( r -- u ) slot-size ctor-get-usize ;
: region-base@ ( r -- u ) slot-base ctor-get-usize ;
: region-buffer ( r -- addr ) dup region-root@ swap slot-offset ctor-get-usize - ;
```

### L1. `toupper` is a Gforth word with no adapter (portability)
`src/rt/region.fs:287`. `toupper` is not in Forth-2012, and portability.fs has no
`[undefined] toupper [if]` for it. check-portable-forth.py does not check this word.
Fix: add `[undefined] toupper [if] : toupper ( c -- c' ) dup [char] a [char] z 1+ within bl and - ; [then]`
to src/lib/portability.fs.

### L2. image.fs requires a file it does not use
`src/il/image.fs:25` requires `../lib/bounds.fs`, but none of that file's interface words
are used in image.fs (checked word by word). Drop the require.

### L3. `PICK` in four words
gmp? (:215), views-alloc (:253), walk-set (:267) and region-object (:278). Factorings:
```forth
: limbs-here? ( w o -- w o flag ) 2dup gmp-limbs @ swap own-address over /mpz + = ;
: gmp? ( w o -- w o flag ) limbs-here? over top-limb 0<> and ;
: views-alloc ( rd -- rd ) dup #deps 1+ 2dup swap walk-#views ! /view * allocated over walk-views ! ;
: walk-range ( rd -- rd ) dup rd-buffer @ dup objects-start + rot tuck walk-next !
  tuck rd-size @ + over walk-end ! ;
: walk-actions ( w -- w ) ['] relocate over walk-field-xt ! ['] settle over walk-object-xt ! ;
: walk-set ( rd -- rd ) dup rd-size @ objects-start u< 6 ?refuse walk-range walk-actions ;
: root-offset ( rd -- u ) dup rd-root @ swap rd-buffer @ - ;
```
`walk-set` and `region-object` are also two of the six 3-line words.

### L4. Repeated phrases
- `swap >r k ?ior r> over rd-x !` appears three times, in open-it, size-it and read-it
  (:235-239). Name it `: ?ior-x ( rd x ior k -- rd x ) rot >r ?ior r> ;`, which gives
  `: open-it ( rd -- rd ) dup rd-name @ string-text open-read 0 ?ior-x over rd-fid ! ;`
  and the same shape for the other two.
- `s" failed to read file '" quoted` appears four times (:292-297). Name it
  `: read-file-text ( rd -- s ) s" failed to read file '" quoted ;`.
- `?refuse` (:94) and `?io-fail` (:230) have the same shape:
  `: ?code ( flag k base -- ) rot if swap - throw then 2drop ;`.
- `io-failures` (:298, `cells io-failures + @ execute`) is built by hand; lib/xt-table.fs
  serves this (load.fs and object.fs's kind-dels use it).

### L5. Except.ok is not named beside the named `except-error`
interp.fs:91 and :93 use `1 ctor-1` for Except.ok. Add `: except-ok ( v -- r ) 1 ctor-1 ;`.

### L6. A `--reached` seed answers false for modules whose initialisers the loader already ran
decls.fs and dump_ir.lean. With initializer execution enabled, Lean's `afterImport` then
evaluates the module's anonymous `[init]` declarations again through `eval-const`, which can
run code already run once, or reach an unbound `lean_run_init`. A compiled Lean program
answers true for every module it links. SEED.md documents that `--reached` is only for test
fixtures. Either refuse `run` with `--reached` seeds when initializers are enabled, or record
the limit in RUN.md.

### L7. Wrong comment
region.fs:241: "module.cpp's order: the header read and checked, then the whole file read".
`file-it` (:246) actually reads the whole file and then checks the header. The texts are the
same, but a large file that is not a module file is allocated in full first. Fix the comment,
or read the 88 header bytes first.

### L8. Dependency checks scale with the square of the count
`deps-clash?` (:259-261) is quadratic and `relocated` (:207) scans every dependency for each
pointer. Fine for the at most two dependencies `readModuleDataPartsOfMod` passes; Lean sorts
for 9000+ (`--incr-load`). Record the limit in MODULE_FILES.md.

### Informational
- `CompactedRegion` is a public structure in Lean.CompactedRegion. A Lean program that builds
  one by hand and passes it as a dependency makes region.fs read the map at an arbitrary
  address. Lean's C++ has the same undefined behaviour (`unsafe` API). State the assumption
  in the region.fs header: dependencies come from `compacted-region-read`.
- A big number that fits a scalar (probe P7c, size -1, limb 7) is accepted, as Lean accepts
  it. Values are trusted as Lean trusts them; already documented.

## Probes of malformed files (scratch, 34 cases beyond the implementer's)
All refused with the right refusal: pointers to header offsets 0 and 80 and to the root slot
(P2); a self pointer, which is the cycle case, because fields are relocated before the object
is marked (P3); array, 8-byte scalar array and string capacities of 2^61, 2^61+1 and 2^64-1,
and 2^48-1 with element sizes 8 and 127 (P4); a scalar array with m_other 128 (P5); size above
capacity (P6c); big-number size -2^31 (room) and size -1 with a zero limb (P7); constructor
sizes 4, 9 with one field, and 8 with 255 fields (P8); a file that cuts a string's NUL (P13b);
a thunk of 0 (P17b); a pointer to a dependency's header (P19); the same dependency twice
(P20, Lean's overlap text).

Accepted, correctly: a constructor of size 17 followed by an aligned next object (P8c);
unaligned and wrapping bases (P10); a file that ends inside the last cell's padding (P13); a
promise of a scalar; a root in a dependency (P19b); a wrong string length field and a NUL
inside a string (trusted as Lean trusts them). The relocation arithmetic is modular
throughout: `view-offset` and `own-address` subtract with wrap, then `in-view?` bounds by
`u<`, so no wrapped value can escape the buffer. Every read before `room` stays inside the
part whose room was already checked.

## Trust
No file under src/kernel, src/core, src/import or src/bridge changed. region.fs requires
io.fs, externs.fs, bits, texts and u32. interp.fs requires io, string, ctor and closure.
image.fs requires src/il only. None of them reads or writes the kernel's store, and none marks
anything checked. Module files are untrusted input to the elaborator only. Confirmed.

## Re-entrancy (4a)
New globals, all written only while loading:
- region.fs: `kind-heads`, `kind-spans`, `kind-pointers`, `io-failures`, the `refusals` text
  table and constants. Read-only after load.
- io.fs: `glibc-rows`, read-only; the `mk-io-user-error` export hook, bound by the seed's X
  record while loading.
- interp.fs: `type-boxes`, read-only; the four defers, set by src/load/run.fs while loading;
  the hooks `decl-get-sorry-dep` and `ir-find-env-decl`, bound by X records.
- decls.fs: `lean-inits`, a word list used as a set, written by `init-symbol-add` only while a
  seed loads. It refuses once `lean-code-sealed?` is true, the same rule as `lean-decls`.
- image.fs: `rt-needs`, load-time.

Each read's state is in its `/reading` record, allocated and freed per call, so the reader is
re-entrant. No blocking finding.

## Coverage classes (TEST_COVERAGE_REVIEW.md)
- Pass and fail: good. Every refusal text and every IO text is reached, the header texts
  against pinned Lean's fixture.
- Malformed input: good, apart from the rc case (H1) and the overflow (M1).
- Resources: an allocation sweep and a stat refusal.
- State and rollback: the buffer is discarded whole on any failure, so nothing is half
  relocated. Not tested: the dirty map (M2).
- Interfaces: T{ }T depth checks.
- eval-const: every outcome is covered. Not covered: box-uint32, box-usize, and the
  void/erased/tagged inc (scalars, harmless).

Planted faults, mine:
| Fault | Result |
| --- | --- |
| F1 `in-view?` without the alignment test | caught (:201) |
| F2 `elements` without the 2^48 guard | **survived** |
| F3 `constant-of` without the inc | caught (interp.fs:52) |
| F4 `region-memory` without the erase | **survived** |

Missing faults in tr5a.toml: the rc check (once added), `elements`, the map erase, `capacity`
and `ctor-span` (those two are caught indirectly through refusal 1).

## Reuse
What I searched:
- `check-duplicates.py`: "187 baseline groups, none new or grown".
- `check-lib-callers.py`: "every src/lib/ file is used".
- grep of src/ for whole-file reading (`file-size`, slurp, file-contents): lib/text-run.fs's
  `text-file-whole` and `text-file-slurp` give only an outcome, with no ior or errno per step
  and no room for the map. They cannot produce Lean's open, stat and read texts, so region.fs's
  own reading steps are justified. Not blocking. A library "read a whole file with the ior of
  each step, into a caller-sized buffer" would serve both if a second caller appears.
- Sign extension: none in src/lib or src/rt/fixed.fs, so `s32-le@` belongs in lib/u32.fs as
  done.
- Align-up and base words: none in lib.
- `?throw` and `code-index` shapes: none.
- bounds.fs: `cells-each` passes values, not addresses, so `fields-each` is not a copy.
  `record-at` could serve `view-at`.
- outcome.fs `any?` could serve the `views-object` and `overlaps?` loops (optional).
- lib/xt-table.fs for `io-failures` (L4).
- object.fs: `kind-pointers` differs from `kind-fields` only for the thunk (closure 0, which
  `relocate` would refuse), and the comment says so. `kind-cell` repeats `by-kind`'s index
  computation; acceptable.
- `mpz-to-gmp`, `region-base` and `part-base` have no src caller yet. They are the writer's,
  planned in commit 2bcd9edc and MODULE_FILES.md "What the writer will need", and tests use
  them. Accept.

No blocking reuse finding.

The three allow-list and baseline changes:
1. Baseline entries for image.fs, interp.fs and region.fs: **accept**. Zero long words. After
   L3's factorings, region.fs's shuffles drop by about 4; lower its baseline then.
2. region.fs in check-portable-forth.py's byte-access list: **accept**. The header's version
   and flags bytes, the String's NUL and the first letter of the errno text are byte facts of
   the format.
3. `except-error` in small-copies-allowed.txt: **accept**. Except.error and an IO result are
   different Lean types with the same layout by coincidence; one shared word would couple them.
   Name `except-ok` too (L5).

## Forth style
`forth-metrics.py --words 10`:
- region.fs: 112 words, 96% of 1-2 lines, 4 of 3 lines, none longer; 4 globals, 14 deep
  shuffles, 43 return-stack operations.
- interp.fs: 24 words, 91% of 1-2 lines; `no-code` is 4 lines.
- image.fs: 10 words, all of 1-2 lines.
- Total: 146 words, 95% of 1-2 lines, 0 over 5 lines, 0 without a stack comment, no locals.

Style findings: M3 (raw offsets), L3 (PICK), L4 (repeated phrases, hand-built xt table), L5.

The module is otherwise well factored. The format's facts are in one place: `olean-header`,
`region-base` and `part-base`, `region-head`, `region-span` and `region-fields`, and
`region-walk` on a `/walk` record of execution tokens. The writer can reuse the walk. Only the
GMP and CompactedRegion offsets (M3) are spread.

## What I ran
Gforth 1.0.0 (`.tools/gforth/bin/gforth`), in a scratch copy of `git archive tr-5a`:
- tests/rt/region.fs: passes.
- My probe file tests/rt/probe.fs: 34 cases.
- Faults F1-F4 in copies mF1-mF4, against tests/rt/region.fs (F1, F2, F4) and
  tests/rt/interp.fs (F3).

In the worktree (read-only scripts): forth-metrics.py, check-duplicates.py,
check-lib-callers.py, check-portable-forth.py.

Not run: any make target, the implementer's suites, gforth-fast, Gforth 0.7.3, pinned Lean,
the seeds, the Import and Frontend end-to-end runs, tests/il, region_fixture.py --check.

This AI review does not replace the human review that AGENTS.md requires.

## Fixed (2026-12-19, branch tr-5a, one fix commit, read by the coordinator, not re-reviewed)

All in aa041bbc: H1 (refusal 10, an object with a reference count; tests with counts 1, 2
and 2^32-1 at the root and below it; fault tr5a-rc-unchecked), M1 (capacities of 2^61,
2^61+1 and 2^64-1 cells or bytes; fault tr5a-elements-wrap), M2 (the test's ALLOCATE hands
back $FF bytes: a pointer into an object still refused, a whole region still read; fault
tr5a-map-dirty), M3 (`/gmp-mpz` and CompactedRegion's named slots), L1 (`toupper` in
lib/portability.fs, tested against the host's), L2, L3 (no PICK; region.fs's baseline
lowered, shuffles 14 to 11, rstack 43 to 39), L4 (`?code`, `?ior-x`, `read-file-text`; the
io-failures table stays a CREATE line, as lib/xt-table.fs would add a line for each of its
six entries), L5 (`except-ok`), L6 (a `--reached` seed writes `P` records and
`run-mod-init-core` stops on one, status 5; RUN.md and SEED.md; faults
tr5a-init-cut-answered and tr5a-cut-record-held), L7, L8 (MODULE_FILES.md's limits), the
informational note (region.fs's header), and the probes above added to tests/rt/region.fs.
The fix found one more defect: the new refusal 10's THROW code was the open failure's
(-4330), so the IO codes moved to -4340 with a load-time check that they do not overlap.
