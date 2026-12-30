# Forth review: branch tr-lookups, `1a1c7e752..9754c1cfe`

Independent AI review, read-only, 29 December 2026. **GO WITH CHANGES.** Findings: 0 high, 3 medium, 4 low.
No wrong answer was found on any path that the checker takes today. An AI review does not replace the owner's.
Paths are those of the branch. Probes: `.claude/work/speed/review-lookups/` (`probes/`, `plant.py`, `plant2.py`).

## Findings

### M1. A refused `sparse-open` leaves an array that takes values and then reads wrong ones
`src/lib/sparse.fs:67-69` (and `:82`, `sparse-room`). When the heap refuses page 0, both slabs stay live and empty.
`sparse-room` then answers ok, and the first page it makes *is* page 0, the shared page of zeros.
Shown on all four Gforths and as machine code (`probes/sparse-open-refused.fs`): open gives full (6), room for 35 gives
ok, 9 is stored at 35, and index 3, never given a value, reads 9. After `sparse-free` the same call is rightly invalid.

Not reachable from the checker today: `lf-term-attach` detaches after any failure of `lf-tview-tables`, which frees the
array. It is a trap in a library whose header (`:21`) says only "sparse-room gave ok since sparse-open". Fix, tried in
the private copy (`tests/lib/sparse.fs` passes, and `sparse-room` then gives invalid):

    : sparse-open ( sparse -- outcome )   \ refused: as if never opened
      1 u32s over sparse-index slab-open drop  1 u32s over sparse-pages slab-open drop
      sparse-page over sparse-pages sparse-zeros  dup ok? if nip else swap sparse-free then ;

Add a test (open refused, then `sparse-room` gives invalid) and a planted fault.

### M2. Memo keys that differ only in their high bits now all collide
`src/lib/hash32.fs:72-73` (`hash-folded`), used by `src/lib/memo.fs:115` and `:205`. A product carries a difference only
upwards, and the fold brings bit s down to bit s - 32, so a table of up to 2^(s-32) slots does not see it.
Distinct home slots of 1,000 keys `i * 2^s` among 2,048: s = 32: 1,000; 36: 128; 40: 8; 44 and above: 1.
Time to put 20,000 keys `i * 2^48` (gforth-fast 1.0.2, one run on a busy PC): 1.8 ms before the branch, 778 ms now; it
grows with the square. Answers stay right. Keys by address (`memo-find`, `memo-put`) are affected too.

A caller can meet it: `lf-lit-key` (`src/core/literals.fs:104`) uses the value of a one-limb literal as the key, so the
numerals of a file decide. No such file was tried. The comments are wrong as well: `memo.fs:10-12` says that such keys
"do not collide", and `hash32.fs` says "top dozen bits", where the effect starts at about bit 36.
`tests/lib/htab-counted.fs` tries only a shift of 32, and `tests/lib/hash32.fs` only half a cell.

Fix, tried: a second fold. The 20,000 keys take 1.3 ms, and `hash32.fs`, `memo.fs` and `htab-counted.fs` pass.

    macro: hash-folded ( h -- h' ) dup hash-half rshift xor dup hash-half 2/ rshift xor ;macro

It still thins out from about bit 52 (128 homes of 2,048), so the comment should say that. It costs four more
primitives a search; count the instructions again. Test the spread at shifts 40 and 48, and plant the single fold as a
fault. `duo.fs` is not affected: it takes the top bits, and its new `duo-home` equals the old formula.

### M3. Nothing tests that two leaves have two audit units
`src/core/terms.fs:436-437` (`lf-tin-leaf#`, changed here). Its only use is `lf-term-input-unit`, which gives each leaf
its audit mark; two leaves with one mark would let a marking walk skip one unread.
Planted fault: `if drop 0 true then` for `if 1- true then`, so all leaves share one unit. It **survives**
`tests/core/check-declaration-ndjson.fs`, `constant-term-boundary.fs`, `session-room.fs`, `tests/cli/leanforth.fs`
and `test_leanforth.py AsCopied`. The existing fault `s5b-view-leaf-units-spared` covers only "no unit at all".
The code is right; the gap is older than the branch, but this is a changed, risky word. Fix: in
`check-declaration-ndjson.fs`, enter two leaves and check that `lf-term-input-unit` gives two different numbers, each
from `lf-term-input-records` on and below `lf-term-input-units`; add the fault above.

### L1. The address of an element is written out twice
`src/lib/sparse.fs:72-73` and `:86-87`, the same twelve words in `sparse@` and `sparse!`. Tried, tests pass:

    macro: sparse-at ( i sparse -- a-addr )   \ where i's value is; the index reaches i's page
      2dup sparse-first u32@ swap sparse-elements swap u32s +  swap sparse-in-page u32s + ;macro
    : sparse@ ( i sparse -- u )
      over sparse-page-of over sparse-index slab-count u< 0= if 2drop 0 exit then  sparse-at u32@ ;
    : sparse! ( u i sparse -- ) sparse-at u32! ;

### L2. The limit of a sparse array is not stated
`src/lib/sparse.fs:77-80` stores the number of a page's first element in 32 bits, unchecked. From 2^32 elements on
(16 GB of pages) it would wrap and two pages would be one. Term numbers cannot come near it; say it in the header, or
let `sparse-paged` give full.

### L3. Left-overs of removed words
- `tests/ratchets/duplicates-baseline.ratchet:1846` still names `terms.fs:lf-tnode-same`, which is gone.
- `tests/lib/memo.fs:35` asserts that `memo-mix` is private; the word no longer exists, so the check says nothing.
  Use `memo-seek`.

### L4. `memo.fs` now depends on the inside of `htab.fs`, and does not say so
`src/lib/memo.fs:206-214` uses `htab-start`, `htab@` and `htab-next`, private words of `htab.fs`, and repeats the loop of
`htab-find`. It is the only file outside `htab.fs` that does. The measured gain justifies it. Say in both headers that
the loop must stay in step with `htab-find`, and that `htab-counting` does not count these searches.

## Correctness: what was traced
- **`memo-seek`**: `n true` or `i false` on every exit, for one and two key cells. Its hash equals `memo-hash`.
- **`memo-short-at`, `memo-short-claim`**: not live, table refused, found, refused by `admit`, slab refused: the results
  and their order are those of `memo-find` and `memo-put`. The check hook is asked on a find and not on a claim, as
  before. The key goes to `memo-probe` only for a new entry, so a hook that reads the memo no longer disturbs it.
- **THROW in a hook** (`probes/dirty.fs`): depth 0 after `CATCH`, nothing entered, the memo usable afterwards.
- **`sparse.fs`**: new units are zeroed before any read; an index past the end, below 0 or in a freed array reads 0;
  a refused growth of the index or of the pages keeps every value.
- **`terms.fs`**: the frozen field table is asked before anything is written, so a borrowed view stays read-only.
  `lf-tleaf-unlisted` writes 0 only where room was given. A page left by a refused step holds zeros.
- **`check-run.fs`**: a value put into a page that exists moves neither block, but the leaves' count, also watched,
  changes with it.

## Reuse
Searched: `LIBRARY_WORDS.md` and `FORTH_LIBRARY.md` (sparse, paged, column, array, by number); all of `src/` for `page`,
`sparse`, and the private words of `htab.fs`; `check-duplicates.py` (192 groups, none new or grown);
`check-lib-callers.py` (clean). **No blocking duplication.**
- `sparse.fs` is in the library, with a caller. `store-columns.fs` is dense and follows a store; `marks.fs`, `duo.fs`
  and `memo.fs` serve other purposes.
- Nearest relative: the audit's mark pages (`src/core/constant-term-boundary.fs:126-186`). They make a 16-byte unit when
  it is first reached and give every page back at each check, so `sparse.fs` cannot replace them as it is.
- `hash-cell` removes `duo.fs`'s own constant, which is good.

## Forth style
`forth-metrics.py`, words of 1-2 / 3-5 / 6-10 lines: `memo.fs` 41/12/0, `sparse.fs` 8/6/0, `duo.fs` 16/12/0,
`hash32.fs` 7/1/0, `terms.fs` 167/62/3, `check-run.fs` 299/83/0. No word lacks a stack comment; none exceeds 10 lines.
No new module-level state: the array is a member of the context's view record. Locals in the memo words hold three or
four values through a loop, as in `duo.fs`; accepted. The one factoring finding is L1.
`check-forth-quality.py --strict` fails only because the branch's three source commits have no row in `LOG.md` yet.

## Tests and faults
- **Passed** on gforth 1.0.2, gforth-fast 1.0.2, gforth 1.0.0, Gforth 0.7.3 and as machine code (1.0.2):
  `tests/lib/{sparse,memo,hash32,duo,htab-counted}.fs`. The 1.0.2 gforth and machine code also passed
  `tests/core/session-refusals.fs` and `check-declaration-ndjson.fs` (exit status 0 each).
- **`mutants.py --check`**: 8,471 entries, 0 stale. The branch's planted faults were not run again.
- **12 faults of my own**, with gforth 1.0.2. Caught, 10: a search that stops at another key's slot; a claim without
  `admit`, with the check hook, or without room in the table; a find in a dead memo; a refused page entered; a page made
  each time; a leaf entered at the wrong node; an even hash factor; an index not clipped. Survived, 2, both in
  `lf-tin-leaf#`: the one of M3, and an off-by-one that keeps the units distinct.
- **Not run**: the full tier, the branch's instruction counts and report comparisons, a 32-bit host. `tests/lib/memo.fs:366`
  shifts by 40, which is undefined on a 32-bit host. Whether the checker could accept something wrong is the other
  reviewer's subject; nothing of that kind was seen.

## Answers (30 December 2026)

| Finding | Answer |
| --- | --- |
| M1 | Done with your code: a refused `sparse-open` frees the array, and `sparse-room` gives invalid. Test in `tests/lib/sparse.fs`, fault `sparse-open-refused-live`, caught. |
| M2 | Done, but by one fold in place of two: by 48 bits of 64, not 32. The second fold cost 0.15 to 0.24 G a run, on the smallest file a fifth of the branch's gain (37.64 to 37.81 G); one fold by 48 costs nothing (37.61 before, 37.60 with it; `Digits/Defs` 164.44 and 164.42). Slots used by 1,000 keys `i * 2^s` of 2,048, for s = 32, 36, 40, 44, 48, 52: folded by 32 bits 1,000, 128, 8, 1, 1, 1; twice 823, 831, 1,000, 661, 1,000, 128; by 48 1,000, 793, 1,000, 661, 1,000, 128. Tests at bits 40 and 48 (`hash32.fs`) and at 48 with the slots compared (`htab-counted.fs`); fault `hash-folded-by-half`, caught. The comments say what is left from bit 52 up. |
| M3 | Done. In `check-declaration-ndjson.fs` every leaf with an even number (a projection's; the others are records and have the record's unit) of an export with 263 leaves must have the unit "records + its entry". This also sees the off-by-one that survived. Fault `tleaf-units-one`, caught. The older `s5b-view-leaf-units-spared` survived its own test, before this branch too; it now has this one, and is caught. |
| L1 | Done: `sparse-at`. |
| L2 | The limit is stated in the header; not checked, as a test of it would need 16 GB. |
| L3 | Both done: the row is out of the baseline, the test names `memo-seek`. |
| L4 | Done in both headers and at `memo-seek`. |

# Second look, 30 December 2026: `9754c1cfe..ae2ba9775`, and tr-walk's last commit `1a1c7e752`

Verdict: tr-lookups **GO WITH CHANGES** (S1: change the hash or make it a plan row; S2 and S3 as convenient).
`1a1c7e752`: **GO**, no finding. New: 3: 0 high, 1 medium, 2 low. Answers of the checker stay right in all of them.
Scripts: `.claude/work/speed/review-lookups/probes/spread*.py` and `second/`.

## The two lists

| Finding | State |
| --- | --- |
| M1, M3, L1, L2, L3, L4 | Closed. The new test for M3 also catches the off-by-one that survived the first time. |
| M2 | Better, **not closed**: S1. |
| K1 | Closed for what it named; what is left is S2. |
| K2 | Closed; the other half of the guard has no test: S3. |
| K3, K4 | Closed. |

## S1 (medium). The fold by 48 bits fails in tables of more than 65,536 keys
`src/lib/hash32.fs`, `hash-fold`. It mixes 16 bits only. Keys that agree in their low 20 bits or more then have at
most 2^16 home slots, all at the start of the table, and form one long run. The comment says "over 2^16 at the least";
it does not say that this makes a search pass tens of thousands of slots.

Slots passed beyond the first, average for one search (computed exactly for linear probing):

| Keys | by 32 | by 48 | my second fold | fold, multiply, high half | before the branch |
| --- | ---: | ---: | ---: | ---: | ---: |
| ids, pairs of ids, input ids; 5,000 to 3,000,000 | 0.4-1.7 | 0.4-1.3 | 0.5-1.5 | 0.5-1.3 | 0.5-1.3 |
| the same, 300 keys (`i, i+1` is the worst) | 0.9 | 4.2 | 7.3 | 0.8 | 1.0 |
| addresses, steps of 16, 48, 64, 4,096; up to 3,000,000 | 1.8 | 7.8 | **22.9** | 1.3 | 1.3 |
| literals i, 1000i, 10^9 i | 2.1 | 2.3 | **23.2** | 1.3 | 1.3 |
| i*2^32, 45,000 keys | 0.0 | 0.3 | 0.9 | 1.1 | 1.1 |
| i*2^20 to i*2^44, 90,000 keys | not computed | **12,232** | not computed | 0.7-1.1 | 1.1 |
| i*2^20 to i*2^40, 500,000 keys | 0-61 | **217,232** | 3.6-3.8 | 0.4-0.5 | 0.5 |
| i*2^48, 45,000 keys | **22,500** | 0.0 | 0.0 | 0.4 | 1.1 |
| i*2^52, all 4,095 | 2,047 | 3.5 | 3.5 | 0.0 | 0.5 |
| i*2^56, all 255 | 127 | 63 | 63 | 0.0 | 0.4 |

- **The keys that the checker really makes** are fine with 48, as good as before the branch.
- **From bit 52 up** it does not matter: only 4,095 such keys exist (255 from bit 56), so the runs stay short.
- **My second fold was not good advice**: it is poor for addresses and round numbers in large tables.

**With the real checker.** One definition that holds N different literals (`second/lits.py`), `leanforth check`,
gforth 1.0.2, one run each on a busy PC; "before" is a8e2a9de1:

| File | before the branch | by 48 | by 32 | fold, multiply, high half |
| --- | ---: | ---: | ---: | ---: |
| 60,000 literals i*2^32 | 5.1 s | 4.4 s | - | - |
| 70,000 literals i*2^32 | - | 16 s | - | - |
| 90,000 literals i*2^32 | 7.0 s | **stopped at 60 s** | 6.3 s | 7.0 s |
| 190,000 literals i*2^32 | 11.8 s | **stopped at 100 s** | - | - |
| 60,000 literals i*2^48 | - | 4.9 s | **stopped at 30 s** | 4.9 s |

**A file made on purpose** is another matter, and not new: whoever knows the hash can compute numerals that all share
one slot (`second/hostile.py`). 30,000 of them: the program before the branch was stopped at 40 s with those made for
it, this one took 36.5 s with those made for it, and each took 3 to 4 s with the other's. No fold prevents that. The
literal table is emptied for each check, and I saw no limit by fuel on these searches. A plan row, if the owner cares.

*Repair,* the only one of the four without a weak family among those tried:

    cell-bits 2/ constant hash-half
    macro: hash-folded ( h -- h' ) dup hash-half rshift xor hash-golden * hash-half rshift ;macro

By reading it costs a multiplication and a shift more, about what the second fold cost you (0.15 to 0.24 G a run);
**I did not count it.** `memo.fs`, `htab-counted.fs` and `duo.fs` pass with it. `tests/lib/hash32.fs` fails on one line:
at half a cell 256 of the 1,024 places occur and the line asks for more than 256; "more than 200" is enough there. On a
host of 32-bit cells it leaves 16 bits; fold again there instead of shifting. If the 0.2 G are not worth it, keep 48,
say in the comment what a table of more than 2^16 such keys costs, and make it a plan row. The sentence in
KERNEL_LOOKUPS_NATIVE.md about "chosen numerals of a file" needs a correction in either case.

## S2 (low). A second cell compared by its low 48 bits, or without its sign, is not noticed
Your tests catch the low half, the high half, the hash alone, and a comparison of the two cells' sum. These two of mine
survive `tests/lib/memo.fs`. No key of a run comes near the difference. One line sees every bit; it passes at this head
and fails with both faults (in `tests/lib/memo.fs`, private words open; `second/tw.fs`):

    create k59 5 , 9 ,
    : second-told ( -- n ) 0 cell-bits 0 do k59 9 1 i lshift xor true memo-second? 0= if 1+ then loop ;
    T{ second-told  k59 9 true memo-second? -> cell-bits true }T

## S3 (low). Nothing tests that a borrowed view refuses a session
K2 is in the right place: `lf-tview-lendable?` is asked once, when a worker borrows. No product path is broken: the only
caller of `lf-term-borrow` is `lf-feed-shared`, whose `feed-set` erases the feed's session stage and whose `feed-fresh`
attaches the view anew, so the borrower never has a session there. But the new comment rests as much on the other half,
`lf-tview-borrowed @ 0=` in `lf-tsession-ok?`. With that taken out, `session-refusals.fs`, `check-declaration-ndjson.fs`,
`session-room.fs`, `env-session.fs` and `environment-tasks.fs` all pass, and no planted fault names it. Add a test: a
context that borrowed asks for `lf-term-session` and gets invalid; plant the fault.

## `1a1c7e752` (tr-walk)
`uses-import` and `how+` (`src/bridge/add-decl.fs:336-339`): stack right on both ways; every text given to `how+` in
these words begins with the quote that it drops; with a culprit the text is as before. The tests for S1 and S2 of that
review's second look are there. `recheck.fs`, `add-decl.fs` and `machine-code.fs` pass; its three new faults and the
one aimed anew are caught (4 of 4).

## Run
- The five library tests, `session-refusals.fs` and `check-declaration-ndjson.fs`: exit 0 on gforth and gforth-fast
  1.0.2, gforth 1.0.0, 0.7.3 and as machine code.
- 8 of the branch's faults, the 6 new ones among them: all caught. 16 of my own: 13 caught, 3 survived (S2 twice, S3).
- Duplicates, library callers, `mutants.py --check` (8,477, 0 stale): clean. `check-forth-quality.py --strict` asks only
  for the LOG rows of `1a1c7e752` and `c64dd15f4`.
- **Not run:** the full tier, instruction counts, a 32-bit host, the trust reviewer's probes.

## Answers to the second look (30 December 2026)

| Finding | Answer |
| --- | --- |
| S1 | Done, by another hash than the one proposed. Yours costs a product more by reading (not counted); and in a table just before it grows, which neither of us had tried, keys `i * 2^40` passed 16 slots. Now the fold comes before the last product (`k1 * golden + k2`, folded by 33 bits, times a second odd factor, the high half), so a key of two cells takes two products as before; a key of one cell is hashed as `(k, 0)`. Fold and factor chosen by computing all slots for 64 to 1,500,000 keys, tables 40 to 74 % full: small numbers, pairs, addresses, round numbers, `i * 2^s` for every s: at most 4.6 slots passed, 6,897 cases. Cost: HM, SmallM, Small, Core, Digits 80.11, 146.84, 37.65, 65.56, 164.74 G against 80.05, 146.78, 37.61, 65.52, 164.41 with the fold by 48. Your files, on a busy PC: 90,000 literals i*2^32 11.6 s, 190,000 23.0 s, 60,000 i*2^48 7.5 s, all accepted. The families are a test (`htab-counted.fs`: at most 4 slots compared for a key put; it is 0.3 to 2.4); faults `hash-folded-by-48` and `hash-folded-by-32`, both caught. |
| S2 | Done: your test, with faults `memo-second-low-48` and `memo-second-unsigned`, both caught. |
| S3 | Done in `session-refusals.fs`: a context that borrowed is refused a session, and the same one without the borrowing gets it. Fault `tview-session-over-borrowed`, caught. |
| A file made on purpose | Not changed: whoever knows the hash can still make numerals that share a slot. Such a file is slow, never wrongly accepted. A plan row is the owner's to decide. |
