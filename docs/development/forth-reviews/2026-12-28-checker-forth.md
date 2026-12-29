# Forth review: cheaper kernel steps (tr-checker) and members compiled in place (tr-native)

- (a) `7276bd1cc..dc44f0f53` on `tr-checker` (ADR 0033): 2 medium, 5 low. **GO WITH CHANGES.**
- (b) `7276bd1cc..d3265a06e` on `tr-native` (one commit): 1 low. **GO WITH CHANGES.**
- Together 8 findings: 0 high, 2 medium, 6 low.
- Reviewer: independent Forth reviewer (Claude Opus 5.6, effort high), 2026-12-28. An AI review does not replace the owner's
  approval, which ADR 0033 needs (kernel gate). Whether the verdicts stay Lean's is another reviewer's question and is not answered here.

All line numbers are those of the reviewed heads. Every repair below marked "tried" ran in a private clone.

## Findings, range (a)

### M1. The line that keeps stale level facts out of a substitution has no test
`src/kernel/level-substitute.fs:266`

    : lf-lsubst-more ( root -- outcome )
      lf-lsubst-reach dup ok? if drop lf-lmk-sync lf-lsubst-build then ;

`lf-lmk-sync` gives up the facts of level nodes that a rollback took away. Without it the build reads the facts of an older level
that stood in the same place. Case, run: `succ 0` is made as level 5 and its facts are known; it is rolled back; `max p q` becomes
level 5; a `Sort` over `max (max p q) 0` is substituted. With the line the level changes. With the line taken out, the
result is ok and the term comes back **unchanged**, its universe parameters still in it: a wrong result, not a refusal.

The code is right. But the fault goes unseen in `mixed-level-substitute.fs`, `check-declaration.fs` and `env-import.fs`, and no planted
fault names `lf-lmk-sync`. Every level of every substituted term now goes through this line.

Repair, tried (passes as it is, fails with the fault), in `tests/core/mixed-level-substitute.fs` before "One walk (ADR 0033)",
with a planted fault for the line:

    setup
    create before-one /store-mark allot
    : one-then-max ( -- same-place? )
      before-one lf-levels store-mark drop  0 lf-level-succ drop dup lf-lmk-flags drop
      before-one lf-level-rollback drop  1 2 lf-level-max drop = ;
    T{ one-then-max -> true }T
    : max-with-0 ( -- index id )
      lf-level-count @ 1- 0 lf-level-max drop dup lf-level-identity 0= abort" id" lf-hterm-sort drop ;
    max-with-0 2constant over-max
    T{ over-max substituted outcome-of  over-max substituted 2drop over-max drop = -> outcome-ok false }T

### M2. `duo-more!` on an emptied table makes values run into each other
`src/lib/duo.fs:153`, contract at line 35: "each value has n cells more than one; an empty table's only".

`duo-empty` keeps the memory of a small table, and the slab keeps the old size of an entry. A new width then takes effect in
`duo-rest0` and for the caller, not in the slab. Case, run: one entry, `duo-empty`, `2 d duo-more!`, then the values 10 11 12, 20 21 22
and 30 31 32 under three keys. Read back: `10 2 2`, `20 3 3`, `30 31 32`. The last entry of a full block is written past its end.

The kernel is not touched: `lf-rmemo-stamped` always sets 1. It is a public library word that breaks its own contract.

Repair, tried (the values are right, `tests/lib/duo.fs` and the three substitution tests pass; no cost where the width stays):

    : duo-more! ( n duo -- )
      2dup duo-more @ = if 2drop exit then  dup duo-free duo-more ! ;

with "a table that has entries loses them" in the header, and the case above as a test.

### L1. A THROW out of the level walk leaves it busy, and no word makes it idle
`src/kernel/mixed-level-substitute.fs:290`, `src/kernel/mixed-beta.fs:103-114`

The build now runs on a frames record. Case, run: a look that throws -77, caught, then `lf-mixed-rebuild-reset`. Every later substitution
in that context is `invalid`, until `lf-mls-builder frame-reset`. The product gives up the context of a check that threw, so no user meets this;
the recovery word and its comment ("any of the four rebuilding passes") no longer cover all passes of the kind. Repair:

    : lf-mls-reset ( -- ) lf-mls-builder frame-reset lf-mls-memo lf-rmemo-empty ;

beside the set-up of the builder, named in the comment of `mixed-beta.fs`, and a test like that of `tests/core/mixed-beta.fs`.

### L2. A large table with no entries keeps its memory when it is emptied
`src/lib/duo.fs:161-163`

`duo-empty` leaves at once when the count is 0, before it looks at the size. Case, run: 200,000 entries, `0 e duo-cut`, `e duo-empty`: 524,288 slots
and a 6 MB slab stay. The kernel can get there: a stamped call that fails is cut back to its base, which may be 0. The header says a
larger table gives its memory back. Repair, tried; one line less (`duo-cut` itself does nothing for an empty table):

    : duo-empty ( duo -- )
      dup duo-slots duo-small > if duo-free else 0 swap duo-cut then ;

### L3. Three faults that no test sees
| Fault | Result |
|---|---|
| `duo-cut` does nothing when one entry is to go (`duo-count 1- <`) | `tests/lib/duo.fs` passes. Test, tried: `T{ 99 d duo-cut d duo-count 99 wrong 99 16 * 99 7 and at -> 99 0 false }T` before the line `T{ 0 d duo-cut d duo-count ...` |
| the teardown leaves out `lf-mls-memo lf-rmemo-release` (`mixed-level-substitute.fs:285`) | `mixed-level-substitute-crowded.fs` passes, though it counts blocks. Measured: 2 blocks lost for each context freed; the code as it is loses 0 |
| the teardown leaves out `lf-mls-builder frame-free` (same line) | the same test passes |

For the last two: a context made, a substitution of a few thousand nodes in it, the context freed, and `live-blocks` as before.

### L4. Comments and one document name words that are gone, or say what is no longer so
- `src/kernel/mixed-open.fs:309`: "as `lf-open-skip?` keeps it"; now `lf-open-inst-look`.
- `src/kernel/mixed-level-substitute.fs:148-157`: the audit's skip is explained by "the build gives it back unchanged (`lf-mls-image@`)"; now `lf-mls-look`.
- `src/kernel/mixed-level-substitute.fs:88-95`: "level substitution, whose level mark is younger" and "its walk is busy: refused before the mark is
  taken". `lf-lsubst-next` takes no mark, and nothing before the mark asks whether a walk is busy (`walk-budget` tests the fuel only).
- `docs/development/FORTH_LIBRARY.md:1578`: `lf-rmemo-kept` as a caller of `cell-pair!`; now `lf-rmemo-stamped!`.
- `tests/ratchets/duplicates-baseline.ratchet:286`: an entry for `lf-open-skip?`.

### L5. The audit's set of reached terms is now what `duo-met?` does (reuse; a plan row is enough)
`src/kernel/mixed-level-substitute.fs`, `lf-mls-set-hooks` to `lf-mls-forget`

After this branch the list, the hash table, its two hooks, the marking, unlisting and clearing serve one caller, `mixed-signature-audit`.
The branch brings a library for "the pairs of nodes met" into the same file through the memo. About fifteen words become

    : lf-mls-mark ( index -- seen? outcome ) 0 lf-mls-met duo-met? ;

with `duo-empty` at the start and `duo-free` in the teardown. Not tried. The set is older than the branch, so a plan row will do.

## Finding, range (b)

### L6. The runtime still builds by text what `member-colon` now does
`src/rt/heap.fs:110-113`

`heap-field` makes "the context's address plus an offset, in place" from a text through `gen` and its own `[defined] opt:` test. `context.fs` now has
exactly that word, private. Repair, tried with `member-colon` made public (`lf-lib`): `tests/rt/heap.fs` passes and `words-in-place.fs` counts
the same 1,583 words, each like its own code.

    : heap-field ( addr "name" -- ) context-offset member-colon drop ;

Three lines and one use of text evaluation go away, and there is one way to say it.

## What was asked, and what I found

| Question | Answer |
|---|---|
| Level substitution and instantiate as one pass | One walker for instantiate, instantiate_rev, scope, abstract and levels; the per-node decision that was written twice is there once. Good. |
| Recursion and stack use | No recursion on the return stack. A failure takes the walk's cells back to its base, and a binder's depth with them (fault caught). The recorded test goes 100,000 deep. |
| Rollback | A refused build gives back the terms, levels and references. An image kept by an unstamped call can be found by no later call (number in the key). |
| Nodes as keys in place of identities | Sound while no node goes during a call. I followed the callers (open, instantiate, shift, nested inductive types, levels): inner rollbacks go only to marks younger than what is kept. |
| "Live" beside the term | A column starts at zero and new units are zeroed; identities never repeat; the floor is set again when the caches are emptied. Dead and older terms still go to the memo. Two faults of mine there were caught. |
| Tables' growth | Load at most one half. Room is made before the search. A heap that refuses at either block changes nothing. L2 is the exception on the way down. |
| Cost of emptying | 20,000 times one entry and `duo-empty`: 1.2 ms on a new table, 3.5 ms on one of 2,048 slots (`gforth-fast`). |
| Gforth 0.7.3, not run by the author | All eleven changed test files pass on 0.7.3, on `gforth` and on `gforth-fast`. |
| Verdict version and snapshots | Raised to 11 with its row and v11 snapshots; read only, not probed. |
| (b) Where a use is a call (0.7.3) | `member-optimizer` gives 0 and `in-place` drops it; `tests/lib/context.fs` passes there. |
| (b) A member moved with the main context | The code reads `lf-context` at each use; tested. |
| (b) The guard's exception | It covers the whole file `context.fs`, not one word. A wrong body put in place there passes the guard, but `words-in-place.fs` finds it, as the comment says. `in-place` in a kernel file and `evaluate` in `context.fs` are refused. |
| (b) Room in the dictionary | `src/main.fs` in 8 MB leaves 1,507,642 bytes; 1,765,298 before. The commit costs 258 KB. No finding, but there is not room for many more such steps. |

## Faults I planted

Range (a), 18, run through `scripts/gforth-strict.sh`: 11 caught. Seven not: the three of L3; `lf-lmk-sync` (M1); and three that change nothing a
caller can see (a negative fuel, which the root's admission has refused already; the memo not emptied by `lf-open-reset`; `lf-rmemo-end` left
out for an unstamped call, which only moves a count).

Without the wrapper a run whose heap was damaged ended with status 0. The wrapper reports it; call test files through it.

Range (b), 7, six caught: `in-place` in the kernel and `evaluate` in `context.fs` (guard), a wrong body for another word, one word more in a member's
body (`words-in-place.fs`), the use's `drop` left out, a 0 given for the code (both tests). The seventh, `member-optimizer` named in a kernel file, passes
the guard: harmless, since it only makes a word and cannot put it in place.

## Reuse

Searched: `LIBRARY_WORDS.md`, `FORTH_LIBRARY.md`, `src/` by name and shape for pair-keyed tables, reached sets, "node still has its identity",
binary-node rebuilding and context-relative names. `check-duplicates.py`: none new or grown. `check-lib-callers.py`: every library used. The new words
of `duo.fs` have a caller (`replace-memo.fs`), and the memo's own table code is gone in favour of the library. Open: L5 and L6.

## State and re-entrancy

No new `VARIABLE`, `VALUE` or table written after loading. New state is in context members: `lf-mls-builder`, `lf-mls-memo`, `lf-live-column`, and
fields of `lf-caches` and `lf-lsubst-job`. Each has a teardown. `lf-lsubst-scoped` is reset by every `lf-lsubst-use`, so it cannot outlive its call.

## Forth style

`forth-metrics.py --words 10`, range (a), 7 files: 420 words; 66 % of one or two lines, 32 % of three to five, 5 words of six to ten, none longer, none
without a stack comment. The longest, `lf-mls-first` (10 lines, a `case` over tags), `lf-open-leaf`, `lf-lsubst-first` and `lf-lsubst-target` are dispatches and older than
the branch. The new words are short and well commented; `duo.fs` uses locals where three or four values stay live, as the file did before. Range (b): no word
over four lines. No style finding beyond the above.

`check-portable-forth.py` and `check-layers.py` pass. `check-forth-quality.py --strict` reports only commits without a logged review.

## Run and not run

Run: the eleven changed test files of (a) on three hosts; `tests/lib/context.fs` (1.0, 0.7.3), `words-in-place.fs`, `check_log_isolation.py` and
`tests/rt/heap.fs` for (b); probes for M1, M2, L1, L2 and the lost blocks; 25 planted faults; the static checks above.
Not run: any suite, the author's own planted faults, coverage, `elab` or `check` on real files, comparisons with Lean, and the speeds in ADR 0033 and KERNEL_SPEED section 20.

## Answered

Range (a), by the author, 2026-12-28, in 61ec60001 and the commit after it, which no reviewer has seen. Range (b), L6, belongs to branch `tr-native` and is answered there.

- **M1** taken as proposed; fault `tc-lsubst-no-sync`.
- **M2** taken as proposed, with the case as a test (`tests/lib/duo.fs`); fault `tc-duo-more-keeps-table`.
- **L1** taken: `lf-mls-reset`, with a test that throws inside the walk; fault `tc-mls-reset-busy`.
- **L2** taken as proposed; fault `tc-duo-empty-count-first`.
- **L3** taken: a cut of one entry, and a context made, used for 3,000 nodes and freed; faults `tc-duo-cut-not-one`, `tc-mls-memo-lost`, `tc-mls-frames-lost`.
- **L4** taken, all five places.
- **L5** is plan row 9.4.9zzzc1.
