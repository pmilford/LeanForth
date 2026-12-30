# Trust review of tr-lookups, 1a1c7e752..9754c1cfe

2026-12-30, independent reviewer (Claude Opus 5.6); I wrote none of the change. Read-only: all probes ran in private copies, now
deleted. Question: can a look-up now return a result that belongs to another key, an earlier declaration, another universe or
context, a freed or grown table, or a run that was rolled back?

**Verdict: GO.** No look-up returned a wrong or stale result, nothing false was accepted, nothing was lost. Findings: 0 high,
1 medium (a gap in the tests, not a fault in the code), 3 low. This is an AI review; it does not replace the owner's gate.

## Findings

**K1, medium: no test notices when the second cell of a key is compared only in part.** `src/lib/memo.fs:207` (`memo-second?`),
`:210` (`memo-seek`). I planted two faults in a private copy:
- the second key cell compared by its low 32 bits only;
- the hash alone deciding, so that two keys with the same 64-bit hash are one key.

Neither was noticed by `tests/lib/{memo,sparse,hash32,htab-counted}.fs`, by `tests/core/{check-declaration-ndjson,
session-refusals,session-random,env-session}.fs`, or by the JSON reports of five exports (init-slice, nested, inductive,
whnf-slice, sharing). These are the faults that would accept a wrong proof: the pair caches of `src/kernel/caches.fs` keep "equal"
under two node identities. The same fault in the *first* cell is noticed by `memo.fs`. The planted faults of `tr-lookups.toml` drop the
second cell altogether, which is easier to see. The shipped code compares both cells whole, and is right.
The first fault needs identities that differ by a multiple of 2^32 (a very long run; or an input node, whose identity is
negative). For the second, two keys with one hash are easy to write down, (k1, k2) and (k1+1, k2 - hash-golden), but I see no way
to reach them with the small identities of a run.
*Repair:* two lines in `tests/lib/memo.fs`, and the two faults in `tr-lookups.toml`. I ran these lines: they pass on 9754c1cfe,
the first fails with the first fault, the second with the second.
```forth
\ in a memo `two` of two key cells and one value cell
: high-twins ( -- n ) 0 1000 1 do 5 9 i 32 lshift + two memo-at if 1+ then loop ;
T{ 1 5 9 two memo!  high-twins -> outcome-ok 0 }T
T{ 6 9 hash-golden - two memo-at -> 0 }T        \ the same 64-bit hash as 5 9
```
(One key `9 + 2^32` is not enough: it starts at another slot and never meets the entry.)

**K2, low: a borrowing context can now write into the lender's leaf array.** `src/core/terms.fs:888` (`lf-tleaf-unlisted`), `:763`
(`lf-tview-lendable?`). Before, all three tables of a borrowed view were frozen and `htab-remove` refused. A sparse array has no
such lock. I let a second context share the input with `lf-feed-shared` and called `lf-tleaf-unlisted` there: the lender's array went from 8
leaves to 7, while its table by fields kept 8. No product path does this: a borrowed view refuses a session, and only a session
goes back. But `lf-tview-lendable?` does not ask whether the *borrower* already has a session, so the protection rests on the order
in which the feed calls things. The effect would be a leaf that is no longer valid, a refusal and not an acceptance.
*Repair:* add `lf-term-session? 0= and` to `lf-tview-lendable?`, with a test; or say in the comment at `:733` that this rests on the
session being refused.

**K3, low: two comments are no longer true.** `src/cli/check-run.fs:206` says that each watched pair "changes when a record is made
there". For the array's two parts that is false when the new leaf falls in a page that exists. The watch as a whole still sees it, since every
new leaf raises the count of the leaves (`ck-leaves@`), which is watched too. `src/lib/memo.fs:101` says `memo-probe` holds the key of `memo-at` and
`memo-claim`; `memo-at` no longer writes it.

**K4, low: `sparse.fs` does not state its limit.** `src/lib/sparse.fs:77` (`sparse-paged`) keeps the number of a page's first element
in 32 bits, unchecked. With 2^32 elements (16 GB, 2^28 pages) the number wraps to 0 and the page is the page of zeros. It would take a
leaf in every page that the checker's 32-bit term numbers allow, so I do not see it reached. *Repair:* one sentence in the header, or refuse (`full`) there.

## By reading

- **Another key:** `memo-seek` compares whole cells; the hash only chooses where to start. For keys of one and two cells the hash from the
  stack is that of `memo-hash`, which growth uses, so no entry is lost when a table grows.
- **Growth in the middle:** `memo-short-claim` grows first and searches after; nothing between the search and the entry changes the table (the
  admit hook only asks the meter). The callers in `caches.fs` store the value at once.
- **Earlier declaration, context, universe:** what the keys are has not changed: node identities that are never given twice,
  and the check that a kept value still has its identity (`lf-kept-node?`), which `memo-short-at` still asks.
- **Sparse array:** every unit is zeroed when it is claimed, so memory that the heap gives back dirty is never read. A refusal of the heap leaves only zeros.
- **Rolled back:** a leaf taken back is set to 0 in the array before its entry goes.

## What I ran

At most two processes at a time, except for a few minutes in which a third of mine ran by mistake. Engine: gforth-fast 1.0.2.

1. **Memo against a plain list,** 60 rounds of 6,000 random operations, up to 561 entries, as Forth and as machine code: keys 0, -1, the largest
   and smallest cells, keys that differ only in high bits, keys with the same 64-bit hash, growth, clear, empty, cut, free, both hooks, a heap that refuses
   and gives dirty memory. 0 wrong. An earlier variant ran 400 rounds with small tables: 0 wrong.
2. **Sparse array against a plain array,** 50 rounds, 20.5 million reads, dirty memory, refusals (only 6 were met), copies, freed and opened
   again, indexes below 0 and past the end; both ways. 0 wrong.
3. **The checker with every look-up watched.** In a copy, each question for a leaf was compared with a search through all leaves (up to 3,000 leaves;
   above that, that the entry names the node), and each memo look-up with the general way and with the key in the entry. 472 runs over exports of `tests/`,
   with one worker and with three, some of them as Forth: 0 wrong. The first try reported a few differences with several workers: my own probe
   shared one key between them; with that repaired there were none. `check --olean Init.Prelude` with `--session`, with `--jobs 1`, and with
   `--session --no-machine-code`: 2,287 accepted, 1.57 million questions for a leaf each time, 0 wrong.
4. **Rollback:** the random session test with another seed and 2,500 steps, some short of fuel or heap, and *all* nodes compared after every step
   (558,832 comparisons), both ways. 0 wrong.
5. **Wrong proofs:** 32 generated exports, 10,907 declarations in random order out of 35 kinds: the same proof under a right and a wrong statement, universes
   exchanged or not declared, the same body under other binders, unfolding, uses of a refused theorem. Run as machine code, as Forth, with
   `--jobs 3`, and with `--fuel 40`. No wrong one accepted in any; every right one accepted except where the fuel ended.
6. **Altered real exports:** 120 files with 1 to 30 random changes, some with little fuel or memory. The JSON declarations, verdict, reason and fuel, were
   the same before and after the change in 120 of 120, and as Forth in all those compared (every third file). Against a copy with *all caches off*: of 36,225 declarations none was accepted with caches and
   refused without; one (`sharedAndU`) ran out of fuel without them, as it needs sharing.
7. **Lean files:** 84 declarations added by code, 36 right and 48 wrong: Lean, `elab`, and `elab --no-machine-code` agree on all.
   A theorem put in with Lean's kernel check turned off is refused by `--final`, `--kept --jobs 2` and `--trust-imports`. `warm`: nine attempts, right and
   wrong in turn, each judged as alone; after an attempt stopped by the time limit a wrong one is still refused (the right one ran into
   my limit of 8 seconds there).

## My planted faults

| Fault | Tests that notice | The five exports |
|---|---|---|
| second key cell by its low 32 bits | none (K1) | no |
| hash alone decides | none (K1) | no |
| first key cell by its low 32 bits | memo | no |
| search before growth | memo | yes |
| `memo-at` asks only whether the table is live, not the entries | none; no way to reach that state | no |
| new units not zeroed | sparse and four in `core` | yes |
| a page entered though the heap refused it | sparse, session-refusals | no |
| always a new page | sparse and four in `core` | yes |
| array not freed with the view | none of the eight; a leak, not a wrong answer | no |
| a new leaf keeps an old entry | none; the caller refuses a second entry first | no |

**Would the comparison of 980 exports have shown them?** I tried five exports, not the 980. It is likely to show what goes wrong in ordinary runs
(growth, zeroing, pages). It cannot be relied on for K1, for refusals of the heap, or for rollback: `check` of an export
opens no session. For those the unit tests and the session tests are the evidence.

## Not looked at

Hosts with 32-bit cells; Gforth 0.7.3; the speed, and whether chosen keys can make look-ups slow; Mathlib-size inputs and identities above 2^32 in a real
run; `duo.fs` beyond reading that its hash gives the same value as before; how `warm` behaves when two are used at once.

## Answers (30 December 2026)

| Finding | Answer |
| --- | --- |
| K1 | Done. `tests/lib/memo.fs` has both of your lines, and a third that shows that the two keys have one hash. Planted faults `memo-second-low-half` and `memo-hash-decides`: both caught. |
| K2 | Done as you propose: `lf-tview-lendable?` refuses a context with a session. It is asked once when a worker borrows, not in a hot path. With it no borrowed view ever has a session, and only a session takes a leaf back; the comment at `lf-term-borrow` says so. Test in `tests/core/session-refusals.fs`, fault `tview-lent-to-session`, caught. `lf-tleaf-unlisted` called by itself, as in your probe, still writes: it is an inner word and checks nothing. |
| K3 | Both comments put right. |
| K4 | The limit is stated in the header of `sparse.fs`. No refusal: a test of it would need 16 GB. |

Found while answering: the fault `tleaf-frozen-ignored` also took away the growth of the table by fields, so its test ran until it was
stopped and showed nothing about frozen tables. It now ignores the refusal alone, and the test fails in one second.
