# Review: constants without text, module files and seeds read faster (branch tr-speed-7)

Range reviewed: `45dc3d324..a393dcf5a` (branch tr-speed-7, with tr-speed-6), and `a0abc5453..72142d4dc` (branch tr-batch-3: `same-file?` for Gforth 0.7.3).
Findings: 0 high, 0 medium, 5 low. Verdict: **GO WITH CHANGES** (none of the five changes what a run gives today).
Reviewer: independent Forth reviewer (Opus 5.6, high effort). An AI review does not replace the owner's approval where the review gates ask for it. Whether the direct way can let through what the text refuses is the other reviewer's question; I met nothing of the kind.

`45dc3d324` is not an ancestor of `a393dcf5a`. A two-dot `git diff` therefore shows 17 lines of `OWNER_DECISIONS.md` as removed: they came to `main` later and stand in tr-batch-3. Nothing was lost.

## Findings

**L1. A refused piece still writes into the reader's record.** `src/import/pieces.fs:65, 69, 88, 97, 103, 108, 112, 126`.
`record-begin` refuses while a handler runs, so that the handler's record stays as it is. The plain stores behind it (`bvar-index !`, `binder-info !`, `let-nondep !`, `proj-idx !`, `const-tuple !`, `name-part 2!`, `literal-text 2!`) do not ask the outcome.
Case: in a stage with `export-busy` true and 5 in `bvar-index`, `9 77 st piece-bvar` gives invalid, and the field is then 77. No caller does this today (the bridge gives pieces outside handlers), and the answer stays a refusal. The header promises only the refusal, so the harm waits for a later caller.
Repair, tried in my copy for the five one-cell fields (`two-ways.fs` passes); the two pairs need the same with `2!`:

```forth
\ A number or flag of the record: x into the slot, unless refused before.
: slot-in ( outcome x slot -- outcome ) 2 pick ok? if ! else 2drop then ;
  ...  kind-bvar x record-begin  u x export-record bvar-index slot-in  ie expr-family x piece-given ;
```

**L2. The step on a base compares nothing for constants with levels.** `tests/bridge/two-ways.fs:53-55`.
`both` gives the outcome of the fresh stage only. I printed the other one: 7 of the sound cases are refused on the base when the step is sealed, because they name constants that the base lacks (`c`, `b`, names made of numbers, the empty name). The step is then given back, and two empty steps are equal. Both cases with a list of levels are among them, and a list is the one piece that is built in several calls. The fresh stage does compare them, and `make test-two-ways` compares real steps, so this is a gap of the unit test only.
Repair: put `s" c" nm none type0 cval 0 axiom-val 0 decl ci` into `base-body` beside `a` (tried: both level cases are then accepted on the base), and let `both` give both outcomes, so that a case cannot turn empty unseen.

**L3. The last cell before the end of a module file is not tested on the fast path.** `src/rt/region.fs:277` (`plain-next?`).
My fault `over walk-end @ 8 + u> 0=` survives `tests/rt/region.fs`: the planted fault there takes the whole test away, and no case ends one cell short. The code is right. One line closes it (tried: passes, and fails with the fault):

```forth
T{ img-reset 0 2 ctor-start root! 7 cell, 0 refused? -> true }T   \ one cell short of its fields
```

**L4. A memo's hash that reads only the first cell of a key is not seen.** `src/lib/memo.fs:118`.
Two faults, `memo-mix unloop exit` and a step of `2 cells`, survive `tests/lib/memo.fs` and `tests/lib/htab-counted.fs`. Answers stay right, but keys that share their first cell all collide, and the kernel's caches have keys of 2 and 3 cells: a silent loss of speed in the loop that this branch rewrote.
Repair: in `htab-counted.fs`, beside the 500 keys with high bits, 500 keys of two cells that differ only in the second, with the same bound on the slots compared; and a planted fault.

**L5. The library page still names `memo-hash` as the hottest caller of `cells-each`.** `docs/development/FORTH_LIBRARY.md:1719` and `1733`.
It has a loop of its own since `81331b42c`. Take it out of the list and of the count of callers ("six"), keep the measurement as the reason for the loop, and point to KERNEL_SPEED section 18.

## What was asked, and what I found

| Question | Answer |
| --- | --- |
| Checks taken out with a call: module files | None lost. `read-walk` against the old `region-walk` on 6,000 files damaged at random (sizes, counts of fields, pointers, header bytes; 3,000 of the main part, 3,000 of the private part with its dependencies): same refusal, or same buffer and same object map, each time. 1,206 were read, 4,794 refused |
| Checks taken out: seeds | None lost. `skim-next` against `skim-line` over 60 damaged seed texts, some with a short line limit: 1.5 million line readings (both ways together), no difference in number, outcome, hash or line count |
| `reader-held` without the asks of `reader-line` | Right: it answers only under all three strict rules, under which `reader-line` changes nothing; the limit is asked; the rest goes to `reader-line` |
| A list of levels left open by a refusal or a THROW | Harmless: the next step on the same stage is accepted, as by text. A list begun again starts empty |
| Busy mark after a THROW in a handler | Given back by `busy-call`, the same word for both ways |
| Text and direct: one description or two? | One walk and one set of handlers. Two tables in `/taker`'s order are kept by hand; exchanging two entries in either is caught |
| Term reads in place | `if`/`else` in place of `exit` is right for a word compiled into its callers. `'` and `[']` on them still give a word that can be run |
| `htab-same` removed | No other user |
| `--final` by text | Set while the command line is read, asked at each step; real run made, status 0 |
| Gforth 0.7.3 | `two-ways`, `region`, `seed-open`, `memo`, `htab`, `bytes` pass. On the joined head `c6886079f` the six changed files I loaded print nothing |
| `548ca18ea`, `72142d4dc` | Right. `tests/lib/process.fs` passes on 1.0 and 0.7.3. `pre-tier.sh` says so plainly when 0.7.3 is not there |
| My earlier V2, V4 and W1 | Closed: the stream is asked again once open; `--results` is asked again when the folders are there |

## Planted faults

All 7,782 planted faults of the branch still fit their line exactly once. Of my own, caught: two exchanges in the takers' tables, the names of a binder and of a let lost, a pointer taken as it is, a pointer to nothing accepted, `J` counted as one body, every second cell left out of `cells=` (by `memo.fs`). Not caught: L3, L4 (two). Three more changed nothing that can be seen and are no gaps: the record not reset before a piece (every field the handlers read is set), the binder's code cut to two bits (a wrong code is refused before), a refused constant that still begins its record. Two were badly aimed (one asked no question, one ran `memo.fs` for a hash that only the counting test could see).

## Reuse

Searched: `LIBRARY_WORDS.md`, `FORTH_LIBRARY.md` and all of `src/` for UTF-8 asks, `u>decimal`, `nat>decimal`, `ndrop`, a space at a text's end, cell comparison, folds over cells, stream asks. The new words use `ref-in`, `name+`, `flag>outcome`, `u>decimal`, `ndrop`, `outcome-first!`. `space-at-end?` is `ends-in-space?` without its ask for an empty text, which the letter before it has answered. `memo-hash` writes `cells-each` out, with the reason beside it. `check-duplicates.py` and `check-lib-callers.py` pass; I read the new groups in the baseline and agree with their reasons. No finding.

State: `bx-taker` and `bx-stage` are in a context record and are let go after a THROW. `skim-steps` is written only while loading. No new module-level state.

## Forth style

`forth-metrics.py --words 10` over the 13 files: 1,557 words, 74 % of one or two lines, 24 % of three to five, 8 longer (the longest 8 lines), none without a stack comment. `pieces.fs`: 28 words, none over five lines, 16 with locals, which suit words of four to six inputs. `swap stage-export dup export-record` or its like stands in six words; a `stage-record ( stage -- export record )` would shorten each. That is a suggestion, no finding.

## Run and not run

Run: the changed tests on Gforth 1.0 and those named above on 0.7.3; the probes and faults above in private clones; `check-duplicates`, `check-lib-callers`, `check-portable-forth`, `check-layers`; `elab` and `elab --final` on one small file (two theorems accepted, status 0). `check-forth-quality.py --strict` asks for the log rows of the range.
Not run: the tiers, `make test-two-ways`, `two-ways-mathlib`, `gforth-fast` for the probes, any measurement of speed.

## Answered

By the author, in the commit after this review on tr-batch-3, which no reviewer has seen.

- **L1** taken: `slot-in` for the five one-cell fields, `pair-in` for the three pairs. The test fills the record with a pattern, gives all 16 kinds of piece while a handler runs, and compares the record byte for byte. Faults `pieces-slot-after-refusal`, `pieces-pair-after-refusal`, `pieces-info-after-refusal`.
- **L2** taken, in another way: the base has every constant that a sound case names, and the last answer of `both` is true only when the base gave the outcome of the fresh stage. So all sound cases are now accepted on the base, and one that turns empty fails.
- **L3** taken, the line as written. Fault `region-plain-end-one-cell`.
- **L4** taken: 500 keys of two cells that differ only in the second. Fault `lib-memo-first-cell-only` (the step of `2 cells`).
- **L5** taken.
