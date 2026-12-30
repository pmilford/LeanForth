# Forth review of tr-walk: the fast walk through module files

Range reviewed: `e86a41214..f285eb754` (merge base with tr-batch-4 .. head of tr-walk; four commits, `src/rt/region.fs`, `src/lib/native/{labels,regs}.fs`, `src/cli/machine-code.fs`).
Findings: **7: 0 high, 1 medium, 6 low.** Verdict: **GO WITH CHANGES** (M1; the low ones as convenient).
Reviewer: independent Forth reviewer (Opus 5.6). Hostile files and the agreement of the two forms belong to the trust reviewer; I tried them only as far as the Forth asked for it. An AI review does not replace the owner's approval.

## Medium

### M1. No test notices when the fast form takes nothing
`src/rt/region.fs`, `read-walk`, `other-step`, `ctor-step`; `tests/rt/region.fs`, `tests/rt/region-both-ways.fs`.

The two forms are compared by their results only, and the definition stands behind the fast form for everything. So a change that sends objects to `object-step` for no reason passes. Two planted faults of mine, both missed by both files:
- `at-obj rc@ if other-step` -> `true if object-step`: every object goes to the definition (137 of 137, 49 of 49, 154 of 154 of the fixture's three parts);
- `tuck u< if drop other-step` -> `tuck u> 0= if drop other-step`: constructors whose fields end where they end, that is without scalars, are left (26, 35 and 54).

The branch exists for speed (28 of 109 G instructions), so this is what a later edit can lose unseen. It can be counted without touching the source, since only the definition runs the record's object action:

```forth
variable left   \ objects that read-walk left to the definition
: settle-counted ( w o -- w ) 1 left +! settle ;
: left-by ( rd -- n ) ['] settle-counted over walk-object-xt !  left off  read-walk drop  left @ ;
```
Run at this head on the fixture's parts: 0, 0 and 3 objects. Put these numbers into `region-both-ways.fs` (its `reading-made` gives the record), with a made file that ends in an empty array (24 bytes left: 1), and plant the two faults above.

## Low

- **L1. `source-files classes-kept` can be filled too early.** `src/cli/machine-code.fs:74`. A class depends on `checkers-last#`; a class asked for before `checker-loaded` would stay wrong afterwards. Nobody asks so early today (only `machine-code-made`, the last word of the
  three files in `src/load`). One word makes it sure: `memo-clear` in `checker-loaded`.
- **L2. Names that exist are written out as offsets.** `src/rt/region.fs`, `ctor-taken` (`walk-next @ cell+`) and `ctor-fields-end` (`ctor-num-objs 1+ cells +`). `object.fs` has `ctor-obj-cptr` (:158) and `/ctor` (:129), used by the definition: `at-obj ctor-obj-cptr` and
  `dup ctor-obj-cptr swap ctor-num-objs cells +`. Being macros and constants they cost nothing.
- **L3. `not-plain` is a number and reads like a flag.** `region.fs`, `plain-capacity`: `if drop not-plain then not-plain umin`. `past-any-file` would say what it is. The definition has the same limit as `48 rshift` in `elements`; one constant for both, since the document says that
  they are one.
- **L4. `2 pick` in `fields-moved`.** Three items and one PICK in the hottest loop. `third` is Gforth 1.0's and no word of `src/` uses it, so either the end kept on the return stack (`>r begin r@ over u> while field-moved repeat drop r> drop`); measure, and else a comment with the reason.
- **L5. A comment that is true only one line later.** `other-step`: "(An array's and a string's fixed part is inside.)" stands above the word, whose first line is what makes it so. Say "less than an array's or a string's fixed part left: the definition".
- **L6. `tests/rt/region-both-ways.fs`:** `image` has 8192 bytes and `altered` moves the file there unasked: a larger fixture would overwrite the dictionary. An `abort"` in `part-tried`. And `seed` hides Gforth's own, which prints two lines of warning in every run on 1.0.2.

## What was asked

- **Readable?** Yes. The comment above the fast form says what is taken, what is left and who refuses; words are short, a branch each. Stack comments: read through one by one for the walk, the views and `labels.fs`, all true. `far-field`, `field-moved`, `ctor-taken` are the ones to read with a pencil.
- **State.** `checkers-last` and the kept classes are one record in the dictionary, written while the program loads (`checker-loaded`, `machine-code-made` in `src/load/*.fs`), before any context: allowed by rule 4a. Processes made later have their own copy. After an error in the middle of the
  translation what is kept is still right, since a file's number and path do not change; what finds no room is searched for again, as the comment says. In `region.fs` there is no new global; a refused read frees its views as before.
- **Portability.** `region.fs` is plain Forth. The object map is read and written by bytes by the same words and never stored, so byte order does not matter; the marks need cells of 8 bytes, as the format itself. No unaligned access. `region.fs` and `region-both-ways.fs` pass on Gforth 1.0.2
  (gforth, gforth-fast) and 0.7.3. For ARM64 the walk needs nothing; the label rule is one of `regs.fs` and `labels.fs`, and has no x86 in it but the name r13.
- **The label rule.** `label-memory` is noted when a label's state is, each later jump is brought to it by `stack-settled` (a `lea`, so the flags live), and code behind a jump begins with it. Labels reached at different depths come out right, since the pointer is moved by exactly the difference. Tried:
  1,200 random words in three files, their branches leaving different numbers of items at the label where they meet, with loops around and between them and 40 items below, each on 8 inputs as Forth and as machine code: all translated, 0 different.
  The branch's own two faults: the first makes the translation end in a memory fault (code -9) with these words, the second leaves nothing translated (0 of 400) and so no wrong code in use.
- **The fault listed as equivalent** (`walk-fixed-part-unasked`): it is. With 8 or 16 bytes left any array (24 and more) or string (32 and more) is longer than what is left; with 24 left the array's two cells are inside the file. The condition keeps a read inside the buffer, and no test sees that. The words in
  MODULE_FILES.md say so rightly.
- **Tests for each condition.** Each has a planted fault and a case, but for M1. Of eleven faults of my own in `region.fs`, six were caught by results; two are M1's; three change nothing that is seen (an object that ends exactly at the end goes to the definition; 2^60 in place of 2^48; one that I wrote so that it does
  nothing).
- **Documents.** MODULE_FILES.md, "The walk, and its fast form", agrees with the code in every row of its table; RUNTIME.md needs nothing. The instruction counts I did not measure.
- **Baseline.** `tests/forth-quality-baseline.json` and `tests/ratchets` are identical to tr-batch-4's at the merge base.

## Reuse

Searched `LIBRARY_WORDS.md`, `src/lib/bits.fs`, `memo.fs` and `src/` for bit maps, masks and walks. The kept classes use `memo.fs`. The object map leaves `bit@` and `bit-on` of `bits.fs` for a map by bytes with a table of masks: justified, since the table answers "at no cell" in the same step, and the only place that
does it. `region-forms.fs` takes two words out of `region.fs`'s test for both files. The fast form repeats the definition's conditions on purpose, and the document says why. `check-duplicates.py`, `check-lib-callers.py`, `check-layers.py`: clean.

## Forth style

`forth-metrics.py`, 4 files: 265 words, 80 % of one or two lines, 19 % of three to five, none longer, none without a stack comment, no line over 90 characters. `region.fs`: 159 words, 88 % of one or two lines, 11 deep shuffles in the file. Style findings: L2 to L5.

## Not run

No suites, none of the author's faults but the two of `labels.fs`, no Mathlib import, no time or instruction measurements, no ARM64. The memory read at a buffer's very end was reasoned, not tried with a guard page. The author's 30,000 altered files ran on each of three hosts, as Forth; the run of the two region tests as machine code was not repeated.
`test_native.py` ran once at this head: 8 tests, OK.

## Row for docs/development/forth-reviews/LOG.md

| 2026-12-29 | `e86a41214..f285eb754` (branch tr-walk) | the fast walk over module files, the object map by bytes, the stack pointer's place at a label, a file's class kept: src/rt/region.fs, src/lib/native, src/cli/machine-code.fs | independent Forth reviewer (Opus 5.6): 1,200 random words with branches of unlike depth both ways, 13 planted faults, three hosts | REVIEW-walk-forth.md | **GO WITH CHANGES**: no test notices when the fast form takes nothing | 7: 0 high, 1 medium, 6 low; open |

## Answers (29 December 2026, commits 0f87bee84 and 4ebd61ac4)

| Finding | Answer |
| --- | --- |
| M1 | Done, with the reviewer's count, in `region-both-ways.fs`: 0, 0 and 3 objects, and 1 for a file that ends in an empty array. Faults `walk-all-to-definition`, `walk-plain-to-definition`. |
| L1 | Done: `checker-loaded` empties what was kept. |
| L2 | Tried and not kept: by those names `import Mathlib` took 80.93 to 81.16 G in place of 80.64 (counted, same hour). A comment says so. |
| L3 | Done: `past-any-file`, one constant for both forms. |
| L4 | Tried: the end on the return stack needs a word of its own (`macro:` refuses such a body) and cost 84.06 in place of 80.67 G, as plain Forth 179.8 in place of 173.4. `2 pick` stays, with the reason. |
| L5 | Done. |
| L6 | Done: the `abort"`, and `drawn` in place of `seed`. |

# Second look, 29 December 2026: the changes only

Range: `f285eb754..67de9f2c2`. Findings: **2: 0 high, 0 medium, 2 low.** Verdict: **GO.** Neither low one needs another full run.

**The answers.** M1: done; the counts are 0, 0, 3 and 1, and both of my faults are caught now. L3, L5, L6: done. L2 and L4: tried, measured, dropped, each with the reason beside the code; I accept both and did not repeat the measurements. L1: done in the code, without a test:

- **S1 (low). `checker-loaded` empties the kept classes, and nothing tests it.** No user's run reaches the case, so it does not hold up the merge; but the rule asks for a test of each changed word, and this one costs four lines. For `tests/cli/machine-code.fs`, before "How many words that is"
  (run: passes at this head on gforth-fast 1.0.2, fails when `memo-clear` is taken out; that is the fault to plant):

  ```forth
  \ checker-loaded forgets the classes found before it: they are of the files loaded until then.
  : last-again ( n -- ) source-files checkers-last# ! ;
  T{ source-files checkers-last# @  ' see now-class drop
     classes-found 0> checker-loaded classes-found  rot last-again -> true 0 }T
  ```
- **S2 (low). A stale word in a message.** `tests/rt/region-both-ways.fs`, `file-tried` still prints "not walked alike: seed N"; the variable is `drawn` now, and the header says `N drawn ! altered`.

**The odd base address** (`based-it`, `region.fs`). Sound: one word for one check, a refusal of its own at the end of the table (`#refusals` 12, still clear of `io-throw`), before the walk and so for both forms, and for each dependency when that was read. Tests for an odd base, one between two cells, one at a cell
that is taken, and the trust reviewer's file.

**The Nat not above 0** (4ebd61ac4). Sound: `int-shaped?` is the old check, `nat-shaped?` adds the sign and reads it only of a big number. All callers looked at: in `module-parts.fs` the mdata value of tag 4 (`DataValue.ofInt`) is the only one that may be negative, and it has the old check; literals, bound variables, projections, the numbers of a name
or a level, places in a Substring, and the comparison (`compare.fs:129`) want a Nat. Tests for signs -1, 0 and 1, a String and a scalar, and for an Int in two modules.

Both refuse files that were taken before, so they change what is read: by AGENTS.md, "Review gates", they belong in the plain-language summary that the owner approves. MODULE_FILES.md and BEYOND_LEAN.md state them.

**Run:** `region.fs` and `region-both-ways.fs` on Gforth 1.0.2 (gforth, gforth-fast) and 0.7.3; `machine-code.fs` and `module-export.fs` on gforth-fast 1.0.2; all pass. The nine new faults and three with changed texts: 12 of 12 caught, on a clean baseline. Every fault of the four changed source files has its text exactly once. Metrics: no
word over five lines, none without a stack comment; duplicates and the quality baseline unchanged. **Not run:** suites, imports of Mathlib, instruction counts, the count of 57,979 base addresses.

## Answers to the second look (29 December 2026)

| Finding | Answer |
| --- | --- |
| S1 | Done: the reviewer's test in `tests/cli/machine-code.fs`, and the fault `classes-kept-over-the-checker`. |
| S2 | Done: "drawn". |
