# Review of the joins of batch 8 (tr-batch-8, f6a595def), 2026-12-31

**FIX FIRST: one sentence on two pages (J1). No code has to change, and the repair needs no third look.** Then GO for the full run.
Range: `0896cc020..f6a595def`: the hunks that differ from both parents, 2350d7f1f, bb2da3a65, f6a595def, and all of e7b019d25. **0 high, 1 medium, 4 low.**
Opus 5.6, a fresh reviewer; an AI review, which does not replace the owner's yes.

## Medium
**J1. docs/user/LF_TEXT.md:557: the integrator's sentence is right in what it says, but its list is not complete.** It says that a name is not compared "where Lean text or a form of the file gives the name". A third giver is left: `variable`.
```
def dbl Nat explicit: n Nat := n 2 * end dbl
variable Nat Nat → explicit: dbl end variable
theorem t  5 dbl 11 = explicit: h  5 dbl 11 =  := ' h  end t
```
`elab`: status 0, `t: accepted`, `proved: ∀ (dbl : Nat → Nat), dbl 5 = 11 → dbl 5 = 11`. So `5 dbl` reads as the file's function (10) and is the variable applied to 5: the same fault as 9.4.10m. **`convert` writes it too**, "translated in full",
from `variable (dbl : Nat → Nat)` / `theorem t (h : dbl 5 = 11) ..`. A `def` with `5 dbl` in its body does the same. The fault is older than batch 8, and no wrong theorem is accepted.
Only the note `dbl is not declared in this header: Lean or a `variable` of the file added it` tells of it; the line `Can change what the words after it mean` does not. The same page hints at it 6 lines further down (line 563, "A name of `variable` does not hide one of the library ..").
*Repair (pages):*
- LF_TEXT.md:557: "... where Lean text, a form of the file **or a `variable` command** gives the name: ... The report names each such text, **and under a declaration each name that `variable` added**; write `f 5 $` there."
- docs/design/LEANFORTH_TEXT.md:472-473: the same addition.
- docs/project/PLAN_DRAFT.md, 9.4.10m, "What stays": add it there, or as a row of its own: reader and writer should put the names of `variable` among the variables of the commands behind it.

The rest of the sentence was tried and is true: `by-lean[ obtain ⟨dbl, h⟩ .. ]lean` and a macro of the file that names `dbl`. Both are accepted with `5 dbl`, and both are named in the report (`by-lean[ (1)`, `lean[ (1)`).
To take out batch 7's "Do not give a variable of a pattern .." was right.

## Low
- **J2. src/text/open.fs:97, `mut` in `naming-words` has no test.** With `mut` taken out, all tests of tests/text pass; `have`, `rec` and `erased` are caught. The start value `false` in `lean-names-bound` (open.fs:104) has none either: with `true` the first name of such a text becomes a variable, and all tests pass.
  *Repair:* in tests/text/actions.fs beside `let rec some`: `do-lean[ let mut some := x ]lean 5 some do-run` is refused; and a fault `these-names let have mut rec` -> `these-names let have rec`. For the start value: `do-lean[ some x; let y := x ]lean 5 some do-run` goes (not tried).
- **J3. docs/design/LEANFORTH_TEXT.md:472 is behind e7b019d25:** "`do-lean[ ]lean` with a `let` or a `have` in it each of its names". Since that commit `erased`, `mut` and `rec` count too, and a constructor directly behind one of them. LF_PROGRAMS.md:143 has it right.
- **J4. A false refusal that came with N1's repair** (the reviewer's own patch has it too): "directly behind" passes over signs, so `do-lean[ have := succ n ]lean n succ do-return` is refused, though nothing is called succ there; by reading, `let ⟨some, k⟩` too. It fails closed, and `succ n $` goes.
  *Repair:* half a sentence in LF_PROGRAMS.md:143 ("the first name behind .., signs passed over"), or leave it.
- **J5. docs/development/forth-reviews/LOG.md has no row for e7b019d25 and the joins.** This review should be it.

## The three questions
**(1) The joins fit.** Each resolved hunk was read against both parents: Makefile, README, ADR 0036 and 0041, OWN_SEEDS, OWN_BUILD, FORTH_LIBRARY, LIBRARY_WORDS, LOG, PLAN_DRAFT, PROJECT_PROGRESS, LEANFORTH_PROGRAMS, LEANFORTH_TEXT, LF_TEXT. Nothing is lost.
- *`seeds` with the new heap and the 1 ms look.* `seeds` sets no limit on its copy, so the 256 MB steps cannot meet one. Its own process starts no loading threads and keeps the C library's settings.
  Run: `bin/leanforth seeds` over Lean's module files without `Std` (the short case that must fail). Status 1, the right message, no folder left, with 0, 2 and 4 loaders; a wrong `LEANFORTH_LOADERS` is told.
  Largest process 2,054 MB with the heap settings and 2,052 MB with them switched off in a copy; about the same seconds. So the settings cost no memory **up to there**. The dump itself, which reads the modules again after `c-heap-small-steps`, was not reached.
- *Machine code.* On `gforth-fast` of 1.0.2 `native-engine?` is true with the joined table (sum 1197865185, the only one in the tree). Words without machine code, counted: **154**. The bound of 160 is right.
- *Ratchets:* `check-forth-quality`, `check-duplicates` and `check-lib-callers` pass. open.fs has one table more, filled while loading and only read afterwards.

**(2) e7b019d25 does what both reviewers asked, and no more** but for J4.
- N1: `let`, `let mut`, `let rec`, `have` and `erased` before a constructor's name make it a variable, for the reader and (`convert`) the writer; the file of N1 is refused, and `succ n $` gives 8. Finding 12: its three tests and three faults are there.
- **The line for `open` cannot make the comparison pass over a difference.** `sort-of` (shape.fs:39) gives a sign of Lean's and a plain name the same sort, so the heading's mark is the same as before. What changes is `only-names?`: `open A` was a bare row of names and now has the two edge marks
  that `open[ A ]` always had. The shape says more than before, not less.
  26 pairs tried. Same: `open A` and `open[ A ]`, and so with `universe`, `include`, `assert_not_exists`, and `open A in ..`. Different: `open[ B ]`, `open[ A B ]`, `open A.B`, `open-scoped[ A ]`, `open[ scoped A ]` against `open-scoped[ A ]`, `only[ ]`, `hiding[ ]`, `export[ A ]`,
  `namespace`, `section`, `include`, `universe`, `omit[ ]` against `include`, `lean[ open A ]lean`, `open[ A B ]` against `open[ B A ]`. With every such command headed `open`, tests/text/command.fs and signs.fs fail.

**(3) f6a595def is right:** `let have mut rec erased` are tokens, no kinds of node, and `OTHER` is the list for such tables. It hides nothing else, as only that table's name is passed over.

## Forth style and reuse
open.fs 113 words, command.fs 69, c-heap.fs 6, seeds.fs 68: none over five lines, none without a stack comment. The changed words are one to three lines.
Reuse: `naming-words` uses `name-table:`, `these-names` and `name-table-find`; `names-command` now uses `names-heading` as its neighbours do. Searched src/text and src/lib (`names-in`, `local+`, `name-table`): no second copy of anything. No new state that is written after loading.

## Run
Gforth 1.0.2, a private copy (`git archive`), one command at a time at nice 15, during the full run: tests/text/{actions,action-words,round,lean}.fs and kinds_known.py (without --lean); tests/lib/native/rules.fs and tests/cli/machine-code.fs on gforth-fast;
8 planted faults, 3 of them over all of tests/text; `elab` on 7 small files, `convert` on one; `seeds` 13 times without `Std`. (tests/text/same-leaf.fs fails when run directly, also with nothing changed; it was not counted.)

## Not checked
- **`make test-elab-make-seeds`: the only run in which the dump meets the new heap. It has to pass before batch 8 is called tested;** compare its memory with 5.6 GB. Not run here because of its size beside the full run.
- test-elab-text, test-elab-loaders, test-elab-build; the branches' own planted faults; coverage; 0.7.3; anything with Mathlib; pinned Lean itself.
- The three parts themselves, as asked. That 84.4 % and the 29 runs are from before the answers to the reviews: taken from the pages.

## Answers (the commit after 674378d95)
- J1: done with the reviewer's wording on both pages. In the plan 9.4.10m names `variable` under "What stays", and the repair is a row of its own, 9.4.10o (a).
- J2: both tests are in tests/text/actions.fs, with the faults lean-act-mut and lean-act-first-name; both are caught.
- J3: done. J4: half a sentence in LF_PROGRAMS.md, and 9.4.10o (b); the code stays, as it fails closed.
- J5: this file and its row.
- Still owed, as said above: `make test-elab-make-seeds`.
