# Forth review of tr-programs-b

Range reviewed: `d2f6a7937..e48d98912` (src/text, tests, docs/user, docs/design).
Reviewer: the independent Forth reviewer (AI, Opus 5.6), 2026-12-31. The meaning is another reviewer's.

**Verdict: FIX FIRST.** 0 high, 5 medium (1 to 5), 6 low (6 to 11). I found nothing wrong that is accepted; 1 fails closed, and what 9 lets through was not tried on Lean.
2 and 3 block by the reuse rule (FORTH_REVIEWER.md, 3a). All repairs are small; the one for 1 is written and tried.

## Findings

### Medium

**1. The name of a condition is lost after `else-if: y`, or `else-if: _`** (src/text/actions.fs:176-195; demonstrated).
The block keeps one name in `op-word`; `named-further` (line 195) overwrites it, so the last `else` knows only the newest. Lean, and
the writer (`if-act-words` scopes all names up to `then`), keep them all: the same knowledge, held twice, and differing.

    c do-if: some a do-run else d else-if: y b do-run else some do-run then
    -> refused: a value is missing: 'some' takes 1        (Lean's `some` here is the name of the condition)

It shows only where the name is also a function that takes values. Through the user's command: a Lean file with `if succ : a = 1 then ..
else if k : b = 1 then .. else .. succ .. k` (accepted by Lean) comes out of `convert` with **the whole command as `lean[ ]lean`**,
because the reader refuses what the writer wrote. The twin with the name `h` is translated.
*Repair, tried* (`review-programs-b-forth/fix-scope.diff`): count the names instead of keeping one; `name-again` goes away.

    field: op-names      \ how many names of conditions it began with; they hold up to `then`     (read.fs, /opened)
    : names-kept ( -- n )   \ those of the conditions; the branch's own end with it
      newest op-names @  dup newest op-locals +! ;
    : otherwise ( -- )   \ else
      ?open choice-signs ?its-own  names-kept >r part-done r> {: first names :}
      s" else" stands-for wrapped names otherwise-signs first part-of  names newest op-names ! ;

`named-choice` sets `op-names`, `named-further` adds to it. With it that file is translated in full (4 of 4), and actions, action-words,
every-word, round, arms and steps pass. Add the text above as a test and a planted fault.

**Answer (8cc99de78):** repaired as in `fix-scope.diff`: `op-names` counts, `name-again` is gone. The file of the finding is translated in full (4 of 4) and is part of `tests/elab/convert/actions.lean`; unit tests with a name that takes values, faults act-no-else-names and act-further-name-lost.

**2. Reuse, blocking: the loop that reads one value up to its own closing word is written a second time.**
`pattern-read` (actions.fs:150) is `type-read` (patterns.fs:25): open a bracket, `begin next-token 2dup END? 0= while dup 0= if ?finished then
token-run repeat 2drop`, one value, `newest-forgotten`. The duplicate check does not see it (the operands differ). One shared word, in
patterns.fs or open.fs, for both; it also does away with `3 roll`:

    : value-read ( bracket ends? c-addr u "value end" -- p )   \ ends? ( c-addr u -- flag ); c-addr u: the refusal
      {: bracket ends? a u :}  0 0 0 bracket opened+
      begin next-token 2dup ends? execute 0= while  dup 0= if ?finished then token-run  repeat 2drop
      a u 1 ?at-most  1 ?values  newest-forgotten ;

**Answer (8cc99de78):** repaired: `value-read` in patterns.fs serves both.

**3. Reuse, blocking: words that exist are written out again.**
- `optional-type-out` (action-words.fs:88) has the body of `field-type` (arm-words.fs:76), which the file already loads:
  `dup children# 0<> swap field-type`. `field-type` then wants a general name, `type-if-given-out`.
- `action-named` (actions.fs:97) has `the-token 3 /string`, which is `step-name` (steps.fs:94); and the text is on the stack already:
  `2>r ?bare-act 2r> 2dup tactic-name? 0= s" .." ?refuse  here-place token with-under step+`.
- The words behind `end` are in the table of brackets (`bracket: loop-signs for: for`) and typed again in the writer
  (`s" for" closer-named`, also `try`, `match`, `do-block`). One table: `: closer-named ( bracket -- ) s" end" word-out bracket-close word-out ;`
  and `loop-signs closer-named`.
- Likewise `s" do-result←"`, `s" do-to:="`, `s" matches["`, `s" ]"` in the writer, where the neighbours use `['] list-closed say`:
  `['] result-named say`, `['] changed-to say`, `['] matching say`, `['] list-closed say`. (Words made by `step-row` have no xt to
  ask by; typing those is the custom of step-words.fs.)

**Answer (8cc99de78):** repaired, all four: `optional-type-out` uses `type-if-given-out` (the old `field-type`), `action-named` takes the text from the stack, `closer-named` takes the bracket, and the spellings come from the tables.

**4. An unfinished block is refused, but the message does not say which block is open or where it began** (demonstrated with `elab`).
A missing `then` ten lines above gives, at the `]do`: `bad.lf:10:0: error: what is open here is not closed by this word`; a missing `]do` gives, at
`end two`: `a bracket is not closed before this word`; a missing `end g` of a `do-def` gives `an action stands in a block: do[ ... ]do`, though one
is open. Programs make blocks long and nested, so the reader of the message has to search. Only `end NAME` says it well (`this must be 'for', ..`).
*Repair* in `?closes` and `?all-variables` (open.fs), so for all blocks; its line could be told from `op-head`:

    : ?closes ( flag -- )
      if exit then  newest-style ?dup if s" '" why+ bracket-open why+ s" ' is still open here, and " why+ then
      s" this word does not close it" refuse ;

**Answer (8cc99de78):** repaired for all blocks: `what is open here is not closed by this word; 'if' of line 3 is still open`; the same for a variable, a bracket and an action outside a block. Eleven tests, faults open-line-lost and open-word-inner.

**5. Tests: five faults of mine live through all of tests/text** (actions, action-words, round, programs, program-words, arms, steps,
step-words, words, read, command, lean, arm-words, every-word). Not tried on `make test-elab-text`.

| Fault | File | Missing test |
| --- | --- | --- |
| `named-further` does not note its name | actions.fs:195 | a name that takes values, `else-if: some .. else some`; see 1 |
| `loops-over`: `before` replaced by `locals#`, the names stay known behind `end for` | actions.fs:223 | `xs ys for:[ some y ] .. end for a some do-run` |
| `part-out` without `scoped-out`: a name of one branch is known in the next | action-words.fs:51 | `if c then let one := 1 else one` in the writer |
| `while-out` without its guard on children 2 and 3 | action-words.fs:216 | a tree with something there must stay Lean text; the same guard of `for` and `repeat` |
| `unfit-ended` leaves a compound: `do-let[ p \| s ] do-result← y` is read | actions.fs:168 | that text, refused |

(Six others were killed or are no loss: four killed; `;` between actions, same.fs:135, has no unit test but stands in
actions.lean; one, `+alone` in `fitted`, may be equivalent. The branch's own 52 planted faults are well chosen.)

**Answer (8cc99de78):** all five have a test and a planted fault: act-further-name-lost, act-loops-names-kept, act-out-branch-names, act-out-while-more (`for` and `repeat` have the test too), act-unfit-compound.

### Low

**6.** `defer unfit-result-out` (action-words.fs:137) is not needed: a deferred word is state that can be changed at any time. Move the part
"do-let[ p | s ]" before "What an action gives" and make it a colon definition; tried, action-words, round and lean pass.

**Answer (8cc99de78):** repaired: a colon definition, the part stands earlier.

**7. docs/user/LF_PROGRAMS.md is wrong about patterns.** "A name bound in a block (`do-let`, `for:`, `catch:`, a pattern) takes no values there": true for
`tuple[ ]` and `<< >>`, not for `if-let[ ]`, `do-let[ | ]` and the alternatives of `match-with`: `x match-with | ' some => some do-run` is refused and wants
`' some`. LF_TEXT.md:310 says it right for `match`.

**Answer (8cc99de78):** the page is right now because the words changed (M2 of the other review): every name of a pattern takes no values behind it, in `if-let[ ]`, `do-let[ | ]` and `match-with` too.

**8.** Nothing says that `begin`, `again` and the like, which are names in Lean, now need the tick: `Nat explicit: begin := begin` gives "an action
stands in a block". The converter does write `' begin` (tried). A sentence on the page, and `; the name alone is ' begin` in `?acts` (`?named-alone` exists).

**Answer (8cc99de78):** repaired: a paragraph on the page, and the message ends with `; the name is ' begin` where the word is a name to Lean.

**9.** `membership: h` that no `for:` takes is let through: `xs membership: h do-run` lays down the action `h : xs`, and a second `membership:` lays
down `for k : x in h : xs do`. Whatever is said of it then is said by Lean and not by the word. `member-name` also knows such a value only by
its shape, a second part `:`. A mark in the piece, asked by `member+` and refused by `step+`, would do both.

**Answer (8cc99de78):** repaired: the mark `piece-member`, asked by `member+`, refused by whatever else takes the value; fault act-member-anywhere.

**10. Phrases that want a name.**
- `dup I child-of leaves# over J child-of leaves# or ?words`: 4 times in action-words.fs, also in block-words, arm-words, step-words.
  `: ?both-empty ( stx i j -- stx ) {: s i j :} s i child-of leaves# s j child-of leaves# or ?words s ;`
- `?acts s" a type and a value stand before this word" 2 ?at-most 2 ?values` twice (`typed-target`, `had-of-type`): `?typed-act-value`.
- `s" an action takes one value" 1 ?at-most` twice; `s" if" stands-for wrapped` three times: `if-head`.
- `?act-value` and `act-value` differ by a `?` and do unlike things (check; put in parentheses): `in-act` for the second.
- `loops-over` fetches with `pick` below three locals; allowed, but it is the hardest word of the file.

**Answer (8cc99de78):** repaired, the first four lines (`?both-empty`, `?typed-act-value`, `?one-act-value` and `if-head`, `in-act`); `loops-over` stays as it is: the lists are in the order of the text only on the stack, and a second record for them is more code than the one `pick`.

**11.** The ratchet is looser than the code: actions.fs has 40 return-stack uses and 12 shuffles in the baseline, 36 and 11 measured (holes.fs
10, measured 9), and 81 words where it says 80. Write the numbers of the final head.

**Answer (8cc99de78):** repaired: the numbers of this commit. ask.fs has 9 globals for 8, one import more (`Lean.hasMatchPatternAttribute`, for M2).

## What was looked at and is in order

- **Scope of `if else then begin while repeat for try`:** clean. They are rows of the table `lf-spellings` for the reader, not Forth words; no
  Forth word is redefined. Outside `do[ ]do` each is refused. The Forth names behind them (`choice`, `otherwise`) are in the private word list.
- **Nothing stays open for the next command:** after each of about 20 broken programs the next command was read right, stack depth 0;
  also after `end for`, `end try` and `end k` of a `do-def` inside a refused `example`.
- **State and re-entrancy:** no VARIABLE or VALUE. New globals: 15 brackets in actions.fs, 1 each in quoted.fs and steps.fs, and the name tables
  `act-words`, `text-signs`, `act-forms`, `compounds`, `step-blocks`; all written while loading, `closes` aborts after `context-new`. New fields are in the
  context's record. Deferred words set while loading: `step-token`, `term-token` again, and finding 6.
- **Cost, reader** (loaded machine): 16,000 flat actions 0.6 s; 4,000 `else-if` 0.13 s; 4,000 holes 0.05 s; 400 nested `for` 0.02 s. Names are looked up
  one by one, so 1,000 `do-let←` take 0.24 s, 4,000 4.6 s, 16,000 52 s: quadratic, as for all variables before this branch, and no real program is near it.
- **Cost, `convert`:** 200 lines 25.9 s of user time against 22.5 s for `elab` alone, 800 lines 32.9 s against 22.8 s, 60 nested `if` no difference. Lean's own
  limit (recursion depth) stopped the 800 lines before ours did.
- **Language reference:** each new spelling is in LANGUAGE_REFERENCE.md or, for the forms with `<-`, covered by the sentence in LF_PROGRAMS.md.

## Reuse

Searched: LIBRARY_WORDS.md's words for scans, tables and texts; `grep` over src/ by name (`run`, `target`, `copied`, `walked`, `beside`, `first-child`, ..) and by
shape (`token-run`, `dup children# if 0 child-of`, `leaves# over`, `the-token 3 /string`, `piece-place token`). `check-duplicates.py`: 192 baseline groups, none new.
`check-lib-callers.py`: clean. Findings 2 and 3, and the first line of 10. No module is a copy of another; the arms of `match` do reuse those of steps.

## Forth style

`forth-metrics.py`, the four new files: 190 words; 63 % of one or two lines, 36 % of three to five, none longer; none without a stack comment; no line
over 90; 27 uses of locals, 18 deep shuffles, 53 return-stack uses; 17 globals, all tables. Good Forth: small words, one vocabulary, dispatch by table.
Findings: 3, 6, 10.

## What was run, and what was not

Gforth 1.0.2 alone, on a private copy (`git archive`), one process at a time at nice 15. The changed test files; about 60 probes of the reader; 11
planted faults; `convert` and `elab` on 6 small files of mine, with a copy of the seeds; pinned Lean on the file of finding 1.
**Not checked:** Gforth 0.7.3 and gforth-fast; `make test-elab-text`, the tier, coverage; the branch's own 52 faults; anything that needs Mathlib
(`Q( )`, `~q( )` with Lean); whether each word means what Lean's does.

## Second look, 2026-12-31

Range: `e48d98912..84adf04dd` (src, tests, docs/user). **Verdict: GO, once 12 has its tests** (tests alone, no third look needed). 0 high, 1 medium (12), 4 low (13 to 16).

**The five mediums are closed.**
1. The file of finding 1 is translated in full by `convert` (4 of 4). `op-names` counts as proposed.
2. `value-read` serves both; no `3 roll` left. 3. All four parts are done, and `type-if-given-out` replaced every use of `field-type`.
4. `elab` on my two broken programs: `..not closed by this word; 'if' of line 7 is still open`, `..; 'do[' of line 15 is still open`. One word, `refuse-open`, for all blocks.
5. All five surviving faults are now killed by tests/text; so are the same guard of `repeat` and of `for`, and 5 of 9 new faults of mine (12 has the rest, 13 names one).
The lows 6, 8, 9, 10 and 11 are done as answered; 7 is right but for finding 13.

**The new code is in one place and well factored.** Names of a pattern: one question (`pattern-variable?`, ask.fs), one switch (`rd-patterned`, given back with the block by
`scope-kept` and `newest-forgotten`), one word that binds (`pattern-names+`), used by the reader (`pattern-bound`) and by the writer (`pattern-known`) alike. Lean text as a value or
an action: one mark (`raw-step`), set by `as-step` for steps and actions, asked by `sort-of` and `opened-as?`; one test of the first word (`in-act`). No new VARIABLE or VALUE; one deferred word, set
while loading like its neighbours. `check-duplicates.py` and the ratchet are clean. Metrics of the six files most changed: 577 words, none over five lines, none without a stack comment.

### 12. Medium: the new switch has no test where a quotation stands in a pattern
Three faults live through 13 files of tests/text (all but every-word, piece, write, signs, sign-words); no planted fault has them. `~q( )` in Lean needs Mathlib, so test-elab-text may not see them either (not run).

| Fault | What goes wrong | Test |
| --- | --- | --- |
| open.fs:52, `newest-forgotten` does not give `rd-patterned` back | `x y match-with \| ~q( $x ) some => ..` is laid down as `\| some ~q( $x )`, **another pattern, without a word** | that text gives `\| ~q( $x ) , some` |
| open.fs:67, `names-hidden` leaves it on | `e if-let[ ~q( $x some ) ]` is refused, for some is taken for a variable inside the quotation | that text gives `~q( some $x )` |
| term-words.fs:105, `as-quoted` leaves it on | the writer does the same | a `matcher` tree in an alternative |

(`some` takes a value in the double, and `pattern-variable?` says true of it. The first two were tried: the code is right, only untested.)

### Low
**13. A name in the *type* of a pattern, or in a quotation in it, becomes a variable too** (`pattern-bound` takes every token of the piece). Lean makes none of `List` in `| some (y : List Nat) =>`. So
behind `| y Nat List : some =>` the usual `Nat List y do-let: z` is refused ("this value is left over"), and `convert` writes `List Nat $ y do-let: z`, there and in the pattern. Tried with `convert` and `elab`; it fails closed,
and what `convert` writes is accepted. The same for f in `~q( $x f )` (by the reader alone). *Repair:* pass over what stands behind the `:` of a typed piece, and over `~q( )` but for its `$x`; in reader and writer. Else a sentence in LF_TEXT.md
beside "A name in a pattern is a variable", and a plan row.
A fourth fault, `pattern-name?` without its test for a dot, also survives; I found no text where it matters.

**14.** `lean-names-bound` also takes words in the comments and strings of a Lean text: `do-lean[ dbg "let some" ]lean 5 some do-run` is refused. Fails closed; the page says "no name of that text", which covers it.

**15.** `unfit-begun` keeps a pattern in `op-word`, which read.fs describes as "the name of a fact". A field of its own, `op-pattern`, or a second line in that comment.

**16.** Keeping names beyond the block that gave them is done twice, by raising `op-locals`: `names-kept` (actions.fs) and `case-opened` (arms.fs), where nothing explains it. One word in open.fs:

    : names-stay ( n -- )   \ the first n names of the newest block outlive it
      newest op-locals +! ;

**Run:** Gforth 1.0.2 on a private copy, one process at a time, nice 15: 14 files of tests/text (all pass), 16 planted faults, about 13 probes, `convert` and `elab` on 5 small files.
**Not checked:** `make test-elab-text`, the tier, coverage, 0.7.3, gforth-fast on the unit tests, the branch's own faults, anything with Mathlib, the meaning.

**Answer to the second look (the commit after 84adf04dd):**
- 12: done, the three tests (one tree with `matcher` for the writer) and the faults patterned-not-back, patterned-in-quotation, patterned-in-quotation-out.
- 13: not repaired: to pass over a type the scan must tell `(y : T)` from `$x:ident`, and a wrong guess would bind too little. A sentence in LF_TEXT.md, a plan row (9.4.10l).
- 14: stays; it fails closed and the page says so. 15: the comment names the pattern too. 16: plan row (9.4.10l), so that this diff stays small.
