# Review: more words for LeanForth text, and the names translated / mixed / still Lean

Range `5dc025e56..64e8d11b5` (branch tr-convert-3, its 62 commits on the first-parent line; the merge of main left out). The worktree is `.claude/worktrees/tr-convert`, not `tr-convert-3`.
**8 findings: 1 high, 3 medium, 4 low. FIX FIRST: R1 (one line) and R2 (one line); R3 and R4 before the owner reads the figures or as plan rows with his yes.** An AI review does not take the place of the owner's yes.

Reviewer: the independent Forth reviewer of the earlier looks (Opus 5.6, high), in a private clone. Read: the new files signs, sign-words, structure, structure-words, binding, bound-words, blocks, notation, ask (from line 60), same, rows, lean-tables; the diffs of read, command, open,
text.fs, text-out.fs, LF_TEXT.md; new-spellings.md (its first and last parts), the survey, the end of NOTES.md. Not read line by line: step-words.fs, words.fs, patterns.fs, block-words.fs.

## High

### R1: the reader skips `<-`, `↓` and `↑` where no value stands before them, and the text is accepted

```text
theorem u
  <- 1 2 + 3 =
:= rfl
end u
theorem w ↓
  Nat explicit: a
  a a =
:= ↑ rfl
end w
```

Status 0, `proved: 1 + 2 = 3`, `proved: ∀ (a : Nat), a = a`; no message for the three words. They are read, take a cell from **below** the reader's floor (the caller's stack), and leave another in its place. The printed statements are true, but a word of the text was
passed over in silence, and the caller's stack is damaged: what that does elsewhere is luck. It is new here: on main `<-` checks before it pushes its text.
Cause: `with-sign` (src/text/steps.fs:186) has the sign's text on the stack when `?values` counts. Repair (run: all three words are refused at their places; tests steps, signs, step-words, read, lean, arms, sign-words pass; `REVIEW-convert-3.patch`):

```forth
: with-sign ( v c-addr u -- v )
  2>r ?open 1 ?values 2r> stands-for  0 closed whole swap part+ swap alone part+ ;
```

Test to add, for every word at once: four known cells under `command-read`, each word of rows.fs put into some 40 places, the cells must be the same after. I ran that (12,173 texts, 78 damaged, all by these three words) and 240,000 random broken commands after the repair: none.
`depth` alone, as I tested before, does not see it.

## Medium

- **R2. `by-by-contra: h` outside a proof stops the whole run**: `theorem t by-by-contra: h ...` gives "error: internal fault; nothing of the file counts", status 5, without a place. `named-of-type` (blocks.fs:74) lacks `?steps`, so `step+` asks an empty slab and THROWs. The same with `!`.
  Repair, in the patch: `2>r ?steps values 2r> rot if by-cases-named else naming-step then`.
- **R3. An `open ... in` before a command hides that it changed Lean's tables.** `REVIEW-convert-3-hidden.lf`: the branch's own auto-param.lf with `' _root_.autoParam` and, before the call that runs the program, `open Nat in`. Then `a b + b a + =` is `proved: ∀ (a b : Nat), a * b = b * a`, status 0,
  and the line says only `open (1)`. `suspect` (text.fs) excuses a command that has *any* word of the list. The page says so in half a sentence, but the reader is told of something harmless. Repair: excuse a command only for what it is itself (`open`, `namespace`, `notation`, a Lean text, an attribute),
  not for an `open` or `set_option` before `in`; and put `_root_.autoParam` beside `autoParam`.
- **R4. "Translated in full" is said of files with Lean terms in them**, inside `[[ ]]`: `@[ aesop[[ safe (apply (pattern := (0 : Nat) < x + 1)) ]] ]`, `@[ simps[[ (config := { simpRhs := true }) apply ]] ]`; my file of five commands with these is "translated in full, 5 translated, 0 mixed" (run).
  The page and new-spellings tell of the rule; the report, the survey's head figures and `--json` do not, and the number the page had ("186 lines of them with attribute arguments in Lean's order") was taken out. The owner's rule is that Lean text is never called translated.
  Recommendation: a list of names, numbers and the attribute's own words stays translated; one that holds a term or steps (Lean's tree tells: `term`, `tactic` nodes) is mixed. At the least a count in the report's line and beside the 98.9%. (About 200 lines of Mathlib have such terms for `positivity` and `norm_num` alone, by a text search.)

## Low

- **R5.** The report's line on other signs names five of the six: `show T from by` is missing (`t-other-signs`, text-out.fs).
- **R6.** A hypothesis with a default stands in the statement as `autoParam (1 = 2) h1._auto_1 → 1 = 2` (true, Lean's own form). The page tells the reader to trust that line; one sentence what `autoParam` and `optParam` before a statement mean.
- **R7.** No test notices when `export[` is not named (planted: `' names-all spelled export[`); the table `aliases` would still name it in a run.
- **R8.** rows.fs has about 25 lines `:noname ( T e "x" -- ) s" have" typed-step ; spelled by-have:`. A table says the same: `step-row typed-step have by-have:` with one word `step-row ( "word" "lean" "spelling" -- )`. Not a fault.

## The questions

**A file's own notation.** I found no text that is told wrongly. `+` made a product by `notation (priority := high) a:65 " + " b:66 := a b Nat.mul`: `proved: Nat.mul 2 3 = 6`, never `2 + 3`, since the statement is printed without the file's notations, and the line names `notation`. The same for a notation under another one's name
(`(name := «term_⊹_»)` on a `-`), two notations with one beginning, a sign that is a name (`Even`) and is a name again behind its `end`. Without the higher priority Lean calls `+` ambiguous. An `instance` that makes `5 ≤ 3` true is told below the statement ("uses of this file"), not in the line, as the page says.

**Back to something else than Lean's syntax without a refusal.** Not found: default steps with `;`, on lines, with `↦`, with parentheses in patterns come back exactly or as `by-lean[ ]lean` and count as mixed; names such as `«:=»`, `«end»`, `struct`, `field`, `together`, `n_`; comments that hold `lean[`;
numerals, strings and characters (Lean parts, so mixed); `f (2)` beside a notation `f(`; `sq` as a sign inside a section and a function behind it.

**`proved:` for the new forms.** Right in all my texts: constructors, fields, defaults, `omit`, `include`, `termination-by`, `instance` with a priority. A variable that a section adds is told.

**The recursive call's place** (`eq_def` of `termination_by`): seen for two functions, "same statement, other proof", status 7. I agree with passing it for LeanForth texts if it is a class of its own with its count, like the made-up numbers, and only for that note.

## The Forth

- `forth-metrics.py` over 31 files: 1,643 words, 60% of one or two lines, 39% of three to five, none longer, none without a stack comment. No VARIABLE, VALUE or CREATE; the 87 "globals" are imports, brackets and name tables, filled while loading. The record `rd` keeps the file's own signs from one command to the next; a test covers its taking back.
- Tables in place of chains almost everywhere. The step words, notations and settings are rows.
- **Reuse:** `check-duplicates.py` (192 groups, one grown by a false positive with its reason, which holds), `check-lib-callers.py` clean. Searched src/ by name for quotes, escapes and string ends, and LIBRARY_WORDS.md: the one near word, `irx-closing-quote` (program/ir-run.fs), knows no escapes. `private?` moved to closure.fs instead of being copied.
- **Tests:** the ten text test files that I ran pass. All 324 faults of text.toml fit the source (not planted). Of 17 of mine 16 caught (the other is R7).

## Run

Files of my own, converted, run as text and compared with Lean's: signs (30 constants), structures and defaults (175 equal, 2 with the note above), terms and steps (44), names and comments (59), scoped signs (20): none different. About 25 texts for the reader; the auto-param file (about 2 minutes).
Not run: the suites, `elab_text.py`, the 202 files, Mathlib files with --compare, Gforth 0.7.3 (I found none on this machine; the `-m 32M` in the Makefile only read), `-m` limits, two runs at once.

## Answered

On the same branch, commits `6c54bb024` and those behind it, by the session that wrote the words.

- **R1, fixed** as proposed. One cause covers every word of the kind, so the test does too: `tests/text/every-word.fs` puts each word of the table, and some 40 texts that are no row of it (names, signs, steps, a quote that nothing closes), into each of
  some 50 places, with and without names and signs that take values, and then reads 20,000 commands of random words, the same in each run. Each time the text must be a command, a refusal or nothing, without another THROW, with a place inside the text, and the
  four cells below must be as they were. On the words as they were it names the three signs and `by-by-contra:`; after the repair 400,000 random commands with another beginning found nothing (run once). It takes about a second (three with Gforth 0.7.3).
- **R2, fixed** as proposed; found by the same test.
- **R3, fixed.** A word excuses a command only where it is what the command does: behind the last `in`, or a Lean text that the whole command stands in. `set_option` and a word that runs a program excuse nothing: they are named, and a table that changed is named beside
  them. `_root_.autoParam` is on the list. The reviewer's text is `tests/elab/text/hidden-in.lf`.
- **R4, done as the owner's rule has it.** A command is mixed when the `[[ ]]` of one of its attributes holds a term or a step, by the categories `term` and `tactic` of Lean's own grammar as it is at that command; a name with a dot before it and a lone `_` are none. The same
  holds for the pattern of a notation, which the review did not name: Mathlib's `notation3 ... r:60:(scoped f => average volume f)` has a term there. LF_TEXT.md says where the line is, and the counts were made again: 8,697 of the 8,800 commands of the sample (98.8%) and 158 of its 202 files are translated (8,701 and 159 before), four commands of `notation3` in one file less; no command of the sample and none of `Mathlib/Logic` changed by an attribute. In all of Mathlib some 250 commands have such a term, by a text search.
- **R5, R6, R7, done**: the sixth sign is named; the page says what `autoParam` and `optParam` before a statement mean; `export[` has its test and its planted fault.
- **R8, done**: 26 rows `step-row typed-step have by-have:` with one word `step-row`.
- **The recursive call's place**: `--compare` has a class of its own, `equal but for a position note` (`noted` in `--json`), for a theorem whose statement is Lean's and whose proof differs in nothing but the numbers with the key `_recAppPos` (and in made-up names' numbers, which
  can stand in the same proof). For a `.lf` file it counts as Lean's, for a Lean file it does not. `tests/bridge/compare.fs` has each other difference beside such a note: another proof below it, another key, a value that is no number, no note, another statement, a note in a statement or
  in a definition. Where the constants are kept as lines (`--final`, `--kept`, `--all`) metadata is not there, and the two theorems count as equal: ELAB.md says so.

## Second look

Range `64e8d11b5..97264f2d0` (7 commits, no merge). Findings: 0 high, 1 medium, 3 low. **GO** once S1 and S2 are in (both are a few lines, no code); S3 and S4 are wording.

R1 to R8 are answered. Seen in runs: `by-by-contra:` outside a proof is refused at 1:10; `↓` without a value is refused at its place; `open Nat in` before the command that runs the hidden program no longer hides it (`four, which changed Lean's macros (1)`); a `simps` with a list or a braces term and an `aesop` pattern make their command mixed.

### Findings

- **S1, medium, tests: `compared-alike?` may pass almost anything and no Forth test sees it.** `src/bridge/compare.fs:239`. This word decides that a `.lf` file is "all Lean's", status 0. With `2`, `3`, `4` or `5 none-below?` for `cmp-renumbered none-below?` (so another proof, another constant, one too many or one missing counts as Lean's) `tests/bridge/compare.fs` and `tests/cli/elab.fs` pass. The planted fault `renumbered-hides-near` tries only `cmp-near`, which lets everything through and so is caught by the first test. `elab_text.py` has one altered text with `different`, none with the other three.
  The code itself is right: my texts with another proof, a theorem missing and one more, each beside a position note, all gave status 7.
  Fix: four lines in `tests/cli/elab.fs` (`cmp-proof`, `cmp-different`, `cmp-here`, `cmp-lean`, each `s" a.lf" s" are not all Lean's" tallied-says`) and a planted fault `5 none-below?`. The lines are in `REVIEW-convert-3-alike-test.patch`; with them all four faults are caught.
- **S2, low, wrong description: `translated` in the schemas.** `schemas/elab-report-0.1.schema.json:272`, `schemas/elab-all-0.1.schema.json:33` and `:65` say "nothing between lean[ and ]lean, or with a term or a step of Lean's in the [[ ]] ...": that is the text for `mixed`, and reads as if such a command counted as translated. Fix: "... nothing between lean[ and ]lean, and no term or step of Lean's in the [[ ]] of an attribute or in a notation's pattern".
- **S3, low, examples that Lean refuses.** `docs/user/LF_TEXT.md:574-575` and `docs/design/LEANFORTH_TEXT.md:528` show `simps[[ (config := .lemmasOnly) fst ]]` and `simps[[ (config := { simpRhs := true }) ]]`. Pinned Lean with the pinned Mathlib answers "Invalid configuration option `config` for `Simps.Config`". Forms that work: `simps[[ (rhsMd := .default) fst ]]` (translated), `aesop[[ safe apply (pattern := (0 : Nat) < x + 1) ]]` (mixed); both run.
- **S4, low, ELAB.md, the two sentences on the position note.**
  (a) It says a Lean file with such a difference has status 7, and then that a run with `--final`, `--kept` or `--all` counts these as `equal`. It is said, but not what follows: a Lean file moved by two lines gives status 7 without and **status 0 and "all Lean's", with no class named**, with `--final` or `--kept` (run). Say "there these theorems count as `equal`, for a Lean file too: status 0".
  (b) For functions of a `mutual` block the theorem is `f._mutual.eq_def`; the page names only the other two.

### Can another difference hide in the class?

No, by reading and by trying.

- Only for two theorems. Names, universe parameters and statement must be equal but for made-up numbers, and there a note counts as a difference.
- In the proof only entries with the key `_recAppPos` whose two values are both numbers may differ; the number of entries, every other key, the term under the note and all else are compared as before. Binder names that differ beside a note put the theorem under `other proof`, the strict side.
- The key is compared by its last part, so `x._recAppPos` passes too. The kernel reads no metadata, so no verdict hangs on it.
- `noted` is not `same`: `compared-same?` still looks at all classes, and a Lean file needs that one (planted: caught).

`--compare` on converted files: n2 (175 equal, 2 noted), n5 (gcd, a mutual block, a loop with an accumulator; 33 equal, 2 noted), np (notations and `simps`; 41 equal, 9 with made-up numbers): status 0, nothing else different.

### The line between translated and mixed

Right in np (17 commands: the two `notation3` with `(scoped f => ap f)` mixed, one of them behind `open Nat in`; priorities, names, flags and `.default` translated). It asks Lean's own grammar at that command, and looks through the whole tree of the argument. A term of another category (`conv`) would pass; the page says that `term` and `tactic` decide.

### The Forth

- Metrics, 18 files: 1,948 words, all but four (in tests) of at most five lines. No new VARIABLE, VALUE or written table in src; the variables of `every-word.fs` are the test's.
- **Reuse:** `check-duplicates.py` (192 groups, none new or grown), `check-lib-callers.py` clean. `step-row`, `none-below?` and `eq-by` each take the place of copies. The walk `lean-inside?` stops at the first hit, which `leaves-each` (leaves only) does not do.
- **Tests:** `every-word.fs` is the right test for this kind of fault (1.3 s). With another beginning and 300,000 random commands it found nothing.
- All faults of text.toml (343), tr-s2.toml and lean-tables.toml fit the source (not planted). Of 15 of mine 14 were caught; the other is S1.

### Run

Forth tests: every-word, command and lean of tests/text, tests/bridge/compare.fs, tests/cli/elab.fs. Texts: z1, z5, ap (the hidden `open ... in`), m1, n2, n5, np, note with three alterations; n5 as a Lean file, moved, with `--final` and `--kept`.
Not run: the suites, `elab_text.py`, `--all` with `--compare-all` (read only), the 202 files (so not the new counts 8,697 and 158), Gforth 0.7.3. An AI review does not take the place of the owner's yes.

### Answered

On branch `tr-batch-3`, where the converter is joined, by the session that joins the branches.

- **S1, done:** the four lines, and the planted fault `renumbered-hides-missing`.
- **S2, done:** three descriptions in the two schemas.
- **S3, done:** the pages show the two forms that the look ran.
- **S4, done:** ELAB.md says what follows for a Lean file, and names `f._mutual.eq_def`.
