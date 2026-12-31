# Forth review of tr-round-trip, `2db7b5432..6e8f33929`, 2026-12-31

**FIX FIRST: 1 high, 3 medium, 6 low.** Independent AI review (Opus 5.6) of the Forth; the meaning is the other reviewer's.
The committed head was reviewed, in a private copy (`git archive`). Since then the author's worktree holds an uncommitted repair of H1 (ask.fs,
undescribed.txt). I read that diff once and did not run it; remarks on it are marked (wip).

## Findings

### H1. HIGH, new in the last commit. Lean's own `▸` is refused, and `convert` leaves it as Lean text
`src/text/ask.fs:165` `named-as-sign?`, `src/text/words.fs` `?form-sign` in `sign-out`.
**Repaired** with your row (sign and form in rows.fs). Added: a form that has a row takes no other sign (`subst` as a sign of Lean's `subst` was let through by the repair as proposed; the test `substituted` has it). `introMatch` stays one line in ask.fs: `intro` is no infix sign and has no levels, and a row would make `sign-row?` true of it.

    theorem s1  Nat implicit:[ a b ]  a b = explicit: h  b a =
    := h rfl ▸ end s1

- `elab` on the base: accepted. On 6e8f33929: "Lean does not read this command as its words say it", status 1.
- `convert` of `h ▸ rfl`: base "3 translated, 0 mixed"; head "2 translated, 1 mixed" (`:= lean[ h ▸ rfl ]lean`). `▸` stands 6,365 times in 2,102 files of Mathlib.
- Cause: a form without a descriptor is taken to have its last name as its sign. `Lean.Parser.Term.subst` has none, and its sign is `▸`; only `arrow` was made an exception.
- The unit tests pass, for they have no such kind. `tests/elab/text/grouped.lf` fails on the head; `same.lf` has the sign too (not run).
- Repair: rows.fs already has the table of exactly these signs (`sign-row`, "arrow, subst"). Put the form there and ask it, instead of a second list in ask.fs:

      : sign-row ( level left right "sign" "form" -- )
        parse-name sign-rows name-entry rot , swap , ,  parse-name counted, ;
      25 0 25 sign-row → arrow   25 0 25 sign-row -> arrow   75 0 75 sign-row ▸ subst

      : named-as-sign? ( c-addr u kind -- flag )
        >r 2dup sign-rows name-table-find ?dup if nip nip name-entry-data 3 cells + count then
        r> -rot last-part? ;

  Run in a copy: s1 accepted, grouped.lf gives its golden text, lean.fs, words.fs, round.fs and every-word.fs pass.
- (wip) `sign-by-name` is an IF chain on the kind with a third entry, `introMatch` / `intro`, which my table lacks. Make it rows of a table too. The list
  undescribed.txt is the right test. Plant a fault: the row of `▸` taken out.

### M1. The golden texts do not fit the head
`taken.lf` (line 78, `commas`) prints `[ lean[ 1 , 2 ]lean ]`, and `taken.out` has `[ 1 2 , ]`; with `grouped.lf` (H1) `make test-elab-text` cannot pass on this head. The new text for `commas`
is right (a parser by hand; still refused): renew taken.out. meanings, beside, spellings, grouped-other and opened fit. The parts 1 to 4 must be run once on the final head.
**Repaired**: taken.out, and with it pairs.lf and spellings.lf of tests/elab/convert, made again and read (`(g) 1` is `g 1 $` by the rule for a name behind its values; two commands of the file's own macros, named as Mathlib's, are Lean text; `below` has words). That run also showed a fault of the comparison: `∀ x, (∀ y, p)` was refused, for `apart` counted as a group in shape.fs. Repaired (`wraps-one`), tests in round.fs, fault `shape-apart-a-group`.

### M2. The 404 whole names of own-kinds.fs are typed by hand, and no test holds them to Lean
`tests/text/kinds_known.py` compares last names only. Two planted faults, `Mathlib.Slice sliceLHS` for `Mathlib.Tactic.Slice` and `Lean.Parser.Conv first` for `Lean.Parser.Tactic.Conv`, pass it and all nine unit files
that I ran. The effect is a right text refused, or a silent fall back to Lean text, after a typing error or a new Lean version.
- All 404 are right today: I asked pinned Lean with `import Mathlib` whether each is a syntax kind and is declared (7 s). The nine without a declaration are the parser's own: char choice group hygieneInfo interpolatedStrKind null num scientific str.
- Repair: make that a test, as the wip does for undescribed.txt: names from `forms:`, asked with `import Lean` in the tier (about 1 s) and with `import Mathlib` where it is there. My file: `review-round-forth/kindsm.lean`.
  It also prints kinds with the same last name that are not in the list (`Lean.Parser.Tactic.Grind.*`, `Lean.Parser.Attr.ext`, `PiLp.vecNotation` ..), useful at each new Lean version.
**Repaired.** `tests/text/kinds_known.py --lean LEAN [--mathlib DIR]` asks pinned Lean of all 404 whole names (with Lean alone, of those under `Lean`); a piece of elab_text.py runs it. Fault `own-kinds-a-name-of-nobody`. The kinds with the same last name that are not in the list are not printed: no test can judge them.

### M3. The second fence is tested as a word, not where it is asked
`src/text/round.fs:71`: with `if stx all-told? 0= if drop 0 then then` taken out of `comes-round`, no unit test and none of taken, grouped, meanings, beside notices it. The fault `round-strange-untold` changes `all-told?` itself, which lean.fs calls directly.
No golden text has the message "no word names" either (`unnamed-form+`, src/cli/text.fs). The design calls this a fence of its own, so it needs a test of the result: in lean.fs a tree whose words agree and which has one node that no word tells of, `comes-round` -> 0; and a fault on the call.
Two more lines that nothing notices when taken out (nine unit files; taken.lf, for the first also spellings.lf): `lean-again` in `field-base` (words.fs:464) and in `attribute-out`. `term-out` asks it again, so the first matters only for Lean text that has no words, before a field. Add such a text and `@[ lean[ .. ]lean ]`, or take the lines out.
**Repaired.** round.fs: a tree whose words agree and whose count does not gives place 0 (fault `round-second-fence-unasked`); lean.fs: the message says "no word names" (fault `round-unnamed-form-unsaid`). The two `lean-again` are needed: the new `tests/elab/text/again.lf` is refused at each when its line is taken out (tried by hand; no planted fault, for that needs the seeds).

### Low
- **L1. Leftovers.** `named-at?` (read.fs:275) has no caller any more. The comment of `piece-sign` (piece.fs:126) says "one of the two above", and there is one, `of-notation`. LEANFORTH_TEXT.md:567 names `own-kind?`, now `own-form?` and `library-kind?`; its table of modules has no
  row for strange.fs; line 492 says "Measured figures follow" (see Cost).
  **Repaired**, all of them; strange.fs has its row.
- **L2. `shape-free`** (shape.fs:89) is called by the test alone. If the slabs of `rn` live as long as the context, as those of `pc` do, say so in "State" of round.fs and move the word to the test.
  **Repaired**: the word is the test's, and "State" of round.fs says how long the slabs live.
- **L3. `['] shown-type catch if drop unshown then`** (statement.fs:110) takes every exception for an error of Lean's printer, "out of memory" (`rt-internal-panic`) and faults of our own too. Take the stack codes that a deep statement gives, and `throw` the others.
  **Repaired** with the bridge's `deep?`; any other THROW passes. Test in tests/cli/elab.fs, fault `statement-any-throw-the-printer`.
- **L4. One question, written twice**: `silent? .. more-text? 0= and` in `as-worded?` (text.fs:156) and `as-read?` (text-out.fs:73): `: read-whole? ( r -- flag ) dup silent? swap more-text? 0= and ;`. And in `read-as-grouped`:
  **Repaired**: `read-whole?`, `tried-with`.

      : tried-with ( closed? -- ictx r true | false )
        operands-closed made-read dup as-worded? if true else dec dec false then ;
      : read-as-grouped ( -- ictx r known? )
        false tried-with if true exit then  true tried-with if true exit then
        false operands-closed made-read false ;

- **L5. Walks over Lean's tree.** `strange-each` (strange.fs) and `node-inside?` (text-out.fs) are the third and fourth word with the loop "a node: its children, recurse", beside `leaves-each` (tree.fs) and `attributes-each` (met.fs). check-duplicates does not see it.
  One word in tree.fs, on this branch or as a plan row: `nodes-each ( i*x xt stx -- j*x )`, xt `( i*x stx -- j*x deeper? )`.
  **Repaired**: `nodes-each` in tree.fs, and with it `strange-each`, `node-inside?` and `attributes-each`. `leaves-each` stays: it is asked of leaves alone.
- **L6. `cells-exchanged`** (round.fs:45) is a general word: beside `cell-exchange` in lib/bounds.fs, with a test of the last cell (a loop that leaves one cell out is not noticed now).
  **Repaired**: in lib/bounds.fs, with a test to the last cell, fault `lib-cells-exchanged-last`.

## What was asked
- **One way only?** Yes in the code. Of 118 names that the branch dropped since 25e0841f5 none is left in src/text, the tests, the faults or the pages in its old meaning. Every fault on src/text, cli/text*.fs and statement.fs finds its old text exactly once. Rest: L1.
- **State.** No new VARIABLE or VALUE. Three context records: `rn` (round.fs; written by comes-round), `sr` (strange.fs; by the writer's words), `fo` (own-kinds.fs; once for each library asked). Written while loading only: `own-forms`, `libraries`, the brackets (`closes` aborts once the context is sealed).
- **Exceptions.** `finally` gives the first writer its text back on every path. A second reading that throws leaves the reader on the second text; only text-full or a fault gets there, and both end the file. Lean's objects: `ictx` and `r` are released on each path of `read-as-grouped`, `command-tree` and `comes-back?`.
- **Cost, user seconds, base / head** (gforth-fast, `elab`, other work on the machine). Short theorems: 1,200: 6.6 / 8.9; 2,400: 11.9 / 16.0. That is 1.7 to 1.9 ms for each, so linear. One term with 800 additions 3.8 / 4.0, with 1,600 4.2 / 5.0. Two notations of one sign, 12 in a row: 8.2 / 8.9. `convert` of 13 Mathlib theorems: 9.7 / 9.5 elapsed.
  The text before a command is copied for each command, so the cost is quadratic in bytes, but it does not show at 2,400 commands.
- **Language reference:** all 13 new words are there or on LF_PROGRAMS.md.

## Faults planted: 12
Noticed by the unit tests: a notation's `(` as Lean's, `only-names?` without `piece-applied`, `from-lean?`, `others-said`. By taken.lf: `lean-again` in `value-term-out`. By too-deep.lean: the `catch` of L3.
Not noticed: the call of `all-told?`, the two of M2, `field-base`, `attribute-out`, the last cell of `cells-exchanged`.

## Reuse
Searched: LIBRARY_WORDS.md's generated check (check-lib-callers: nothing new), check-duplicates (191 known groups, none new), `grep` over src for `cell-exchange`, walks over children, `name-table`, the signs of Lean's own source. Findings: H1 (a second list beside `sign-rows`), L4, L5, L6. `utf8-cut` is new in lib/bytes.fs with its caller, test and documentation.

## Forth style
forth-metrics on 16 files of the change: 1,070 words, 60 % of 1-2 lines, 39 % of 3-5, none longer, none without a stack comment, no line over 90 characters; globals 44 (imports, name tables, brackets; 1 VARIABLE), locals 155, deep shuffles 58. The ratchet holds.
The new files read well: short words, named fields, an example in each head. `closes` with one xt for each closing word is better than the chain of `..-ended?` it replaces. Style findings: H1 (wip), L4, L5.

## Run, and not run
Run: ten files of tests/text and kinds_known.py on Gforth 1.0.2; seven golden texts of tests/elab/text; about 30 runs of elab and convert; pinned Lean 4.35.0 with Lean and Mathlib; check-portable-forth, check-layers, check-forth-quality.
Not checked: Gforth 0.7.3 (none found under .tools or on the PATH), `same.lf --compare`, the golden texts of tests/elab/convert, conversion of a corpus, no-memory in the middle of a comparison, `warm`, the uncommitted repair.
Files: `/home/peter/code/LeanForth/.claude/work/text/review-round-forth/` (`cases/subst.lf`, `kindsm.lean`, `plant.py`, `fix/` with the repair of H1).

## Last look (`6e8f33929..3a7449bdb`), 2026-12-31

**GO. H1, M1 to M3 and L1 to L6 are closed; 2 new low findings, neither lets a wrong text through.** Private copy of 3a7449bdb, Gforth 1.0.2, the seeds with their index.

- **H1.** `▸` is accepted in `h k ▸`; `convert` of `h ▸ rfl` and of my 13 Mathlib theorems gives the base's text again. `intro | ⟨x, h⟩ => ..` and the step `subst` convert and are accepted.
- **M1.** taken, grouped, again and meanings give their golden texts. (beside, spellings, opened, same and tests/elab/convert not run by me: the four parts must pass once on the final head.)
- **M2.** `kinds_known.py --lean --mathlib` passes on all 404 names. **M3, L6** and the new conditions: six faults of my own (the call of `all-told?`, a form with a row that takes another sign, the row of `▸`, `wraps-one` with two parts, `cells-exchanged` one cell short, `nodes-each` that always goes deeper), each noticed.
- **L1 to L5** read, closed. Every fault on src/text, cli/text*.fs, statement.fs and lib/bounds.fs finds its old text once. Duplicates and library callers: nothing new. No word over five lines in the files changed.

**(1) A form with a row takes no other sign.** Right, and it can only refuse. A parser by hand that gives Lean's `arrow` node to `▸` is refused in `1 1 = 1 1 = ▸`.

**(2) `wraps-one`.** It hides no grouping that I could find. It drops a piece only if that has one part, so it leaves out a chain of single wrappings and never says which tokens stand together; a body that goes on after the parentheses is a piece with more parts.
Fifteen statements, each printed by `elab` with the grouping of its words: `∀ x, (∀ y, p) ∧ q` beside `∀ x y, p ∧ q` (also with `apart` and with `parens`), `∃` in `∀` with `→` inside and behind, `(∀ y, p) → q` in `∀`, `fun` in `fun` with `apart`, `fun x => x` applied, and `(∀ x, p)` and `(∃ x, p)` as a binder's type.

### N1. LOW. A body that is Lean text and begins with the binder's own sign is refused
`src/text/shape.fs`, `wraps-one`. `theorem b2  Nat explicit: x  lean[ (∀ y : Nat, x = y) ]lean ∀  := ..` is refused ("Lean's reading": the same with `apart`); the base accepts it, 6e8f33929 refused it too. The writer puts `apart` around the Lean text, and a piece around one *token* still counts as a group, for `first-part 0=` and `only-names?` are both true of a token.

    : wraps-one ( p -- p' | 0 )   \ the piece or token that `apart` puts a piece around; not x y
      first-part dup 0= if exit then
      dup next-part  over first-part 2 pick only-names? and  or if drop 0 then ;

Run in the copy: b2 is accepted as `∀ (x y : Nat), x = y`, the other fifteen say the same as before, round, lean, words and read pass. By hand: write `apart` behind the Lean text.
**Repaired**, with `row?` in place of the `pick`. Test in round.fs, a theorem in again.lf, fault `shape-apart-around-a-token`.

### N2. LOW. LF_PROGRAMS.md says that every sample is from programs.lf; the one with `Q( )` and `q( )` is not any more
Since the stand-in of programs.lean is not Mathlib's `Q`, `def quoted` there is Lean text, and no text run by `make test-elab-text` has these two words now. Say so on the page, and add a small file with `import Qq` to the pieces that run with `--mathlib`.
**Repaired**: `tests/elab/convert/typed.lean` with `import Qq` is a piece of elab_text.py that runs with `--mathlib`; the page has its text (the old sample had no `$n`, which the real `q( )` needs) and says when it runs.
