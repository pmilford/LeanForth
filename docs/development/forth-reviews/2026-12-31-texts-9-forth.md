# Forth review of tr-texts-9: FIX FIRST

Range: `9816b0ec9..1d55ffc50` (merge base with tr-batch-8; tr-batch-8 is not merged in). `src`: 48 files, +1507 -241.
(The branch has since moved to 6b83cc556, which changes no source.)
Findings: 0 high, 8 medium (1 missing test, 7 duplicates), 11 low.

Nothing wrong was found in what the code does: no leak of a name, no open block left behind, no crash. What stops it is
the project's rule that duplicates block. Each repair below is small; those marked "tried" were run against the tests.

Reviewer: an independent AI reviewer (Opus 5.6). The answers, in commit a046f103f, stand below each part.

## Medium: these first

**M1. Missing test and fault: the letters of names whose section has ended.** `src/text/scopes.fs`, `scope-ended`.
Without `dup names-before sc sc-letters slab-cut` the next name gets the old letters in front (`a`, section, `bbb`, end,
`c` is read as `bbbc`), so a variable would silently not be one. Planted: `tests/text/scopes.fs` still passes. Add, and
plant this fault (tried: it passes, and fails with the fault):

    T{ scopes-new s" a" scope-name+  1 scopes+ s" bbb" scope-name+ 1 scopes-  s" c" scope-name+  s" a c " names-are -> true }T

**M2. `name-before` is `name-pre`** (`src/bridge/renamed.fs:77`; `src/bridge/expr.fs:151`, the same field of the same
object). Delete it. `name-pre` is a macro, so for the one tick write `swap name-pre swap name-pre`. Tried:
`tests/bridge/paired.fs` passes.

**M3. `lined-renamed?` writes `lean-staged` again** (`src/bridge/units-compare.fs:83`; `src/bridge/units-check.fs:228`,
already required there). 36 tokens and four locals become, tried with `paired.fs`:

    : lined-renamed? ( place cinfo -- flag )
      over 0= if drop exit then
      swap placed-at swap unit-restaged  staged# rot lean-staged
      ok? if staged-renamed? else 2drop false then ;

"An Array of one" (`mk-empty-array x array-push`) also stands in `second-proofs.fs:127` and `session.fs:803`:
`: array-of-one ( x -- a ) mk-empty-array swap array-push ;` beside `array-push` in `rt/array.fs`.

**M4. `before-colon` is lib's `before-char`** (`src/text/signs.fs:43`; `src/lib/bytes.fs:188`, used 20 lines below it).
Seven locals in two frames, one of them hiding read.fs's `rest`. Tried, the four test files pass:

    : before-colon ( c-addr u n -- c-addr u' )
      >r 2dup [char] : before-char nip  tuck = if drop r> else rdrop then ;

**M5. `bracketed+` is `by-parens part+`** (`src/text/command.fs:139`; `src/text/piece.fs:297`). Tried, tests pass.

**M6. Which kinds are quotations of syntax is typed twice**: `syntax-quote?` (`src/text/words.fs:120`) and `kept-as-data`
(`src/text/same.fs:150`). A fourth kind added to one only would be compared loosely. It also asks up to four `kind-is?` of
every node that `holds-quote?` and `pattern-known` walk. One table, looked up once, as `collection?` does:

    name-table: syntax-quotes   syntax-quotes these-names quot quotSeq dynamicQuot
    : syntax-quote? ( stx -- flag ) dup syntax-quotes kind-value 0<>  swap s" matcher" kind-is? or ;

and same.fs asks that table beside its own. Tried (words.fs alone): five test files pass.

**M7. The four shares of a text are spelled out four times over**: `.shares`, `j-counts-of`, `counts-read`, `commands#`
(`src/cli/text-out.fs:243-329`). This branch had to touch each to add "with a picture"; one forgotten is a wrong sum in
`elab --all`. The xt argument is right; the fields want a table, as `cmp-keys`/`cmp-texts` in elab.fs: the four fields
side by side, `: share ( k -- a-addr ) cells wt wt-translated + ;`, `share-keys`, `share-texts`, and `4 0 do` in each.

**M8. Two small ones of one kind.**
- `?the-file` (`src/cli/elab.fs:331`) contains `lf-file?`, defined at :394. Move `lf-file?` up and use it.
- `simple-pair?` (`src/bridge/paired.fs:66`) and `simple?` (`src/bridge/staged.fs:331`) both decide which kinds the
  renaming takes: `: renamable-kind? ( kind -- flag ) kind-opaque 1+ u< ;` once, in `compare.fs`.

**Answers: all eight repaired.**
- M1: the test and the fault `scope-letters-left`, caught. (2027-01-01: that "caught" came from the author's own runner and proves nothing; run anew with `scripts/mutants.py` on batch ten's joined head, and caught: see "The planted faults, run anew" on the [trust page](2026-12-31-texts-9-trust.md).)
- M2: `name-pre` alone. M3: `lined-renamed?` asks `lean-staged`; `array-of-one` in `rt/array.fs`, five callers. M4: `before-char`. M5: `by-parens part+`.
- M6: one table, `kept-as-data` (same.fs), where a quotation of syntax has the number `quote-kind`; `syntax-quote?` asks it. A second table would have been one more global.
- M7: `share`, `share-keys`, `share-texts`; `.shares`, `j-counts-of`, `shares-read`, `commands#` and `in-full?` walk them.
- M8: `lf-file?` stands above `?the-file`; `renamable-kind?` in compare.fs, asked by both.

## Low

- **L1. Set by hand, not restored on a THROW**: `cp-names` (`paired.fs:73`), `sd-renames` (`staged.fs:328`),
  `pictures-asked` (`text-out.fs:93-96`). Harmless today: the next `tallies-new`, `staged-free` and command clear them.
  `cell-with` is there for it: `[: ['] expr-renamed same? ;] ['] name-renamed? cp cp-names cell-with`, and the same with
  `true sd sd-renames`.
- **L2. Leak on a malformed line**: `init-read` (`units.fs:379`) counts n and p up before `ended` can THROW, and
  `units-read` catches it and goes on. Count them in the last line: `n counted p counted 0 ctor-2`. `told-texts-read` has
  the same older fault.
- **L3. A count over named fields**: `un un-list 7 cells bounds held-all-go` (`units.fs:147`). A field put in between is
  released as an object or forgotten. Make the seven a sub-structure: `un un-arrays /un-arrays bounds held-all-go`.
- **L4. Two numbers in one cell without a check**: `line-place` (`units-compare.fs:47`): declaration 2^20 of a unit
  becomes one of the next unit. Not reachable in practice; an object `k box d box 0 ctor-2` needs no bound.
- **L5. A record used as global variables**: `lfc-fresh` (`check-lf.fs:90`) clears six fields by name, two of them new:
  a forgotten one keeps the last text's answer. A sub-structure and `lfc lfc-run /lfc-run erase`. `pg-good` (`paired.fs`)
  is a flag register that `bad-pairing` clears from three places: let the steps answer flags, and store the result once.
- **L6. `paired.fs`, the same question by hand**:
  - `lean-number swap own-number swap` three times: `: numbers-of ( i j -- nat1 nat2 ) lean-number swap own-number swap ;`
  - `members#` and `entries#` count by hand (`swap 1+ swap`); one `array-count-if ( i*x a xt -- i*x n )` in `rt/array.fs`.
  - `also+`, `entry-there?`, `entry-lacks+` thread a flag to ask "is there one": an `inits-any?` made of `array-first`.
  - `each-only` uses `2 pick`: take the xt as a local.
- **L7. Locals taken to be pushed back.** Two strings or numbers on four or more locals: `entry-renamed?` (paired.fs),
  `?own-word` (words.fs:258, five). Taken and returned: `assigned-pattern`
  (patterns.fs; `one-pattern 2>r part+ 2r>`), `goes-here?` (renamed.fs), `number-at?` (paired.fs), `nth-alike?`
  (compare.fs), `extension-named` (inits.fs), `outer-part` (signs.fs), `?text-local` and `named-behind?` (open.fs).
  The `-at?` group is forced by `any?`/`find-index`, which keep the arguments: leave those.
- **L8. General Array words in the wrong house**: `arrays-alike?`, `nth-alike?` (`compare.fs:322-331`) belong in
  `rt/array.fs`; `none-so?` (inits.fs) too, there as `every?`-like, which also ends the double negations
  `no-named-pair?`, `no-extension?`, `none-so? 0=`. `init-names` is only another name for `pair-parts`.
- **L9. Same refusal, fourth copy**: `cli-old-text-misplaced?` (`leanforth.fs:1336`) is the chain of
  `cli-steps-`, `cli-elab-fuel-`, `cli-elab-misplaced?` once more. A table of option field and text, walked once.
- **L10. Message**: a text that ends inside `struct[` of a pattern says "'field' and a name stand in the struct[ ]"
  (`patterns.fs`, `struct-part` gets an empty token). `parts-by` should refuse an empty token: "no ] ends this pattern".
- **L11. `target` loops over `of[`** (`actions.fs:125`): `x of[ T ] of[ T ]` gives `((x : T) : T)`. With `if` for
  `begin while repeat` the tests of `actions.fs` and `action-words.fs` pass, so either is untested: use `if`, or test two. `of[` has no entry in
  `LANGUAGE_REFERENCE.md`, and this branch gives it new places.

**Answers.**
- L1 repaired: `cell-with` for `cp-names` and `sd-renames`; `in-pictures` ( i*x xt -- j*x ) takes the place of `pictures-asked`.
- L2 repaired in `init-read` (test, fault `init-read-leaks`), and the name in `told-texts-read`; its list of texts can still stay behind when a `%` in a later field is wrong. Such a line ends the check.
- L3 repaired: `/un-arrays`, the first part of the record, so that its names serve. L4: a declaration without room gets the place 0, which is never renamed.
- L5 repaired: `/lfc-marks`, erased; the steps of `paired.fs` answer flags and `pg-good` is stored once.
- L6 repaired: `pair-numbers`; `counted-if` counts for `members#` and `entries#`, `array-first` asks for `entry-there?` and `entry-lacking?`; `every-only?` asks with the library's `all?`.
- L7 repaired in all of them (`assigned-pattern` is `assigned` and `same-named?` now). After the owner's rule on locals of the same day no word that this branch wrote or changed has locals left. The quality ratchet is back at its earlier numbers but for five files, by one or two uses each: `compare` (one shuffle), `actions` (one use of the return stack), `arms` (two: the list opened in `before-where-def` is kept there), `open` (two shuffles in the loop over a text's names) and `patterns` (one).
- L8 repaired: `arrays-alike?`, `array-every?` in `rt/array.fs`, without the double negations; `init-names` is gone.
- L9 repaired: one table of the options that only a text takes. L10 repaired: "the text ends inside this pattern" (fault `pattern-end-untold`).
- L11 repaired: one type, with a test of two (fault `target-types-twice`); `of[ ]` is in LANGUAGE_REFERENCE.md. The guard in `expected-named` is gone.
- `tests/bridge/units.fs` in the reviewer's copy: it neither hung nor lacked a file. Without `scripts/with-scratch.sh` it reads what an earlier run left in `/tmp`, ends with status 1, and its one line of result stood behind a warning. It now says that it is to be run through that script.

## Words over 25 tokens

430 new or changed words, average 14.25 tokens; 54 over 25, 23 of them new names.

**Split now** (new, or grown in this branch):

| tokens | word | how |
|---|---|---|
| 52 (44) | `?own-word` text/words.fs:258 | the three cases are three words: no row; a row that holds elsewhere; a row that holds |
| 46 (39) | `counts-read` cli/text-out.fs:325 | M7 |
| 42 | `parts-renamed?` bridge/renamed.fs:90 | `anonymous-either?` with its answer, and `: fronts ( n1 n2 -- n1' n2' )` |
| 41 | `macro-out` text/grammar-words.fs:26 | `macro-parts-out`, `macro-names-known`, then value and end |
| 38 (24) | `constants-compared` bridge/units-compare.fs:54 | the body of the loop: `constant-compared ( k own# read? i -- )` |
| 37 | `odd-assigned?` text/words.fs:613 | below; serves `odd-record?` and `odd-field-name?` as well |
| 36 | `renamed-parts?` bridge/staged.fs:322 | `near?` and it are the same chain of questions: a table of steps walked with `all?` |
| 36 | `lined-renamed?` | M3 |
| 36 | `parts-by` text/patterns.fs:53 | the comma: `: ?comma+ ( p more? -- p )` |
| 35 | `picture-token` text/piece.fs:194 | `kept-token` and it share "where the kept text begins, append, token, mark" |
| 34 | `init-entries` bridge/inits.fs:37 | `: both-lists ( a -- entries )` and the check of their shape |
| 34 | `start-out` text/grammar-words.fs:62 | the name or `_` as `start-head-out` |
| 31 | `names-decide` bridge/quoted.fs:88 | `names-quoted?` asks what `of-both` asks again |

    : signs-at? ( stx i -- flag ) child-of leaves# 0<> ;
    : odd-definition? ( stx -- flag )
      dup s" structInstFieldDef" kind-is? 0= if drop true exit then
      dup 1 signs-at? if drop true else 2 child-of odd-part? then ;
    : odd-assigned? ( null -- flag )
      dup 0 signs-at? over 1 signs-at? or if drop true else 2 child-of odd-definition? then ;

**Can stay** (lists of one action each, help text, or within three tokens of the limit; old size in brackets):
`cli-check-usage.` 104 (100), `check-command` 73 (71), `reading-new` 45 (41), `universe-name?` 42 (42), `none-taken` 41 (35),
`tallies-new` 39 (32), `compare-free` 38 (28), `heads-alike?` 34 (26), `init-read` 34 new, `j-compared` 32 (31),
`words-or-pictures` 31 new, `walkers-out` 31 (31), `match-act-out` 30 (27), `slabs-ready` 30 (34), `module-taken?` 29 (24),
`units-let-go` 29 (41), `tree-out` 29 (22), `aim-out` 29 (32), `asked-kind?` 29 (36), `unit-compared` 28 (30),
`command-line` 28 (46), `compared-now` 28 (27), `taken-in?` 28 (11), `?the-file` 27 new, `t-compared` 27 (26),
`.shares` 27 (8) and `j-counts-of` 27 new (both M7), `if-fitting-words` 27 new, `opened-pattern` 27 new,
`quote-open?` 27 (19), `outer-part` 27 new, `pattern-known` 27 (2), `arrays-alike?` 26 new, `lists-one?` 26 new,
`staged-renamed?` 26 new, `catch-words` 26 (26), `picture-out` 26 new, `?as-the-words` 26 new, `ends-itself?` 26 (18),
`scope-noted` 26 new, `simple-value-out` 26 (25).

**Answers.** The thirteen are split. So are ten others that were new in this branch: `init-read`, `lists-one?`, `staged-renamed?`, `opened-pattern`, `if-fitting-words`, `picture-out`,
`?as-the-words`, `scope-noted`, `.shares`, `j-counts-of`. `lists-one?` and the older `rules-alike?` were the same walk: `tuples-alike?` serves both. No new word has more than 25 tokens. The older words that
grew stay as the list above says: each is a list of one action a line, or a chain of refusals in the order of Lean's own.

## Reuse

Searched by stack effect and body in `src/lib`, `rt`, `bridge`, `text`, `cli`, `il`: prefix and last part of a Name; text
before a character; text one of several; Array of one, count-if, any, all, pairwise; packed pairs; a cell set while an xt
runs; parentheses around a piece; kinds in a table; the `.lf` ending; stage of one constant. Found: M2 to M8, L6, L8, L9.
`check-duplicates.py --new-words` names only bodies of `n ctor-get` (field names, except M2); its whole-tree run finds no
new group, because these copies differ in their stack handling. `check-lib-callers.py`: clean. No new file in `src/lib`.

## Failure paths, state, style

- 76 texts read by hand with `tests/text/reading.fs`: unfinished `struct[`, `` `[[ ``, `` `( ``, `` `(tactic| ``, `where-def`,
  `initialize`, `macro`, `macro_rules`, `if:[`, `try[`, `termination-by[`, comments, `@[`. All are refused with a place, none
  THROWs, and after 17 of them an ordinary `def` was read correctly.
- No new module-level state: `scopes`, `rn`, `pg` are context records with teardown; names of earlier commands are
  copied for each command (linear, no cost seen).
- Borrowed and owned values in `bridge`: followed by hand in all new words; only L2.
- `forth-metrics.py --words 10`, 48 files: 4165 words, 61% of one or two lines, 38% of three to five, 17 longer (all in
  `cli/leanforth.fs`, older), no stack comment missing, 494 locals, 152 deep shuffles. `check-forth-quality.py`: holds.

## What was run, and what not

Gforth 1.0.2, one process at nice 15, private copy: the ten test files of `tests/text` that the changes above reach, and
`tests/bridge/paired.fs`, pass unchanged. Ten planted faults: five noticed, two open (below); not noticed: M1, L11, and the `next-part 0<>`
guard of `expected-named` (`grammar.fs`; the answer is the same without it, so the guard can go).
A wrong unit in `placed-at` and a list not released in `fn-free` are not noticed by `paired.fs`; `tests/bridge/units.fs`
did not run to its end in my copy, also without a fault, so whether it notices them is open.


Not checked: Gforth 0.7.3, the full suites, comparisons with Lean, `convert` and `check` on real files with seeds, speed;
meaning and trust (another reviewer). This AI review does not replace the owner's review of trusted parts.
