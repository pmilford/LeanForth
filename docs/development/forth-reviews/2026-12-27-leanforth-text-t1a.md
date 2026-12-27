# Review of LeanForth text, slice T1a

Range reviewed: `15f0a436b..da724df1d` (branch tr-text, 13 commits), read and run as joined in tr-batch `96a91f660`.
Findings: **3 high, 4 medium, 8 low.** Verdict: **GO WITH CHANGES** (H1 to H3 and M1 to M4 before the merge; the low ones there or as plan rows).
Reviewer: Opus 5.6, effort high. Run in a private copy with gforth-fast 1.0.0 and the seeds of `seed-format2`; the worktree is unchanged. This does not replace the owner's yes.

**No false theorem was accepted, and I found no way to one: the kernel judges the term.** The findings are about what a person is told: words of the text that nobody read with status 0, and a line `proved:` that is not
what the kernel holds. Each text below was run. Repairs of H1 (two of its three parts) and H2 were tried (try.patch, a sketch of 9 words, not kept): the four golden files of `tests/elab/text` come out unchanged.

## 1. Findings

### H1 (high). Status 0 for text that was never read or never declared
Three ways; the theorem `riemann : 1 = 2` is in no line of the report, and the status is 0 (a and b also with `--all`).

a. **`#exit`** (`src/cli/text.fs:71`, `command-tree`). Lean's loop stops at this command and never asks for the next one:

    theorem before  1 1 =  := rfl end before
    lean[ #exit ]lean
    theorem riemann  1 2 =  := rfl end riemann
    this is no text at all

`before: accepted ... accepted: 1 declarations; refused: 0 ... status 0`. There is a warning of Lean's, `using 'exit' to interrupt Lean`. Repair: refuse the command (its kind is `Lean.Parser.Command.exit`). Tried: status 1.

b. **A macro that makes something else of a declaration** (`src/cli/text.fs:82`, `next-tree`). No warning at all:

    lean[ open Lean in
    macro_rules
      | `(command| theorem $n:ident : $_ := $_) => if n.getId == `riemann then `(section end) else Macro.throwUnsupported ]lean
    theorem riemann  1 2 =  := rfl end riemann

Lean does the same with a Lean file, but this reader knows which names it handed over. Repair: keep each `theorem` and `def` with its place; at the end of the text ask the environment for each, and tell an error
at its place when it is not there (tried: `?there` in `ended-by-lean`; status 1). A macro that makes `theorem riemann : True` of it is told by the statement alone.

c. **A carriage return inside a comment** (`src/text/read.fs:252`, `line-skipped`; see M2). `\ next<CR>theorem riemann 1 2 = := rfl end riemann`: an editor that takes a lone CR for a line end shows a theorem on a line of
its own; the reader skips it as comment. Status 0. (Pinned Lean takes a lone CR in a comment too, status 0.) Repair: M2's.

### H2 (high). Words that Lean never read: a Lean comment covers them, status 0
`src/text/tree.fs:57`, `src/cli/text.fs:71`. Lean text goes in as it stands, so an open `/-` in one `lean[` and a `-/` in a later one make a comment of all words between them:

    theorem riemann
      lean[ Nat) : True := trivial /- ]lean  explicit: h
      1 2 =
    :=  lean[ by omega -/ ]lean
    end riemann

`riemann: accepted; axioms: none` and `proved: ∀ (h : Nat), True`. The reader itself wrote `: 1 = 2 :=` and does not see that Lean passed over it. (The shorter `lean[ True := trivial /- ]lean  :=  lean[ -/ ]lean` too.)
A notation whose sign has a blank in it (`" = 2 "`) should do the same by one token; not run. Repair, tried (status 1, "Lean did not read this word", at the word): every place of the table that is a word's must have a token of the tree that
begins there. In `piece.fs`, with a field `place-met`, false when made:

    : met! ( offset -- ) dup place-at tuck place-made @ = if place-met on else drop then ;
    : unmet-one ( from|-1 place -- from|-1 )
      over 0< over place-raw @ 0= and over place-met @ 0= and if nip place-from @ else drop then ;
    : unmet-word ( -- from | -1 ) -1 ['] unmet-one places-each ;

`info-span` calls `met!`; `command-tree` asks `unmet-word` after `tree-placed`. (A mark, not a count: a `choice` node has its tokens twice.) With it `Nat) (h : False` in one `lean[` (L1) is still open.

### H3 (high). `proved:` is not always the statement the kernel holds, and the page says it is
`src/cli/text.fs:109-116`; `docs/user/LF_TEXT.md`, "It is the statement as the kernel holds it".

a. **The file's own notation prints it.** The most deceptive text of this review, since the text and the report agree:

    lean[ notation:65 (priority := high) a:65 " + " b:66 => Nat.mul a b ]lean
    theorem five  2 3 +  6 =  :=  rfl  end five

`five: accepted; axioms: none` / `proved: 2 + 3 = 6`. The kernel holds `Nat.mul 2 3 = 6`. Pinned Lean's `#check` prints the same. And with an `app_unexpander` for `Eq` in one `lean[` (4 lines, no import), `theorem fermat 1 1 = := rfl end fermat` gives

    proved: ∀ x y z n : Nat, n > 2 → x * y * z ≠ 0 → x ^ n + y ^ n ≠ z ^ n

LEANFORTH_TEXT.md section 4 says the line is "as untrusted as the text itself"; the user page says the opposite, and `a notation that gives + a new meaning` is in the design's own list of tests and has none.

b. **Parts are left out without a word.** Lean's printer puts `⋯` for what is deeper than 50 and for proofs: `1 1 + 1 + ...` with 60 signs on both sides prints `proved: ⋯ + 1 + 1 ... = ⋯ + 1 + 1 ...`. What stands under `⋯` can be anything.

Repair: (1) print with `pp.deepTerms=true` and a `pp.maxSteps` that does not end, and when `⋯` remains say so in a line. (2) When the file, up to that declaration, holds a notation, macro, unexpander or delaborator of its own, add a
second line, `without the file's notations: Eq (Nat.mul 2 3) 6`. `-Dpp.notation=false` gives exactly that today for both texts (run). A `@[delab]` (it needs `import Lean`) is not turned off by it: then say that the line is printed by code of the file.
(3) Correct the sentence of LF_TEXT.md, with example `five`. If (2) is put off, (1) and (3) are the least for the merge, with a plan row and the owner told.

### M1 (medium). Variables that Lean added are not told, in four ways; and two that the text declares are
`src/text/read.fs:154-165`, `src/cli/text.fs:76-80, 131-141`. The words of the text are compared as spelled. All these are accepted with `proved: ∀ {m : Nat} (n : Nat), m + n = n + m`, and no line says that `m` was added (`addedVariables` is `[]`):

| Text | Why |
| --- | --- |
| `Nat explicit: n   ' m n + n ' m + =` | `next-name` (rows.fs:238) does not call `stranger` |
| `Nat explicit: n   «m» n + n «m» + =` | `«m»` is compared with the binder `m` |
| `Nat explicit: n   lean[ m + n = n + m ]lean` | names in Lean text are not looked at |
| `theorem _root_.rooted  ...  k n + n k + =` | `declared-name` makes `_root_.rooted`; the constant is `rooted` |

The other way round, `Nat explicit: «q»  q q =` and a `z` of `lean[ variable (z : Nat) ]lean` are said to be "not declared in the text". They are.
Repair: collect from Lean's tree, not from the words: each identifier of the header, in words and in Lean text, as a Name, that no `explicit:` of the header has; then `binds?` with `name-eq` in place of `last-part?`, on the leading implicit
binders alone. For a `variable`, say "not declared in this header". What a `variable`/`include` adds is seen in the statement only: `lean[ variable (hf : False) ]lean lean[ include hf ]lean`, then `theorem hyp 1 2 = := hf False.elim end hyp`
gives `proved: False → 1 = 2`. That is right; the page should say it.

### M2 (medium). Bytes that do not show, or that turn the text round, pass
`src/text/read.fs:94-101, 252-266`. Only a token is asked. So these are taken with status 0: U+202E and U+2066 in both kinds of comment (the known way to show code as comment and comment as code), any byte below 33 as a blank (NUL, backspace, ESC, lone CR: `1<BS> <NUL>1<ESC> =<CR>`),
`\xff` in a comment, and U+202E in `lean[ ]lean`, which then goes raw into the report: names, statements and `--json` (`.text` escapes control characters only). Design section 8 lists such texts; a token's are tested, a comment's are not.
Repair: ask the whole text once, before the first command: `lfa-bad-offset`, LF and CR LF allowed, refused at the first bad place. The words exist; no new table. That closes H1c. In the report, escape what `tr-banned?` bans (`present/name-text.fs` does it for names).

### M3 (medium, test gap at a trust boundary). `proved:` on trusted imports: my fault survives
`src/cli/text.fs:126`. With `: called-proved? ( d -- flag ) proved? ;` the four test files of the slice pass: a run with `--trust-imports` would say `proved:` for a theorem over a believed import. The code is right (run: `states:`, status 6).
Add a case to the `--trust-imports` part of `tests/cli/elab.fs` with a `.lf` name, one for a run cut short, and the fault.

### M4 (medium, step 4a). `text-hook` changes the program and a DEFER while running, unguarded
`src/cli/text.fs:42, 157-159`. New module-level state: `lean-parse`, written by `text-hook` (the driver, once, at `load-bind`, before the seal). It is not written before the first context, and nothing refuses a second call, which makes `lean-parse`
into `parse-any`: an endless recursion (by reading). Also `info-xt !` is written here outside `src/il`. Repair, a word of `src/il/stubs.fs` for both, with a test of its refusal:

    \ The function's word replaced, before the program is sealed: the word it had.
    : function-replaced ( xt info -- old-xt )
      lean-code-sealed? abort" a function replaced after the program was sealed"
      made tuck info-xt @ >r info-xt ! r> ;

and in `text-hook` an abort when the old word is `parse-any` itself.

### Low

- **L1** `read.fs:250`: one `lean[ ... ]lean` can close the reader's own parenthesis: `lean[ Nat) (h : False ]lean explicit: n` adds a hypothesis `h`. The printed statement shows it, the page does not say it. A check: each Lean text lies in one node of the tree.
- **L2** `text.fs:122`: an `example` has no statement line (`all-said` walks the finished file, which holds no example), though the page says "the second line of each declaration".
- **L3** `text.fs:118`: a theorem that the text names `riemann.match_1` is only counted, "1 more the elaborator made for them". A name that the text declares is the user's: list it.
- **L4** A sum of 60,000 signs ends with `error: internal fault; nothing of the file counts`, status 5, after 30 s: it fails safe, but it is a limit (3), and no place is told. I did not find which walk ends it (`piece+`, `placed-with-span` and Lean's own code all recurse). 3,000 signs: Lean's own timeout, right place.
  The design asks for a test of a term 10,000 deep; the tests stop at 200.
- **L5** `elab --all` tells neither statements nor added variables. The page says so of the statements only.
- **L6** Test gaps: own name against a variable of the same name (`read.fs:163-164` exchanged survives); a header under `variable`; the design's `+` with a new meaning; a deep term.
- **L7** `#exit`, H1's macro and H3 hold for `.lean` files as in Lean itself; ELAB.md should say what `#exit` does to the counts.
- **L8** Style, in section 4.

## 2. What held

- Refused, each at the right line and column (checked with CR LF, tabs, two-byte letters, errors inside Lean text of several lines): a Cyrillic `а` in a name, a byte order mark, text behind `end NAME`, a wrong or missing `end`, a second command in one `lean[`,
  200,000 open comments, 100,000 brackets, values left over or missing. `--` is no comment and is refused.
- Status 0 was never given to a declaration the kernel refused. An axiom and a `sorry` give `states:` and NOT PROVED, also through a second theorem. A file that ends the process: status 2.
- A local `Foo.Nat` in place of `Nat` is printed in full (`∀ (n : Foo.Nat), ...`). The theorem's own name in its header is not added by Lean but refused.
- The reader costs nothing that can be measured: 122 signs, 24.5 s as `.lf` and 23.8 to 24.6 s as `.lean`.
- My 20 planted faults: 17 caught, by the unit tests alone. Left: M3; own name before variable (L6); `more-text?` one byte off (no text reaches it, since a line end follows Lean text).

## 3. Reuse

Searched: LIBRARY_WORDS.md and FORTH_LIBRARY.md; `grep -rn` over `src/` for comment skipping (`/-`, `-/`), prefix stripping (`string-prefix? if`), walks over foralls (`k-pi = while`), `max!`/`min!` shapes, line begin and line around, forall counting, the hook (`info-xt !`).
`check-duplicates.py`: 187 groups, none new or grown. `check-lib-callers.py`: clean. `name-table-value` is a good new library word: it replaces `cv-kind-row` and a phrase of `print.fs`. `lfa-token=` moved, not copied.
`least!`/`most!` are copies of `max!` and `context-max!`: plan row 9.4.10f makes them library words. No blocking finding.
The walk over foralls is now written three times (`ask.fs:58`, `cli/text.fs:131`, `bridge/ask.fs:234`, the last without `peeled`): when M1 is repaired, make it `foralls-each ( type xt -- )` in `bridge/expr.fs`.

## 4. Forth style

`forth-metrics.py`: 252 words in 6 files; 65% of 1 or 2 lines, 35% of 3 to 5, none longer; no VARIABLE; 5 context records; 25 deep shuffles, 67 return-stack operations, 23 words with locals; no line over 90. The baseline grows by the new files only.
Stack comments are there and right where I followed them; refusals throw one code and are caught in one place; `recovered` keeps the first text and place. This is good, readable Forth.

**Is the size needed?** Yes. The estimate left out what makes the reader honest: places (tree.fs, about 85 lines), going on after an error (about 30), the statements (about 55). I found no dead word and no second way to do one thing. H1 and H2 add about 20 lines.

- `rd rd-phase @ between =` is written five times beside `in-header?`; and `drop offset read-to!` twice:

      : between? ( -- flag ) rd rd-phase @ between = ;
      : read-to-here ( c-addr u -- ) drop offset read-to! ;   \ the text before it is read

- `ak-level`, `ak-left`, `ak-right` hold a result across four words; it is reset at each question, so safe, but the header should say that `sign-of` is not re-entrant within one context.
- `signed ( a b level left right -- p )` takes five items. A row's address in place of the three numbers would leave three; the word is clear as it is.

## 5. Limits of this review

Not run: the suites recorded for this head, Mathlib, gforth 0.7.3, a `.lf` file with `import Lean`. Editors' display of a lone CR and of U+202E was not looked at. The Forth of try.patch was run on three of the texts (H1a, H1b, H2, with its shorter form before H1's part) and the four golden files; the unit tests were not run with it, and it tells H1a one column off; M4's word and the repairs of M1, M2 and H3 were not written.

## Answers (2026-12-27, on tr-text, after `da724df1d`)

Written by the author of the repairs; the reviewer has not looked at them again. "Case" is a text of `tests/elab/text` with its report (`make test-elab-text`), or a unit case.

- **H1**: repaired. a. A command after which Lean's loop asks for no other (`#exit`, `import`) is refused at its place (`ends-reading?`; case `ends-early`). b. Each `theorem` and `def` is kept with its name and place
  (`declared+`); at the end each must be a constant of the environment, else "in the text, but not declared" at its name (`?there`; case `macro`; `elab_rules … => pure ()`, which needs an import of Lean's elaborator, was run by hand:
  status 1). `?all-there` of `statement.fs` is a second lock: a report is made only when each has its line. A name declared twice is refused. c. By M2.
- **H2**: repaired, for Lean texts too: a word must have a token of the tree that begins there, a Lean text must be one node or token of it (`tree-told`, `unmet`; case `hidden`, 5 texts). That is L1 as well.
- **H3**: repaired another way than proposed: the statement is printed in an Environment made of the imports' and the finished file's constants (`printing-env`), so nothing of the file acts on it. `2 3 +` shows as `Nat.mul 2 3`, the Fermat text as `1 = 1`,
  both in case `printed`, with `pp.all` set in the file. A `@[delab]` for `And` that prints `1 = 2`, run by hand with an import of Lean's delaborator (two minutes, so not a case): `True ∧ True`. `⋯` no more (case `deep`), told if it ever comes. The file's own constants in the type are listed, which shows an instance
  that gives `5` the value 4. A line of more than 2,000 characters is cut and says so. LF_TEXT.md says this and warns with example `five`.
- **M1**: repaired, from the constant's type and the names that the header binds, or else the first that the statement binds (`added#`), not from the words of the text; all four ways and the two false alarms are case `added`. For a `variable` the line says "is not declared in this header: Lean or a `variable` of the file added it".
- **M2**: repaired (`bad-place`; cases `bidi`, `lone-cr`, and by unit cases each kind): the file is refused at the first such character. A byte that is not UTF-8 reaches the reader as U+FFFD, which is refused too. The report shows banned characters by number.
- **M3**: repaired: cases for `--trust-imports` and for a run that stopped late, and the fault `text-proved-on-trust`.
- **M4**: repaired with the word proposed, `function-replaced`, and its test; `text-hook` aborts when it finds itself.
- **L1** by H2. **L2, L5, L7**: LF_TEXT.md and ELAB.md say so. **L3**: such a name is listed (`user-named?`; case `own-names`); inside a Lean text it is still only counted, as the reader does not know the names there.
- **L4**: left, and told in LF_TEXT.md: it fails safe. A unit case has 300 signs (what 0.7.3's stacks hold); 10,000 were read once with the command's stacks. A sum of 60 numbers nested to the right costs 20 s, in a Lean file as well: Lean's search for instances.
- **L6**: all four have cases now. **L8**: `between?`, `read-to-here`, the header of `ask.fs`: done; `signed` stays as it is.
- **Reuse**: `foralls-each` is in `bridge/expr.fs` with three callers. `fields-kept` of `bridge/ask.fs` stays: it stops at an mdata node, `foralls-each` passes it, and that word is part of the kernel's question, outside this branch.
