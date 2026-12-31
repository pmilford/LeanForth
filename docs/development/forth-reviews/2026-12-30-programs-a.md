# Review: words for programs in LeanForth text, branch A (Forth and meaning)

Range `2db7b5432..86e134eb9` (branch tr-programs-a). **11 findings: 2 high, 4 medium, 5 low.**
**Meaning: GO WITH CHANGES** (P1, P2 before the merge; P3 its sentence now, its word as a plan row). **Forth: GO WITH CHANGES** (P4, P5, P6 before the merge).

Reviewer: independent Forth reviewer (AI, Opus 5.6), read-only. An AI review does not take the place of the owner's yes. Files and the patch that was tried: `REVIEW-programs-a-files/` beside this page.

## Findings

### P1 (high, older than the branch): behind `open-scoped[ A ] in` a sign can be grouped otherwise than the text says, and the theorem is accepted

`src/text/command.fs`, `scoped-all`; `src/text/ask.fs`, `opened-before?`. Run (`a8.lf`): in A `scoped infixl :70 " ⊹ "` is a product, outside `infixl :50 " ⊹ "` is a sum.

```text
open-scoped[ A ] in
theorem t1
  1 2 + 3 ⊹ 7 =          \ reads (1 + 2) ⊹ 3
:= by by-decide
end t1
```

Report: `t1: accepted`, `proved: 1 + 2 * 3 = 7`. The reader asks only the signs that are open now, takes level 50, writes no parentheses, and Lean reads the line with A's sign. The base 2db7b5432 does the same. The branch repairs exactly this for `open A in`, and leaves `open-scoped[ ] in` out by a stated decision that speaks of names only (design, section 11). It needs an open sign of the same text with another level; `convert` is safe, since it reads back. Mathlib has 973 lines `open scoped .. in`.
`open[ A ] hiding[ b ] in` is right as it is: Lean does not open A's signs there (tried in pinned Lean).

Repair, tried (`repairs.patch`): two lists, the opened namespaces for names and those whose signs are open.

```forth
: scope-noted ( c-addr u -- ) rd rd-scopes slab-2push ?room ;
: open-noted ( c-addr u -- ) 2dup scope-noted  rd rd-opens slab-2push ?room ;
: opens-of ( slab -- opens )   \ owned
  3 asked counted swap  [: 2@ with-opened ;] swap slab-each ;
: opens-now ( -- opens ) rd rd-opens opens-of ;
```

`opened-before?` asks `rd-scopes`; `scoped-all` and the writer's `open-scoped-out` note theirs. With it the text above has the parentheses, and Lean refuses it as ambiguous, as it does behind `open-scoped[ A ]` without `in`. A test in lean.fs and a planted fault are to be added.

### P2 (high): whole programs and whole declarations count as translated

`src/text/sign-words.fs`, `general-out`; `src/cli/text-out.fs`, `program-inside?`. Asked are only the categories `term` and `tactic`, and `:=`, `=>`. Actions of `do` and commands inside a command are in neither. Converted (`c2.lean`: 16 commands, 13 "translated", 0 mixed):

```text
run_cmd[[ do let x ← get return ]]
run_cmd[[ do if true then return ]]
run_cmd[[ repeat break ]]
mutual[[ inductive T1 | a | b (x : T2) inductive T2 | c (x : T1) end ]]
#guard_msgs[[ in open Nat in #guard_msgs in variable (n : Nat) ]]
```

All are Lean's order with Lean's words, and a file of them would be "translated in full". LF_TEXT.md, LF_PROGRAMS.md and the design say that `mutual ... end` and `do` stay Lean text. **The figure 5,979 is not touched**: in the 465 texts of run4 no `run_cmd`, `mutual`, `#guard_msgs` or the like stands before a `[[` (searched by the word; the one `elab[[`, in CheckCompositions, is of the run before the rule on `=>`, and the author converted that file again).

Repair, tried: a part *below* the command that is in Lean's category `command`, `doElem` or `conv` is a program, however short.

```forth
: in-category? ( node c-addr u -- flag )
  asked-env -rot category-kinds {: node kinds :}
  node 1 ctor-get kinds kind-among?  kinds dec ;
: program-node? ( node -- flag )
  dup s" command" in-category? if drop true exit then
  dup s" doElem" in-category? if drop true exit then  s" conv" in-category? ;
```

and `program-below?`, which goes through the children; `program-inside?` asks it first. With it all of these stay Lean text and `register_simp_attr`, `deriving instance`, `declare_syntax_cat`, `#print axioms a` stay translated. The unit tests of src/text that I ran pass unchanged, so none of them sees the fault: tests and a planted fault are missing.

### P3 (medium): inside `$(_)` in `Q( )` the names are the program's, and the reader takes the library's

`src/text/quoted.fs`; LF_PROGRAMS.md, "The variables of the program around it are no names there, as in Lean". Not so in `$( .. )`: that is a term of the program. `convert` itself writes (`q3.lean`, a library `dbl` and a variable `dbl : Nat → Nat`):

```text
:= q( mkNatLitQ 3 dbl $ $(_) )        q($(mkNatLitQ (dbl 3)))
```

By the page's rule `3 dbl` is the library's, 6; Lean takes the variable. The report shows only the type of a `def`, so nothing tells. With a variable that is a number, `dbl mkNatLitQ $(_)` is refused with a wrong reason. The other way round, a variable bound inside `q( )` counts as a name in `$( )`, where Lean has none.
`$(_)` stands behind its value, so the reader cannot know in time. Remedy: an opening `$( v )` inside `Q( )` and `q( )`, which makes the names visible again until its `)` (`rd-hidden` and `closes` do this in a few lines). Now: correct the sentence, and a plan row for branch B or C, which needs such an opener anyway.

### P4 (medium; blocking by rule 4a): `closes` writes a CREATEd table and is not sealed

`src/text/open.fs`, `closes`. Written while loading only, by 22 rows; nothing stops a later call. One line, tried with ten test files of tests/text on gforth 1.0.2:

```forth
: closes ( xt closer bracket -- )
  context-sealed? abort" closes: after context-new"  swap cells + ! ;
```

### P5 (medium): `COMMAND[[ ]]` takes a word that has a form of its own

`src/text/signs.fs`, `general-command`. `theorem[[ hid : 1 = 1 := rfl ]]` is accepted, a declaration in Lean's order without `lean[`, and without the check that each theorem of the text must be a constant (`rd-declares` is off). `open[[ scoped A ]] in` has P1's fault, and P1's repair does not reach it. The page says "any *other* command". Refuse a word that has a row:

```forth
: ?no-own-form ( c-addr u -- )   \ of COMMAND
  spelling s" this command has words of its own" ?refuse ;
```

asked of the word without its `[[`. `mutual[[` and `elab[[` by hand stay possible; they are told as able to change the words after them.

### P6 (medium): `test-elab-text` does not fit its limit

The Makefile gives 3600 s; the author has no full run on plain gforth. One conversion (`programs.lean`, one process, machine loaded): 37 s on gforth-fast, 164 s on gforth, 4.5 times. **Yes, split it**, with `--part` as `elab_final.py` has it, by the work and not by files: `convert` (texts and counts), `compared` (each text beside Lean's module), `altered` (the planted changes, heads, refusals, lists). Each part a row in test-classes.ratchet. Do not only raise the limit: a target that nobody runs to its end is no test.

### Low

- **P7, tests.** Of 15 faults of mine 13 are caught; two pass the eight files of tests/text that I ran: the namespace that `with-opened` gives to `resolveNamespace` replaced by none (no test has `namespace Outer ... open Inner in`; it works, tried), and `?one-token` dropped before a command's word in `up-to-word-out`.
- **P8, old texts.** Behind `open A in` old texts read otherwise. The base's terms.lf, `0 succ n $ <`, is now refused at `<` ("a value is missing"), not misread: a name now takes more values than before, so a statement comes out short. Of the 5,152 saved texts of `sections/all` 378 have an `open A in` (526 places); those that name something of A must be converted again. LF_TEXT.md should say so in one line. Other old words are not touched: every new word was refused before.
- **P9, strings.** `"x".length`, `'a'.toNat` and `0xff.succ` keep their whole command as Lean text, as the reader always writes `("x").length`. Frequent in programs; a plan row.
- **P10, style.** `pattern-to` has seven locals and three jobs in one loop; take "the next token or refuse" out. `term-or-step?` and `lean-inside?` carry `least terms steps` through four words; one word that asks a node (an xt) would carry one.
- **P11, ratchet.** quoted.fs stands with 19 words, forth-metrics counts 16. The LOG row must name the raised globals (ask.fs 8, one `import:`; read.fs 2, the table `openers` moved there; quoted.fs 2, brackets).

## The question on `--compare`: may a class count constants that differ only in the number in their own name?

**As described: no. It would hide real differences.** Shown with pinned Lean (`i1.lean`, `i2.lean`, `dump.lean`):

```lean
initialize small : IO.Ref Nat ← IO.mkRef 0        -- the other file: 9
initialize large : IO.Ref Nat ← IO.mkRef 9        -- the other file: 0
```

The two modules have the same constants, name (but for N), type and value: `small` and `large` have a default as value, and the two `initFn` hold `mkRef 0` and `mkRef 9`. Which one belongs to `small` stands only in the attribute `init`, an entry that `--compare` does not read. Today the N differ and the status is 7. With the class two different programs would be "all Lean's". The same class would also not see a program that is there twice, or a name N held as data that points to another command (`register_simp_attr` holds its `ext`'s name so).
For `register_option` and `register_simp_attr` alone the value names what it registers, so a swap shows. `compile_inductive%` is different: its constants (`Sigma.rec.eq._@...`) include theorems, and definitions whose names stand inside other statements.

**Yes to a narrower one**, for a LeanForth text only, counted and named apart:

1. one renaming for the whole file: each N of Lean's module goes with exactly one N of the text, both ways, and is used in names, types, values and quoted names alike;
2. every constant matched exactly once; two candidates for one are `different`;
3. all else exactly equal under that renaming, statements included;
4. the `init` entries (`Lean.regularInitAttr`: constant and its program) equal under it too; without this, not for `initialize`;
5. never for a constant whose name a person wrote.

Until it is built: status 7, as now. That is a cost, not a wrong claim, and no reason to leave the words out. It is the owner's to grant.

## What held

About 180 commands of mine through `convert`, and some 60 written by hand. Nothing that `convert` wrote read back as another command, and no attribute, modifier or comment was lost.

- Strings: over lines, with `\` at the line's end, tabs, `]]`, `]lean`, `--`, `end NAME` inside; characters `' '`, `'\''`, `'"'`, `'\x41'`. `r"a\b"`, `s!"{n}"`, `0b1`, `1_000`, `x@h:p`, `StateRefT S $ M` stay Lean text.
- A comment in Lean's order that would swallow a word (`syntax one := "a" -- c`) is refused: "Lean did not read this word as it stands". `#exit[[ ]]` is refused. `'a'b'`, `"a"b`, `Q(Nat)`, `#[1`, `0x1Fg`, `` `a`b `` are refused.
- Qq with Mathlib's own `Q( )`: 19 definitions, right but for P3; one stays mixed for its `do`.
- `syntax` with priorities, `sepBy1`, `noWs`, `&"soft"`, `scoped`, `local`, `«my cat»`; `opaque` with defaults, universes, `private`, by steps; nested `open .. in`.

## Reuse

Searched: LIBRARY_WORDS.md (digits, hexadecimal, `in-base`, prefixes, slabs), `grep` over src for hexadecimal readers, `category-kinds`, `first-leaf`, `any-child?`, `parts-out`; `check-duplicates.py`: 191 groups, none new or grown; `check-lib-callers.py`: clean. **No finding.** `closes`/`closed-by` replace six `...-ended?` chains, `parts-out` two loops, `newest-is?` its twin `opened-by?`. New words are of this format; none belongs in lib.

## Forth style and state

forth-metrics over the 18 files: 1,172 words, 63 % of one or two lines, 36 % of three to five, none longer; no word without a stack comment; no line over 90. `check-forth-quality.py`: the ratchet holds; it warns only of the missing review.
State: no VARIABLE, no VALUE. New fields `rd-valueless`, `rd-hidden`, `rd-opens` are in the context record `rd`, cleared by `none-taken` or at each reading. New tables, written while loading: three brackets, and the closers (P4). New DEFERs, set while loading: `general-command`, `general-out`, `holds-lean?`.
THROW: a refusal inside `Q( )` leaves no hidden names (tested, with a fault). Lists that `with-opened` and `opened-before?` take from Lean are let go (tests `leaked-by`).

## Run, and not run

Run, one process at nice 15 (QUIET was there), `ulimit -u 1200`: programs, program-words, lean, signs, sign-words, words of tests/text on gforth 1.0.2 and on 0.7.3, all pass; 15 faults on a private copy; the repairs of P1, P2 and P4 on another, with ten files of tests/text on gforth; `convert` and `elab` on my files with seed-format2; pinned Lean on their twins.
Not run: `elab_text.py`, the tier, the 465 files, the 29 planted faults of programs.toml (their text was read), P3's and P5's remedies, a comparison of the 17 texts.

## Rows for LOG.md

| Date | Range | What | Reviewer | Report | Verdict | Open |
|---|---|---|---|---|---|---|
| 2026-12-30 | `2db7b5432..86e134eb9` (branch tr-programs-a) | words for programs, branch A, the Forth: src/text/quoted.fs, open.fs, read.fs, ask.fs, command.fs, signs.fs, sign-words.fs, term-words.fs, words.fs, rows.fs, steps.fs, arms.fs, blocks.fs, structure.fs, terms.fs, command-words.fs, write.fs, src/cli/text-out.fs; ratchet raised for quoted.fs (new), ask.fs (one import), read.fs (a table moved) | independent Forth reviewer (AI, Opus 5.6): six test files on 1.0.2 and 0.7.3, 15 faults of its own | REVIEW-programs-a.md | **GO WITH CHANGES**: 3 medium (P4, P5, P6), 4 low (P7, P9, P10, P11) | 7 |
| 2026-12-30 | `2db7b5432..86e134eb9` (branch tr-programs-a) | the same, the meaning: can a text say something else, does `convert` count right | the same: about 240 commands of its own, pinned Lean | REVIEW-programs-a.md | **GO WITH CHANGES**: 2 high (P1, older than the branch; P2), 1 medium (P3), 1 low (P8); `--compare` class: not as described | 4 |

## Answers (2026-12-30, the author)

| Finding | Answer |
|---|---|
| P1 | Repaired in a commit of its own on the common base (branch tr-open-in), joined here: one list of what `open A in` and `open-scoped[ A ] in` open, with a mark for names; the next namespace is looked for in those open for names only, as Lean does. The other commands before an `in` were run: none changes how Lean reads the next one. `tests/elab/text/opened.lf`, `open-signs.lean`, 8 faults |
| P2 | Repaired as proposed: a part in Lean's category `command`, `doElem` or `conv` is a program. 3 faults |
| P3 | The limit stands in LF_PROGRAMS.md; the opener is in plan row 9.4.10l |
| P4 | Repaired as proposed |
| P5 | Repaired; also for words that have only a form with a bracket, `attribute[`. 2 faults |
| P6 | Four parts with `--part`, `test-elab-text-1` to `-4`, each with a limit of 5400 s |
| P7 | A test and a fault for each |
| P8 | A sentence in LF_TEXT.md |
| P9 | In plan row 9.4.10l |
| P10 | `more-pattern?` taken out of `pattern-to`; one word that asks a node goes through the tree |
| P11 | The rows of the log name the raised numbers |
| `--compare` | The narrower class is in the design, section 11, for the owner; not built |
