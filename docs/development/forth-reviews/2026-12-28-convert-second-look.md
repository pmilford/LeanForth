# Second look: from Lean files to LeanForth text, with proofs by steps, cases, fields

Range `f1fb997ef..4dbf11901` (branch tr-convert-2; its own commits, `--no-merges --first-parent`; the merges of tr-write and tr-batch-fix are others' to review).
**10 findings: 0 high, 2 medium, 8 low. GO WITH CHANGES:** R1 and R2 before the merge (both small), the low ones repaired or made plan rows. An AI review does not take the place of the owner's yes.

Reviewer: the independent Forth reviewer of the first look (Opus 5.6, high), in a private clone at `4dbf11901`. Read: src/text/{same,words,arm-words,term-words,command-words,step-words,steps,arms,
patterns,terms,command,rows}.fs, src/cli/text-out.fs, the changed parts of read.fs and tree.fs, LF_TEXT.md, the design's table of what the comparison does not see, sample-logic.md.

## The first look's findings

| | |
| --- | --- |
| H1 `(f) x`, M1 a macro that sees parentheses | **closed.** Both files again: `' g parens 1 $` and `a b parens ⊞`, all constants Lean's |
| M2 a full disk | **closed.** On a folder of 8 KB: "No space left on device", status 2, the old text untouched, the next run writes it |
| M3 a DEFER set in a run | **closed.** No DEFER is set in a definition of src/text or text-out.fs; no VARIABLE, VALUE or CREATE there |
| M4 hard to read | **closed for the layout** (a closer below its opener reads well); R2 is what is left |
| L1, L2 links; L3 read-only; L4 folders of a refused list | **closed**, each run again |
| L5 to L8 the page, `#exit`, the second reason | **closed**, by reading page and source, not run again |
| L9 two checks without a test | **closed**: both faults are now caught |

## 1. A Lean text whose LeanForth text means something else

I found none that is accepted without a count, but for programs that ask *where* they stand (R3). The comparison is now Lean's tree, token by token, with every pair of parentheses; only four things
pass, each by name, and taking away the counting of any one is noticed by a test. A name, a macro, `open`, a hole or a hypothesis cannot differ while the tokens and kinds are the same and Lean reads
them in the same state. (That a macro cannot tell `=>` from `↦` I saw only by the way: a rule written for one took both.)

Tried. All constants Lean's: seven of the eight files of the first look (d1 not run again); 31 commands with structures, `{ a, b }`, `where` with cases, `match` and `fun` with alternatives, `rcases` with parentheses, `;`, `induction`,
`calc`, `let`, `if h :`, functions made by `·`, nested ones too, `<;>`, `case`, `next`; Mathlib/Logic/Relator (35 of 35 equal). A file of 31 constants, 28 of them Lean's and three different (R3, all three from programs that ask for their place): a macro over steps, one that compares two names, `variable {m}`, a namespace with its own `id`, `open Foo (id) in`,
`open Nat in`, auto-bound variables, `?a`, `rename_i`, `rfl` and `-` in patterns.

## 2. A text that a person reads as one statement and LeanForth proves as another

### R1 (medium): words alone can give `+` another meaning, and the report does not say so

```text
def same
  Lean.Macro
:= var: stx
  match[ «term_*_»
    | k _ _ _ Lean.ParserDescr.trailingNode => stx k Lean.Syntax.setKind pure
    | _ => stx pure
  ] fun
end same
attribute[ macro[[ «term_+_» ]] ] same end attribute
theorem add_comm_of
  Nat explicit:[ a b ]
  a b + b a + =
:= by a b Nat.mul_comm by-exact
end add_comm_of
```

Status 0, `proved: ∀ (a b : Nat), a * b = b * a`. The second line tells the truth, as the page promises. But the line "Lean texts in the file ... one can change what the words after it mean" is missing and `--json` says `"leanTexts":0`,
and the page says "Without one, the words mean what this page and the imports say". That sentence is no longer true: before `[[ ... ]]` such an attribute needed a `lean[`. (An `Add Nat` of the file, `@[ instance[[ 10000 ]] ]`, does it in words too;
there the line `uses of this file: odd` tells it.)
Repair: count the attributes with arguments in the reader (`with-arguments`, command.fs, beside `rd-lean`) and say them in the same line and in `--json`, at least for names other than a list of harmless ones; and let the sentence
of the page name instances and attributes.

What held: a macro that makes another command of a theorem is told behind `open Nat in` and `set_option ... in` too; variables added by `variable`, `include`, auto-binding and `variable ... in` are named; a comment
sign inside `[[ ]]` that hides the next words is refused (`/-`, `--`); `if:`, `let:=` and `match[` in a statement are printed from the kernel's term.

## Other findings

### R2 (medium): one needless pair puts `parens` on every pair of the command

The page: "the text has `parens` where the Lean file has a pair that Lean does not need". What happens: `(f x) + 1 = f (f x) + 1 → 2 * (x + 1) = ...` has one needless pair and gets five `parens`; take that pair out and there are none. The
places of the pairs are compared (`kept?` in words.fs, `pair-noted` in same.fs), and they are all the same: the first child of Lean's `paren` is a *node* around the `(`, and `leaf-place` of a node is "nowhere". The unit
tests do not notice, because their trees have a bare `'(` there. No meaning is lost, but the words the reader stumbles over most are often there for nothing: 67 in Relator.lf, 36 with this repair
(run; `pairs.patch` beside this file; the text's unit tests pass, my four theorems have Lean's constants; Relator's new text was only counted, not run):

```forth
: pair-place ( stx -- offset )   \ -1: nowhere
  0 child-of ['] any-leaf first-leaf dup if leaf-place drop else drop -1 then ;
```

Give the test trees Lean's own shape (`hygienicLParen[ '( ... ]`), so that they fail without it. Then take the converter's golden texts, the figures and sample-logic.md anew.

### Low

- **R3.** A program that asks for its place sees another one: with a macro `line%` that gives its own offset, `theorem l2 : line% = line% ∨ True` is another theorem as a text, without a count; `assert!`, `panic!` in a definition hold
  another line number (run: "different"). The design has the line; the page should have one too, beside `include_str`, and name `--compare`.
- **R4.** The page on `struct[ ]`: "without s all fields are given". A field with a default may be left out, and then has it without a word (run: `struct[ field a := 1 ]`, `q1.b` is 7). Say so.
- **R5.** `steps-of-field?` (arms.fs) looks at the second last open thing when a `]` comes, also when only one is open: `theorem t a := by x ]` reads a record before the slab's first (seen by reading; the eight texts I ran all got the right refusal, by luck). `opened# 1 >` first.
- **R6.** "this value is left over: this value stands before no word that takes it," is said twice and ends in a comma (`?no-values`, steps.fs).
- **R7.** A statement with `match[` is printed as `d3.match_1 (fun (x : Nat) => Nat) x (fun (_ : Unit) => 0) fun (n : Nat) => n`: true, and unreadable for the reader whom the page tells to read that line. A sentence in the page; better, Lean's own form of it (plan row).
- **R8.** Four checks can go without a test noticing (words that the reading back then refuses, so a command only stays in Lean): several tags in one alternative (`case-begins`), settings of `have` (`have-out`), `?one-token`,
  and `none-taken` in `in-command`.
- **R9.** The report's line names two of the four other signs ("=> for ↦, (x : A) for x : A"); a file whose only one is `;` is told the wrong thing. sample-logic.md has all four.
- **R10.** sample-logic.md for a Forth reader: good, and the three rules at its head are enough for the headers. Not explained and needed: `<|` (apply, like `$` with the function first), `_` as a type ("Lean finds it"), and that `f`, `r` and `s`
  come from a `variable` above. "The tick in `' h` names h without running it" makes one ask why `h` has none elsewhere: it is there because the text does not know that name yet.

## 3. The Forth

- `forth-metrics.py`, 19 files of src/text: 1,038 words, 63% of one or two lines, 36% of three to five, none longer, none without a stack comment, no line over 90. text-out.fs: 65 words, none over five.
- Tables by kind took the place of the chains that I named. `around?`, `one-part?` and `term-part?` (step-words.fs) are the chains left, of parts rather than kinds alone; `setting-part?` and `around?` could be `these-kinds` tables.
- State: the records `cp`, `ww`, `rd`, `wt` in the context; brackets and tables are filled while loading. None is written by a definition that runs later but those records.
- Reuse: every word of src/text and text-out.fs whose name also stands in another file of src/ (75) listed, the bodies of 16 likely ones compared: the same name, another operation, but for `?room` (rt/object.fs and piece.fs, one line, another throw) and `count+` (one line); LIBRARY_WORDS.md searched only for a word that asks whether a file can be written (none); `check-duplicates.py` (192 groups, none new or grown), `check-lib-callers.py` (clean). `folders.fs` and `partial.fs` replaced the own words, as asked.
  No copy of a general operation found.
- Tests: the ten unit test files of the text and tests/cli/elab-all.fs pass. All 126 faults of text.toml fit the source; the 93 that name a unit test in tests/text planted by me, all 93 caught; the other 33 not. Of 36 faults of my own 31 caught; survivors: the
  four of R8, and `list-folder`, which changes nothing that can be seen.
- The block in elab-all.fs that no count confirmed, `?text-writable`: it runs. With its answer ignored, the new test at line 263 fails.
- 200,000 broken commands (words taken out, put in, exchanged) through the reader with doubles for Lean: none ended in anything but a text or a refusal, and the stack was as before.

## 4. The page

The page's five examples of LeanForth text run in one file, with the structure `Rule` that one of them needs put in front by me: status 0. For a Forth reader the new tables are clear, and the two limits of names are where one needs them. Hard are only: that a list wants a tick
(`by-simp[ ' Nat.add_zero ]`) and says "a value is missing" without it (one word more in that message would help), and `field`, `where`, `struct[` for one who has not met a structure: one line saying that it is a record.

## Not run

The suites, `elab_text.py`, the 47 files, Gforth 0.7.3, a stop half way, two runs at once, a file with `import Lean` (more than 110 s).
