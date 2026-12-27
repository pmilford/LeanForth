# Design review: readable LeanForth text

Independent, read-only review (2026-12-22) of [LEANFORTH_TEXT.md](../../design/LEANFORTH_TEXT.md) at c8ffcef8, saved as delivered below the answers. The
scratch files and seed files it names are machine-local. Section numbers in the answers are those of the corrected page.

## Answers of the author (2026-12-22)

All fourteen findings are taken in; where the page differs from the reviewer's text, the line says so. The corrected page has not been reviewed again.

| | Answer |
| --- | --- |
| F1 | Taken: the argument rule is one list of five points (section 4); a name takes its own header's arguments inside its declaration. |
| F2 | Taken: listed as D7, a change, and put to the owner as question 2; the reader follows local names; two opened namespaces with different counts are an error. |
| F3 | Taken, with the example `[ 1 2 f ]` (section 5); both readings were run again with pinned Lean and are accepted. |
| F4 | Taken: the statement is always printed, added variables named; mixed alphabets warn. |
| F5 | Taken: "What accepted does not protect against" (section 1); condition (d) of T6. |
| F6 | Taken: what a user loses, and four conditions for T6 (section 7). |
| F7 | Taken: question 1 with both choices, the cost and the decision of 2026-12-18; D1 and D3 reworded; D7 to D9 added. |
| F8 | Taken: spans on nodes, a table of places for parse errors (section 5, duties 2 and 3), in T1a. |
| F9 | Taken: section 5 says what `--compare` answers today and the comparison to add, in T1b. |
| F10 | Taken: B's text and `convert`'s compared byte for byte on ten files; the finished module is `convert`'s default where one exists. |
| F11 | Taken: `lean[ ... ]lean` defined (section 4), counted by command and by token. |
| F12 | Taken for `{ }` and the ASCII forms. Different: `=>` and `↦` after `fun` have no word of their own; the comparison counts them as equal, as it does needless parentheses. `conv`, `(· + ·)`, `fun` with patterns and `\|>.` stay Lean text until T2. |
| F13 | Taken: `field NAME`, signs after their operand under their own name, `open[ A ] only[ x y ]`, the table of stack effects (section 3). |
| F14 | Taken: only `/- -/` before the first command; `Type 1` is Lean text; `;`, `apart` and `_` explained. |
| Slices | Taken: T0 the look, T1a (350 lines), T1b (1,200), T5 before T2, T2 at 1,000; more tests. |
| Questions | Five: 1 the parser, 2 local functions, 3 Lean text, 4 two shorter spellings, 5 T1a now. The reviewer's 2 (closing words) follows from decisions and is not asked; his 4 (signs) is settled by F13. |

The three hand translations he asked for are [leanforth-text-examples.md](../../design/leanforth-text-examples.md).

## The review: docs/design/LEANFORTH_TEXT.md (tr-text-design, c8ffcef8), 2026-12-22

Independent, read-only. **M** = measured by me today (how is said), **R** = read at file:line, **E** = estimated. Lean paths are below
`.tools/elan/toolchains/leanprover--lean4---v4.35.0/src/lean/`. No suite, build, `elab` or `check` was run; a few small files went through pinned Lean.
"Reference" is `docs/user/LANGUAGE_REFERENCE.md`, "decisions" is `docs/project/OWNER_DECISIONS.md`.

## Verdict

**The direction is right; the page is not ready for the owner.** Words that make Lean's text, with Lean's parser building the tree, is simpler than words
that build trees, and the hook exists. But the page breaks its own argument rule in an example, changes an owner's decision without saying so, makes two
safety promises that do not hold, and puts question 1 without its alternative. All of that is repaired on paper. No code before F1 to F7 are settled.

| | Finding | Severity |
| --- | --- | --- |
| F1 | A name used inside its own declaration: example 3.5 contradicts the rule of section 4 | high |
| F2 | Local functions lose their arguments: against 2026-12-12, and today's texts do change | high |
| F3 | "A changed count is always an error" is false inside brackets | high |
| F4 | The report must show the statement always, not with an option | high |
| F5 | "Never a false theorem accepted" holds against mistakes only; T6 would weaken `check FILE.lf` | high |
| F6 | T6 takes away proving with only Gforth and the repository; not said | high |
| F7 | Question 1 lacks the alternative and its cost; two conflicts with decisions are not listed | high |
| F8 | Places in postfix order give Lean ranges that end before they begin; parse errors carry no tree to put places in | medium |
| F9 | Level C: more than `panic!` differs, since Lean makes names from a hash of the command's text | medium |
| F10 | Level B is run in another environment than `convert` and `elab` use | medium |
| F11 | `lean[ ... ]lean` is not defined: where it may stand, how much it holds | medium |
| F12 | Frequent Lean forms without a rule; the bullet `·` cannot pass level A as described | medium |
| F13 | Look: fields named last, `n _!`, the sentence on Forth words, `(` as a bracket | medium |
| F14 | The file's header and `\` comments; `Type`; smaller points | low |

## 1. Is it Forth?

**Terms: yes.** Values first, then the word; a name is `( v1 ... vk -- v )`, an infix sign `( a b -- v )`, `$` `( f a -- v )`, `'` as in Forth. Binders work
too, if the page says it once, as the Reference does today: `explicit: ( T "name" -- )` takes the type and opens a binder; `fun ∀ ∃ ( body -- v )` close the newest
open group; `:= ( statement -- )` closes all that are left as the declaration's own. **Proof steps: parsing words with closers**, by the owner's choice of 2026-11-25; not reverse Polish, but Forth.
The page should give this table of stack effects; it has none, and it is the first thing this reader looks for.

Where a Forth programmer stumbles:

| Token | Why | Instead |
| --- | --- | --- |
| `NAME ... protected field: le_refl` | the name comes last, after a long line, with its modifier in the middle; `theorem NAME`, `\| cons` and Forth's `:` name first | `protected field le_refl` type `:=` value (below) |
| `named:` | three jobs: a field's value, `(x := v)`, and a field with arguments (3.4) | `field NAME ... :=` for fields; `named:` only for `(x := v)` |
| `Type` | takes a value only when that value is a level: the effect depends on what lies below (Reference:783). `Type 1` has no spelling (owner, 2026-12-02) | keep, but state it in section 4; give `Type 1` a spelling or count it as Lean text |
| `apart` | no stack effect; it changes how the *next* word acts | say so: `( v -- v )`, marks the value "do not merge" |
| `_` | a hole, the "no type given" of a binder, the operand mark in `_\_`, the unnamed `section _` | acceptable, but list the four |
| `;` | ends a definition in Forth; here it only records that Lean had a `;` | keep, and say that a writer by hand never needs it |
| `x -_` | reads as a typing error | keep as the general form; see F13 |

**Two examples as I would write them** (design, not run). 3.3, every field shaped as a theorem is:

```text
class Preorder
  Type* explicit: α
  extends[ α LE  α LT ]
where
  protected field le_refl
    α explicit: a   a a ≤   ∀
  protected field le_trans
    α explicit:[ a b c ]   a b ≤   b c ≤   a c ≤   → →   ∀
  field lt
    := _ explicit:[ a b ]   a b ≤   b a ≤ ¬   ∧   fun
  protected field lt_iff_le_not_ge
    α explicit:[ a b ]   a b <   a b ≤  b a ≤ ¬  ∧   ↔   ∀
    := by  by-intros ;  by-rfl  by-end
end Preorder
```

`field` is `( "name" -- )`, a defining word; a field ends at the next `field` or at `end`. In 3.4: `field exists_gt  _ explicit: n  :=  << n 1 +  n.lt_succ_self >>`.

3.2, one value a line, the stack's top named by a comment (a Forth programmer's own habit; `convert --explain` could write these from `TermInfo`):

```text
theorem mul_factorial_pred
  n 0 ≠   explicit: hn
  n   n 1 - !   *     n !   =
:=
  one_le_iff_ne_zero.mpr hn $     \ 1 ≤ n
  Nat.sub_add_cancel              \ n - 1 + 1 = n
  rfl ▸                           \ rewritten with it, both sides are the same
end mul_factorial_pred
```

## 2. Is it faithful?

**F1 (high). A name inside its own declaration.** Section 4: "a library name takes its explicit arguments; any other name takes none". Section 5 asks the
environment for the count. While `List` is being declared it is in no environment, so by the rule it takes none, and the text must be `α List $`; example
3.5 writes `α List explicit: tail`. The same holds for each recursive `def` and theorem (`Nat.add_assoc` proves itself by `Nat.add_assoc n m k`,
`Init/Data/Nat/Basic.lean`:167-169) and for `mutual`, where a name may be used before its header is read. About 2,600 of 242,000 Mathlib declarations name
themselves in their body (M, text search, rough). Text instead:

> A name being declared takes the explicit arguments of its own header, as written, without the file's `variable`s (inside its body Lean does not pass
> those). In `mutual` the reader first reads all headers, then the bodies. After its `end` the name counts as a library name, `variable`s included.

**F2 (high). Local functions.** Today a variable or hypothesis takes the arguments its type shows: `0 f` for `f : Nat → Nat` (Reference:765 and 1148;
FRONT_END.md:413, "a constant **or variable** word", the rule recorded for the owner on 2026-12-12). The page says it keeps that decision, then says "any other name
(a variable, a hypothesis) takes none, and `$` applies it", and in section 7 "proof text itself should not change". Both cannot be true:
`x f y g + 1 <` with local `f` and `g` (`tests/front/tactics/omega/cases.lf`:106) would leave values over. The reason for the change is good: a local's type is
often not written (`fun f => ...`, `intro f`) and only the elaborator knows it. So put it as a change, to be approved:

> *Changed from 2026-12-12:* a local name (a variable, a hypothesis) is a value and takes nothing; `$` applies it: `f 0 $`. Today `0 f`. Why: its type is
> often known only after Lean has worked on the proof. The old texts that apply a local are changed by a script, and counted.

Also missing: which names are local. The reader must track names from binders, patterns, `have`, `intro`, `obtain` and case names, since a local hides a
library name of the same spelling (`le`, `pos` inside `namespace Nat`). And two opened namespaces may give one name two meanings with different counts
(`resolveGlobalName` returns a *list*, `Lean/ResolveName.lean`:194): say that this is an error which asks for the full name.

**F3 (high). "Only two changes that cancel out could pass this count" is false.** A bracket takes any number of values, so one change is enough.
`[ 1 2 f ]` is `[1, f 2]` when `f` takes one argument and `[f 1 2]` when it takes two; both have type `List Nat` (M: pinned Lean accepts both). The same in
`<< >>`, `by-simp[ ]`, `extends[ ]`. In a proof the kernel makes this harmless; **in a statement it silently says something else.** Text instead: "Outside
brackets this is an error at that declaration. Inside a bracket list it can change the meaning without an error; the printed statement (below) shows it."

**F4 (high). What the reader of a hand-written text must see.** `box_pos: accepted; axioms: none` says that *something* called `box_pos` was proved. Risk 1 knows
this and offers `--statements`. An option is too little, because these pass without a message:

- a misspelled variable: `theorem typo (n : Nat) : m + n = n + m` is accepted, with `m` made up as a new implicit variable (M). Lean's
  `autoImplicit` and `relaxedAutoImplicit` are on by default (`Lean/Elab/AutoBound.lean`:17-25). A look-alike letter (Cyrillic `а` for `a`) does the same; the page
  refuses only look-alike *blanks*;
- a notation of the file itself that gives `+` or `≤` a new meaning; `∣` for `|`, `∑` for `Σ`;
- F3; natural subtraction, as in Lean.

Text instead, for every `.lf` file, no option: after each verdict the statement as the kernel holds it, in Lean's notation, with every binder, those Lean
added marked, then the file's own definitions and notations it uses:

```text
typo: accepted; axioms: none
  proved: ∀ {m : Nat} (n : Nat), m + n = n + m      m was not declared in the text: Lean added it
```

Notations the file defines are shown expanded once (`a ⊞ b` stands for `double a + b`). A name that mixes alphabets gets a warning, not a refusal.

**F5 (high, trust).** Promise 3, "a wrong translation can never make a false theorem accepted", is right for a *mistake* in the translation. But `docs/user/ELAB.md`
says that a file's own code runs in the kernel's process and can write over it, so "`elab` guards against mistakes, not against a file written to
deceive it". `lean[ #eval ... ]lean` is such code. Today's `check FILE.lf` runs no Lean code, only LeanForth's own words, so T6 would make a command that is safe on a
stranger's file into one that is not. Text instead: "Nothing here is trusted: a mistake in it cannot make a false theorem accepted. A file *written to
deceive* is another matter, as for `elab`: check the module file it leaves." And T6 waits for a decision on this: `check FILE.lf` either re-checks in a
second process that runs no Lean code, or refuses text that holds code. Only the kernel accepts a proof, but it must be out of the file's reach.

## 3. Does the mechanism hold?

**The hook: yes, by reading.** In the seed, `Lean.Parser.parseCommand` is a function of four arguments, called at four places, always directly, never inlined or
specialised away (M: search in `.claude/work/seed-format2/lean.seed`, lines 1210834, 1211326, 2723844, 2767334, 5303155). A body is compiled at its first
use through a stub (`src/il/stubs.fs`), so its record can be given another maker before the seal. Between commands the parser keeps only
`pos`, `recovering`, `hasLeading` (`Lean/Parser/Module.lean`:135-180); names, namespace, options and notations come new with each call
(`Lean/Language/Lean.lean`:594-601). So **notations that grow in the file work**, `mutual` and `... in` are one command, and risk 3 can be closed by a run of
an hour. `runFrontend` stays unchanged. Four things are missing:

1. **F14, the header.** `parseCommand` never sees the imports: `parseHeader` reads them from the file's text, inside `runFrontend` and again in `src/cli/elab.fs`
   (`module-header?`). It understands Lean's comments, not `\`. A file that starts with `\ Copyright` loses its imports (M: pinned Lean takes the header as empty and then refuses `import`). Rule: until the first command only
   `/- -/` comments, and the reader refuses a `\` there with its own message.
2. **The whole text must be used.** Lean's parser may stop early and call it success. After the call: position at the end, one command, else an error at
   the first token left. After an error the reader itself goes on after the closer, and `recovering` stays false.
3. **F8, places.** Lean takes a range from the first and last token of a tree (`getRange?`, `Lean/Syntax.lean`:450). In postfix the function comes last: Lean's
   `h (g x)` is `x g h`, its first token `h` stands last, so the range starts after it ends. Some twenty files outside the server use ranges, the unused-variable check among
   them (`Lean/Linter/UnusedVariables.lean`:533), so warnings would be lost or land elsewhere. Repair: a *node* may carry a place of its own, which Lean reads
   before its children's (`getHeadInfo?`, `Init/Prelude.lean`:5410-5421). So give each node the span from its leftmost to its rightmost token in the `.lf` text, as
   `.original` with that text as its string: `getSubstring?` needs it (`Init/Meta/Defs.lean`:577; used at `Lean/Elab/Command.lean`:888).
4. **F8, parse errors.** Their line and column are fixed inside `parseCommand`, in the made text, not in a tree. They need the table of places too. And the
   message can name a parenthesis the user never wrote; then say "in the Lean text made from this line:" and show that line.

**Simpler?** I looked for ways without the environment. Translating the whole file first is not possible: argument counts and notations depend on the commands before.
Only `f a $` everywhere would do it, and that gives up the owner's rule. One simplification: **build nothing from the grammar in T1**; rows by hand for its forms.

**F9 (medium). Level C, "one known difference": there are more.** Lean names what it makes after a hash of the command's *text* (`Lean/Elab/Command.lean`:887-889);
only `def`, theorem and named declarations use their name instead (`MutualDef.lean`:1568, `Declaration.lean`:172). Other blanks, same module (M):
`initFn._@.m.2517488347._hygCtx._hyg.2` became `initFn._@.m.282467831...`, and the unexpander of a `notation` changed its value; the plain theorem did not.
So a file with `notation` or `initialize` (196 in Mathlib, M) gives status 7 from `--compare`, whatever the text says. Section 1's own example has a notation. Add
to `src/bridge/compare.fs` a comparison that ignores the number before `_hygCtx`, counted under its own name (E 40 lines), and list it beside `panic!`.

**F10 (medium). Level B tests something else.** It parses over the *finished* module, where each name of the file already exists and later notations are active.
`convert` and `elab` have the environment before the command. With F1's rule the counts agree again; still, on T1's ten files compare level B's text with `convert`'s,
byte for byte. Also say what `convert` costs: as described it elaborates the file (10 s and more; a Mathlib file a minute, ELAB.md). Level B's way
is much cheaper where a built module exists, and could be `convert`'s default there.

**F11 (medium). `lean[ ... ]lean`.** Undefined: may it stand for a term, a step, a command? "9 hold Lean text" and "85% without Lean text" mean different things in each case.
Text: "It stands for one command, one step or one term, and holds exactly one; two commands are an error (the second may need the first). The writer picks
the smallest piece. The count says commands *and* the share of tokens left in Lean." It ends at the first word `]lean`; a text that contains one is refused.

**F12 (medium). Forms with no rule.** Counts are text searches over 8,624 Mathlib files (M, rough): bullets `·` 54,731; `∑ ∏ ⨆ ⋃ ∫ ...` with binders 25,322;
`... in` 20,691; coercion `↑x` 8,955; `(· + ·)` 5,560; `fun` with patterns 3,797; `calc` 3,309 (`by-calc[ ]` exists); `|>.` 3,851; projections of a term, `(f x).1`, not counted.
Two matter now:
- **The bullet.** Decided 2026-11-22: `· tacs` is written `{ tacs }`. But Lean's own `{ tacs }` is another tree, and level A compares trees. Say:
  `{ }` is Lean's `·`; Lean's own braces stay Lean text. And bullets belong in T1: without them most real proofs become `lean[`.
- **Lean's two spellings** `→`/`->`, `fun`/`λ`, `≤`/`<=` are different tokens for `structEq` (`Init/Meta/Defs.lean`:520). Keep the ASCII form as its own word.

## 4. The owner's earlier decisions

**F7, question 1 is not put fairly.**
- "`elab`, approved 2026-12-21, reads the source with Lean's parser": the record of that day (decisions:2303) asked only which imported declarations
  are checked. The parser was not mentioned to the owner. Say: "`elab` does so today; you were not asked."
- "A second grammar would have to follow every notation of Mathlib's": it would, but TRANSLATION_ROUTE (section 6, P5) priced that at 300 lines for grammar rules that arrive as
  data, 300 for quotations, on `src/syntax` (1,718 lines), which already gives Lean's exact tree for all 9,089 Init commands. The cost is real but it is not endless.

Text instead:

> **1. May Lean's own parser, running as Forth words, read the files?** On 2026-12-18 you did not want it. `elab` uses it today; you were not asked then.
> - *Lean's parser:* nothing to build; exactly Lean, also on the few Mathlib files whose grammar is a program. It is Lean's source translated to
>   Forth, as the elaborator and tactics are. Drawback: LeanForth text becomes Lean text on the way and is parsed again; some messages speak of Lean.
> - *Our Forth parser:* about 600 lines more on the 1,718 we have (E, 2026-12-18), to keep up with every Lean version. A gap shows as a file that does not go through.
> Neither is trusted. **Recommended: Lean's parser.** Our parser stays until `check FILE.lf` runs the new way.

**The table of conflicts.** D1 is real (above). D2 is not much of a conflict: "line by line" was about the way of translating, and the owner asked for vertical text on
2026-11-22. D3 is real and larger than stated: 2026-11-02 was "words, not strings that are parsed", and here *every* command becomes a string that is parsed; say so. D4 to D6:
agreed. **Not listed:**

| | One says | The page does | Take |
| --- | --- | --- | --- |
| D7 | 2026-12-12: a variable takes its arguments too | takes none (F2) | ask |
| D8 | 2026-11-22, case patterns, item 3: `(` stays Forth's comment everywhere | `open[ A ( x y ) ]` uses it as a bracket | `open[ A ] only[ x y ]` |
| D9 | 2026-11-22, blocks, item 6: LeanForth stops at the first error | goes on, as Lean (section 7) | Lean's way; tell the owner it changes |

**F13 (medium). Signs, question 4.** "An infix sign that is a Forth or LeanForth word has a name" would rename `+ - * < =`, all Forth words. Meant is: a word *of LeanForth
text* (`\ $ | ' : ;`). The pattern rule is sound, and its names are nearly Lean's own kind names (`term_!`). But for signs that follow their operand, Lean's order
is already Forth's: `x ⁻¹`, `s ᶜ`, `n !`. Rule instead:

> A sign between or after its operands is its own word: `a b +`, `x ⁻¹`, `n !`. All others are named by their pattern: `x -_`, `b !_`, `x ‖_‖`. The pattern form
> always works; the writer uses it when a sign has two readings in the file.

**F6 (high). T6 and what a user loses.** Section 7 names three changes and leaves out the largest: today `check FILE.lf` needs Gforth and the repository. The new way
needs the three seeds (208 MB, M) and Lean's module files, which today only an installed pinned Lean makes, and 10 s and 1 GB for a small file (ELAB.md). `AGENTS.md`:
"needs only Gforth and downloaded data". T6's "done when" must be `retire.md`'s step 4: reader works, `elab` meets the Init measure (2,049 of 9,089 theorems;
not measured yet), seeds and modules can be had without Lean, the explained steps have a new source; plus F5.

## 5. Slices, sizes, reuse

- **Settle the look before any code.** It costs nothing: translate by hand three real files (one of Init, two of Mathlib, 100 lines each, with bullets, `calc`, `∑`) and let
  the owner read them. Five picked commands do not show the ugly part. Questions 2 and 4 and F13 are answered there.
- **T1 is two slices.** *T1a* (E 350 lines): hook, header, places, parse errors, statement in the report, and only `theorem`/`def` with terms of names, `$`, `'`, numbers,
  infix signs, plus `lean[ ]lean`. It answers risk 3 and F8. *T1b*: tactics, bullets, binders, writer.
- **Sizes.** The 1,150 lines leave out: tracking locals, own-header counts (F1, F2), places on nodes and for parse errors (F8), header, statements (F4), `_hygCtx` (F9). E 350 to
  450 more: T1 about 1,550. The basis is thin: the older plan had 1,350 for the same parts, and `src/convert` took 1,791 lines for 2,049 theorems. After T1a scale by what it took. The
  T2 figure (650 for structures, classes, `match`, `mutual` *and* words made from the grammar) looks low for the same reason: E 900 to 1,100.
- **Reuse.** The list is good and I found no second table or parser in it. `piece.fs`'s precedence rule: `src/present` already decides parentheses when it prints
  Lean notation; the design should say why that word does not serve, or share it. `needs-parens?` copies Lean's two rules (`PrettyPrinter/Parenthesizer.lean`:35-55); a wrong
  answer shows at once in `convert`, which compares, and never in a text written by hand: that word needs the most tests.
- **What goes.** Agreed: `src/convert` after T2; `src/syntax` and `src/front` after T6 with the conditions of F6. `parse` gives Lean's tree without seeds; say what its users do.
- **T5** (explanations) depends on T1 only and is what the owner asked for twice; put it before T3.
- **Tests to add:** a name used in its own body, in `mutual`, and under `variable`; a local that hides a library name; the F3 list in a statement; an undeclared letter;
  a Cyrillic `а`; `\` before `import`; two commands in one `lean[`; a planted fault that swaps the ends of a range.

## 6. The questions, answered

1. **Yes**, with the text of section 4 above; as it stands the owner cannot weigh it.
2. **Yes.**
3. **Yes**, with F11's definition and the count in tokens as well.
4. **Partly:** bare signs between and after operands, pattern names for the rest (F13). Show it on whole files first.
5. **T1a now if a worker is free, the rest after Mathlib runs.** The owner put Mathlib first on 2026-12-21, and the tests need the same processor.
6. *New question for the owner:* a local function is applied with `$` (`f 0 $`), no longer `0 f`. **Recommended: yes** (F2).

## What I ran

Pinned Lean 4.35.0 on small files in the scratch folder: the hash in names (two files, blanks different, same module name), the undeclared variable, both lists, `\` before `import`. Python text
searches over Mathlib's source for the counts of F1, F9 and F12 (comments removed; good to some percent, F1 worse). `grep` in the seed. All else is read.
