# Review of the round-trip comparison (tr-round-trip, 30ca8fa0f), 2026-12-31

**Verdict: FIX FIRST.** One hole of the comparison's own (F1), four places where the origin of a form is not asked (F2 to F5), one reading that needs
a decision (F6), and three false refusals of honest texts, two of them of texts that `main` accepts today (R1, R2). Each case was run with
`bin/leanforth elab` of a private copy (Gforth 1.0.2, gforth-fast); files in `review-round-trip/cases/`, the script is `review-round-trip/run.sh`
(`runm.sh` has the folder `cases/mods` in LEAN_PATH). No finding lets a false theorem through: `proved:` always showed what was really proved.
F1 to F4 and F7's first case were run on `main` (2db7b5432) too and are accepted there: the branch does not make them, it leaves them open. It closes much:
everything of the author's list that I tried in other clothes (list, `if`, numerals, fields, `Evil.if` from an import) was refused.

## Holes

### F1. HIGH. A `·` in Lean text: the reader's own parentheses end the function too early, and the shape drops parentheses
**Repaired**, asked of Lean's tree instead of by a mark in the shape: parentheses that close a `·` in Lean's own reading must come from a word (`dot-closed` in piece.fs, `pair-told` in tree.fs); f03, f04, f06 are refused at their place, both readings. The second fence (`piece-dotted` for Lean text) is left out: it would guess from the letters what this knows from the tree.
`cases/f04.lf` (whole file); the statement, where `always a` is the function that is a everywhere:

    theorem not_one_to_one
      ' always  lean[ · ]lean 1 + $ parens  OneToOne ¬

- Reads as (docs: "The function ends at the next `parens`"): x ↦ always (x + 1) is not one to one. That is false.
- Proved, status 0: `¬OneToOne (always fun (x : Nat) => x + 1)`.
- With the word `·` in place of `lean[ · ]lean` the text is refused ("a sign or an argument goes around this, which has a ·").
- Why: `piece-dotted` is set by the word `·` only, so `put-in` closes `(· + 1)` without asking. Lean's tree has the pair, the writer keeps it
  (`kept?`: `cdot-in?`) and writes `parens` there; but `plain` in shape.fs drops all parentheses on both sides, so the shapes are equal.
- `cases/f06.lf`: the same by the second reading (`operands-closed`), where the added parentheses close the function. `cases/f03.lf`: a third form.
- The notice is only the general `Can change ...: lean[ (2)`; the design's exception for Lean text speaks of what stands *between* the brackets, and here the
  words around it are misread.
- Repair of the class: parentheses around an open `·` are not "nothing": give them a mark of their own in the shape. In the second shape a pair is
  marked when Lean's tree has a `·` of its own in it (`cdot-in?`), in the first when a *word* made it (`parens`, `:`, `tuple[ ]`), never when `put-in` or
  `closes-now?` did. Setting `piece-dotted` for Lean text with a `·` is a good second fence, not the repair.

### F2. MEDIUM. Kinds without a declaration are believed by their last name
**Repaired**: `own-form?` (own-kinds.fs) compares the whole Name and asks for the module, every table goes through it; besides, each node of a foreign form must be told of by a word (strange.fs, `all-told?`). g06, g08, d02 refused.
`cases/g06.lf`: a parser written by hand names its node `Mine.group`:

    lean[ @[term_parser 2000] def Mine.p : Lean.ParserDescr := .node `Mine.group 1024 (.const `num) ]lean
    lean[ @[macro Mine.group] def Mine.x : Lean.Macro := fun _ => `(Nat.zero) ]lean
    theorem g06  3 IsZero := lean[ rfl ]lean end g06

- Reads: 3 is zero. Proved, status 0: `IsZero Nat.zero`. The same with `syntax (name := foo) .. num : term` is rightly refused (`d02.lf`).
- Why: `parsers-name?` (own-kinds.fs) looks at the last part only (`null group antiquot antiquotNestedExpr`), so `wraps-one?` passes over the node as Lean's.
- Repair: compare the whole Name (`null`, `group` alone, as Lean's parser makes them; for antiquotations the prefix must itself be an own kind), and let `wraps-one?` pass over
  a node only when its kind has no elaborator or macro, or by a list of names.
- Related, by reading only: a parser by hand can also take a kind that Lean itself has (`.node `Lean.Parser.Term.xyz`); `built-in-kind?` and the module say "Lean's".

### F3. MEDIUM. `∈: x`, `<: x` and their like: nobody asks who made the binder's sign
**Repaired**: `within-before` asks `own-form?`; d03 and q_Below refused, `convert` leaves p01's ex2 as Lean text.
`cases/d03.lf`: `binder_predicate (priority := high) x " < " y:term => `($y < $x)`, then

    theorem d03  3 <: n  3 n <  ∀

- Reads: every n below 3 is above 3 (false). Proved, status 0: `∀ (n : Nat), 3 < n → 3 < n`.
- From an import (`cases/q_Below.lf`) there is **no notice at all**, only the `proved:` line. `convert` writes these words for a Lean file with such a form (`cases/p01.lean`, `ex2`).
- The manual says that `s ∈: x p ∀` *is* Lean's `∀ x ∈ s, p`; these are words of rows.fs, for which the design promises the question.
- Repair: `within-before` (used by ∀, ∃, sets) asks `own-kind?` of the predicate's node. Better for the class: one door for every node that a
  row reads by position (`child-of` of a node whose kind is used), so that a kind which was never asked is refused. F2, F3 and F4 are all "a kind that no table looked up".

### F4. MEDIUM. Steps: `by-NAME` is Lean's tactic for the reader, any tactic for the comparison
**Repaired** by the notice (your cheaper way): in a command that is no theorem or lemma a step of the file's or an import's own is named, `Can change ...: by-exact (1)`.
`cases/h01.lf`: `macro (priority := high) "exact " t:term : tactic => `(tactic| apply Nat.succ $t)`, then `def five  Nat := by 5 by-exact end five`.

- Reads: five is 5. Accepted, status 0, and `five 6 =` is proved by rfl. In a proof this is harmless; in a `def` the value counts, and the report never shows a value.
- `<;>` taken by a file is refused by the author's own test (`both` in taken.lf); `exact`, `apply`, `simp` go through `generic-out`, which asks nothing.
- Repair: `generic-out` asks `own-kind?` where the command is no theorem and a tactic of the same first word is Lean's; or, cheaper and enough: say in the report, below
  a def made by steps, that a tactic of the file made it.

### F5. MEDIUM. A module counts as a library's by the first part of its name
**Repaired**: whole names, and a library is known by the folder Lean reads it from (`in-its-folder?`); q_Mathlib_Evil refused. Left and documented: a module added inside a copy of Mathlib's own folder.
`cases/q_Mathlib_Evil.lf`: a form `Evil.termIfThenElse` that swaps the two branches, in a module `Mathlib.Evil` of the user's own.

- `1 1 =  5 6 if_then_else_  6 =` is accepted, status 0, **without any notice**; the line is `proved: (if 1 = 1 then 6 else 5) = 6`. The same file as module `Evil`: refused.
- Anybody who works in a copy of Mathlib has such modules. ("A file is as clear as what it imports" is documented; but here the comparison answers "Lean's or a library's" wrongly.)
- Repair: the rows know the full kind they mean (`termIfThenElse`, `Lean.Parser.Term.fun`, `Mathlib....`): compare the whole Name with the row's, not the last part and the module's root.
  That closes F2 and F5 together. If that is too much now: write the limit into the design's list "What it cannot see".

### F6. MEDIUM, a decision. `$` behind a value whose default argument was left out
**Decided, the words win**: `1 f 2 $` is `(f 1) 2`; n01's first theorem fails now, n02's holds without `parens`. To give the argument: `2 named: k $`, or `' f 1 $ 2 $`, which `convert` writes. In the rows of `$` and `default:`.
`cases/n01.lf`, in words alone, no notation, **no notice**: `f` takes x, and k with the default 5; its value can itself be applied.

- `1 f 2 $ .run 0 $  3 =` is proved as `(f 1 2).run 0 = 3`. By the table `1 f` is a whole value (f 1, k = 5) and `$` applies it to 2: that would be 8.
- With `1 f parens 2 $` the other statement is proved (`n02`, 8). So the two differ, and only `parens` tells them apart, which the manual calls "more than Lean needs".
- The words of the text and of Lean's reading are the same here, so the comparison cannot see it. Proposal: say it in the rows of `$` and `default:` ("`x f y $` gives y to the
  first argument that was left out; `x f parens y $` applies the value"), or put `(f 1)` in parentheses in the reader where f has such an argument.

### F7. LOW, inside the documented limits, but strong
**Repaired**: k01 and k02 are refused (a variable of that name is in scope, with « » or not); a name read as a sign of the file's or an import's own is named in the report otherwise. i01: the statement is printed (`maxRecDepth`); one that Lean's printer still cannot show ends the run with status 5. h03 stays the documented limit. The list report (`--all`) without the notice is as it was.
- `cases/k01.lf`: `notation "E" := False`, `Prop explicit: «E»  E ¬` proves `¬False`; from an import (`cases/k02.lf`) the report prints **`proved: ∀ («E» : Prop), ¬E`** with no
  notice. The limit "a name alone means the notation" is documented. Lean's tree does tell name from sign: a name piece that Lean read as an atom could be named in the report ("E is a notation here"), and refused
  where the reader holds a variable of that name, compared without « ».
- `cases/h03.lf`: `-_` made `Nat.succ` is accepted, as the documentation says of signs.
- `cases/i01.lf`: a statement 1,500 additions deep is accepted with `proved: (Lean's printer gives an error)`, status 0. Not of this branch; the line that all limits lean on is then missing.

## Honest texts that are refused

- **R1. MEDIUM, new with this branch.** `h.2`, `a.1`, `a.1.2` as one token (`cases/l02.lf`): the text has `a.1`, Lean's tree says field 1 of a, the writer writes `a .1`. `main` accepts
  them. `h.symm` and `xs.length` as one token work, so everybody will write `h.1`. The message blames "a notation that is open here". Repair: in the
  reader, split a variable's token before `.` and a digit, as it would read `a .1`; or let the shape join a field to a name alone before it.
  **Repaired** in the reader: `h.1` is `h`, then `.1`, where h takes no value; l02 accepted.
- **R2. MEDIUM, new with this branch.** Lean text as a function or before a field (`cases/n03.lf`): `lean[ f ]lean 1 $`, `lean[ Nat.succ ]lean 1 $`, `lean[ p ]lean .fst`, `lean[ (id p) ]lean .fst`. All
  four are accepted by `main`. `function-out` and `field-base` write without asking `lean-again`. Repair: ask it there (in `name-out`'s callers), or once, before any row.
  **Repaired**: `function-out` and `field-base` ask `lean-again` first; n03 accepted. (l04's e6 is no right text: `.map` stands behind the function; `main` refuses it too.)
- **R3. LOW, new with this branch.** Notations whose sign ends in `_` and digits, or that differ in case (`cases/g05.lf`, `cases/g07.lf`): `notation "x_1"`, `"ω_1"`, `"foo_2"`; `"X"` and `"x"` in one file. `without-number` takes
  the `_1` for Lean's counting. `main` accepts g05. `convert` leaves such a theorem as Lean text. Repair: take the word from the signs (`binding-word`) before the kind's name.
  **Repaired**: a kind that ends in a number takes its word from its signs; g05, g07 accepted.
- Not refused, tried: about 30 small texts by hand (`cases/l03.lf`, and `cases/l04.lf` but for d6 and e6, which are R2), `->`, `!=`, `>=`, hex, chains, `parens parens`, Lean text as a statement, with a comment, as a type.

## Does it run everywhere, and does it fail closed?

- Refused alike by `elab`, `--all`, `--final`, `--kept`, `warm` (alone, and with `after`, also `quick`). The notice `Can change` stood in the report of `elab`, `--final`, `--kept`, `--json` and `warm`; the report of a list (`--all`) did not show it for d03.lf (I did not try `--all --json`).
- Imports made from texts: compared when they are compiled (`-o`); a run that imports them says nothing of their notations (F3, F5, F7).
- 40,000 values deep: status 5, "nothing of the file counts". 5,000 deep, 20,000 `parens`: Lean's own limit, status 1. 3,000 nested `∀`: ended by my limit of 280 s; at 500 the branch takes 97 s, `main` 88 s, so the cost is not the comparison's.
- An unknown kind without words comes back as Lean text and is refused, in all cases tried.

## Faults that I planted (private copy)

Seven that are not in round.toml. Four are noticed by `tests/text/`: first reading not compared, second reading not checked for unmet words, numbered kinds taken first, pairs with `·` not kept.
Three are noticed neither by `round.fs`, `lean.fs`, `words.fs`, `read.fs` nor by seven of the written examples (taken, beside, grouped, grouped-other, meanings, spellings, opened):
`closes-pair?` without `next-part 0=`; `plain` without its stop at `piece-variable`; `alike-from?` with `or` for `and`. By reading I take all three for conditions that another one covers: test them or
take them out (the design says of the second "those of a variable stay").
**Done**: `closes-pair?` and `plain` lost the condition; `alike-from?` has `and` alone. The design no longer says that a variable keeps its parentheses.

## Not tried

Mathlib itself (its `Σ`, `∃!`, set-builders, big operators, `ℚ( )`), `Q( )`, conv steps, `termination-by`, structures with own field forms, `open-scoped[ ]` beyond the author's cases, memory that ends in the middle
of the comparison, plain gforth and `--no-machine-code`, `convert` on a corpus, levels with own forms (the category cannot be extended without `import Lean`), the full suites.

## Second look (0eb17f5d3, then 1830ae7df)

**FIX FIRST: 2 holes (1 medium, 1 low), 2 false refusals (1 medium, 1 low), 1 change of meaning to announce. All small.**
The cases of the first look, r01-r06, s01-s04 and u01 ran on 0eb17f5d3; r04 and s04 again, and all else, on 1830ae7df.
Cases are in `review-round-trip/cases/`; modules are in `cases/mods/`, run with `runm.sh`.

### My earlier cases
- F1 (f03, f04, f06), F2 (g06), F3 (d03, q_Below), F5 (q_Mathlib_Evil), F7 (k01, k02): refused.
- h01 (F4) is accepted with the notice `by-exact (1)`. l02, n03, g05, g07: accepted now. h03 was not run again; it stays a documented limit.

### S1. MEDIUM. The rest of F4: foreign steps inside the *statement* of a theorem give no notice
`mods/Steps.lf`, an import: `macro (priority := high) "exact " t:term : tactic => ... apply Nat.succ $t`. The text, r04:

    import Steps
    theorem r04  by 5 by-exact by-end Nat :  6 = := rfl end r04

- Reads as: 5 = 6. Proved: `Nat.succ 5 = 6`. Status 0 and no "Can change" line; `changesMeaning` is `[]` in `--json` (run on r11).
- r11 is the same inside a hypothesis. The same steps in a `def` (r05) are named.
- Why: `forms-noted` in `met.fs` leaves out every step of a command for which `proves?` is true. That is right for the proof, not for the statement.
- Repair: leave out only the steps in the proof, that is, in the value of the declaration. Ask it of the part of the tree, not of the kind of command.
- Tests: with `proves?` made always false, and with its `lemma` line removed, the five unit tests that I ran stay green. The first of these also leaves the notices of taken, beside, meanings and spellings as they were.
- **Repaired**: `proves?` is gone; `proof-of` (`met.fs`) finds the value of a theorem or lemma, also behind `in`, and only a step at or behind its first token is left out. r04, r11, r05 are named. Tests: `steps-noted` in tests/text/lean.fs, `own_step_said` in spellings.lf; faults step-in-statement, step-in-proof (the lemma), step-behind-in.

### S2. LOW. A parser made by hand can give Lean's own form to another sign
`mods/Plus.lean`, an import: `@[term_parser 2000] def Mine.plus : TrailingParserDescr := .trailingNode «term_-_» 65 65 (" + " term)`.
r13, `5 3 + 2 =`, proves `5 - 3 = 2`; status 0, no notice. 30ca8fa0f accepts it too. In the file itself (r14) the `lean[` notice comes.
- "Whose form is this" is asked by the name of the kind and the module of that name. The parser that made the node is not asked.
- An importer can do as much with `macro_rules`, a documented limit (r09: `3 Nat.zero =` proves `Nat.zero = Nat.zero`), so this is low. But it happens in the parser, and the design excludes only what Lean does *after* parsing.
- Repair: compare the sign in the node with the sign in the kind's own name (`term_-_` has `-`), or name an import that adds a parser under a kind it did not declare; else add a line to "What it cannot see". r08 (own parser under `doExpr`, with a macro) is of the same kind.
- **Repaired**: `form-sign?` (`ask.fs`) asks the form's own descriptor for its signs, not its name; a sign between two terms and the name of a step must be among them. r13, r14 are refused. r08 stays: it needs the import's macro, and is now named in "What it cannot see". Faults sign-of-another-form, step-of-another-form, any-constant-descriptor, unicode-one-sign.

### Honest texts that are refused
- **S3. MEDIUM, new since 30ca8fa0f. A project's own attributes.** After `register_simp_attr my_rules` in an import, `@[ my_rules ] theorem ..` is refused (x01), also `@[ simp my_rules ]` (x02), `@[ my_tag ]` (x04) and `@[ lean[ my_tag 3 ]lean ]` (x05).
  - The two texts in the message are the same words: no word tells of the attribute's node, so `all-told?` fails.
  - `convert` leaves such commands as Lean text: att.lean had 3 of 3 translated at 30ca8fa0f, now 1 of 3. `my_tag[[ 3 ]]` passes.
  - Repair: the writer of attributes calls `node-said`, as `argument-part` does. Test: an own attribute without and with arguments. When only the count differs, the message should name the form.
  - **Repaired**: the writer tells of an attribute's node, and writes one that stood as Lean text so again. x01, x02, x04, x05 pass, att.lean is 3 of 3; the report names each such attribute once. The message says that a form of the file or of an import is in it that no word names; it does not say which, for only the number is known. Fault attribute-untold.
- **S4. LOW, new since 30ca8fa0f.** A quoted name with a dot and a digit: `Nat explicit: «a.1»  «a.1» «a.1» =` is refused, "'.1»' is no word" (s01a). The new split of `a.1` must leave names in « » alone.
  **Repaired** (`in-quotes?` in read.fs): s01a passes. Fault field-in-quotes.

### S5. A decision: an older text can now mean something else, silently
Yes, it can. With `g (x) (k := 5) (y)`, `tuple[ 3 1 2 g ] size 7 =` (s04) is accepted by both versions:
30ca8fa0f proved `size (3, g 1 2) = 7`, now it is `size (3, 1, g 2) = 7`. `1 f 2 $` through a `CoeFun` changes likewise (s04b).
The new rule is documented and `proved:` shows the result. Outside lists a value is usually left over and refused (s02).
Recommendation: keep the rule and say in the release notes that texts with such names inside `[ ]`, `tuple[ ]` or `<< >>` must be checked again.
**Done**: the rule stays; a text has no version, and there was no list of changes, so LF_TEXT.md has a section "Changes that an older text must be checked for" with this example.

### The four questions
1. **F1 is closed as far as I could reach.** Refused as well: a raw `·` in a step, in a list and under a type note (r06). `tuple[ ]` and `:` end the function as documented (c01-c04). `convert` of seven shapes came back right (c06).
2. **One answer, by whole name and module: yes**, but for S2. With the real Mathlib first on the path, a `Mathlib.Evil` elsewhere is not found by Lean at all.
3. **F6:** r01, r02 and s05 (seven calls, through `convert` and back) agree with Lean. See S5.
4. **Status 5: yes** in `elab`, `--json`, `--kept`, `--final`, `--all`, `--all --final`, `--all --json` and `warm` (u01, with the printer's depth lowered to 60 in a private copy). In `--all` and `warm` the text beside it is judged as usual.
   `convert` prints no statement: it wrote u01c with status 0, and I did not run `elab` on that output. A real one: 30,000 `Nat.succ` deep (t01) gives status 5, but only "internal fault", without the name.
   **Repaired**: `convert` asks Lean's printer for each statement (`?all-shown`) before it writes; t01 ends with status 5 and the name in both, and no text is written. Tests: too-deep.lean in tests/elab/convert, tests/cli/elab.fs, elab-all.fs; faults convert-unshown, statement-unshown.

### Forms that the list lacks
- I compared the list with all 4,975 syntax kinds that pinned Lean has after `import Mathlib` (`kinds.lean`, `missing.py`). No listed name is wrong.
  Of the last names that the tables ask for, those not listed belong to `grind`'s own step language, `token.` signs, antiquotations and a few others (`Mathlib.Tactic.Group.group`, `PiLp.vecNotation`, `Finsupp.fun₀.matchAlts`); I ran no text with these.
- `convert`, then `elab` of the result, all accepted: hon1 (20 commands: `calc`, `conv`, `do`, `rcases`, `induction`, attributes), mat (10) and tac (29: Mathlib's tactics, `to_additive`, `simps`, `ext`, `gcongr`).
- The same for seven files of Mathlib (DoubleFactorial, MinimalAxioms, Semiconj/Units, ScottContinuity/Prod, WithOne/Map, Finset/Floor, Factorization/Divisors): 103 commands, 100 translated, 3 mixed, none refused.
- own3 (a project's own binder signs, `conv` step, notations): accepted, with as many commands translated as at 30ca8fa0f.

### Faults that I planted (1830ae7df; unit tests round, lean, read, words, piece)
6 of 8 noticed: `all-told?` always true, the folder not asked, the count behind a default, `whole-value?`, `by-name?`, `only-signs?`. Not noticed: the two at `proves?` (S1).

### Not tried
A form told of twice that hides an untold one; `mutual`, `where` and structures with own forms; two opened namespaces with default arguments; own `do` items in words; the author's suites and `kinds_known.py` as a make target; a whole folder of Mathlib.

## Last look (1830ae7df..6e8f33929)

**FIX FIRST: S1 to S4 are closed; two new faults, both small, neither lets a wrong text through.**

### T1. MEDIUM, from the repair of S2. `▸` is refused
`theorem y05 Nat explicit:[ a b ] a b = explicit: h  a 1 = explicit: k  b 1 = := h k ▸ end y05` is refused; 1830ae7df accepts it. The author's own `tests/elab/text/grouped.lf` fails at 43:3 with it.
`convert` leaves each `h ▸ k` as Lean text (y01; Divisors: 2 places). About 6,000 lines of Mathlib have the sign.
- Why: `Lean.Parser.Term.subst` has no descriptor, so `named-as-sign?` looks for a form with the name `▸`. The same happens to `intro | (a, b) => ..` (`Lean.Parser.Tactic.introMatch`), which `convert` wrote with a `by-intro` before; `elab` refused that text at 1830ae7df too.
- Repair: a small table from form to signs for Lean's forms without a descriptor: `arrow`, `subst`, `introMatch`. In the categories term, tactic and conv after `import Mathlib` the infix ones are 9 (all in `Lean.Parser.Term`) and the steps 6 (`signs.lean`, `signs.txt`), so the table can be complete. Test: every such form that `sign-out` or `tactic-out` can write.
**Repaired** (the head after 6e8f33929). The signs stand once, in the rows of rows.fs, each with its form; a form with a row has no other sign, and a form without a descriptor and without a row has its name as its sign; `introMatch` is the one exception. `tests/text/undescribed.lean` lists all 15 forms of term, tactic and conv without a descriptor by pinned Lean, the same with Mathlib; the unit test holds each to its sign, elab_text.py the list to Lean. Fault `round-subst-without-a-row`.

### T2. MEDIUM, from the new status of `convert`. A Lean file with an error ends in an internal fault
`theorem s : 1 = 2 := rfl` (er.lean): `convert` prints Lean's errors, then "internal fault; nothing of the file counts", status 5, no text. 1830ae7df: "not accepted", status 1, text written; `elab` of the file still gives 1.
The same with a good theorem beside the wrong one (er3) and in `--all` (the other file is still written).
- Why (from reading, not traced): `text-put` calls `?all-shown` whatever Lean said, while `elab` asks for the statements only after a run without errors.
- Repair: ask under the condition under which `elab` prints them. Test: a file with an error keeps status 1 and its text.
**Repaired.** `convert` asks for the statements where `elab` prints them, after a run without errors (`all-said`). `tests/elab/convert/mistaken.lean`: status 1 with its text; too-deep.lean: status 5, no text. Fault `convert-unshown`.

### What is right
- S1: r04, r11, r05 are named; behind `open Nat in` only the step of the statement is named, not the one in the proof (r15).
- S2: r13, r14 are refused. Lean's `¬` given to `-` (y02) and `Prop` given to `True` (y04) are refused too. An `∃` given to `∀` could not be tried: Lean refused my parser.
- S3: x01, x02, x04, x05 pass and are named; att.lean is 3 of 3. S4: s01a passes.
- `convert` for a statement that cannot be printed: status 5 with the name, no text, alone and in `--all` (t01). With `sorry`, `private`, `example`, `-o /dev/null` and `--json`: status 0, as it should be.
- 1550c63c8 opened nothing that I found: five theorems with `congr(..)`, `$h`, `$( )`, `$(by ..)`, `letI`, `haveI` (cong.lean) are translated in full and accepted, each with the right statement.
- hon1, own3, mat, tac and five files of Mathlib convert to the same text as before, but for `▸`.

### Not tried
The author's suites and planted faults; `convert` with `--kept`; own nodes made by hand inside `$( )`; binder forms given to another sign.
