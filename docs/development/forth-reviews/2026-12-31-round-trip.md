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
