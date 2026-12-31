# Review: words for programs in LeanForth text, branch B (meaning)

`tr-programs-b` at e48d98912 against d2f6a7937. **FIX FIRST: 2 high, 1 medium, 4 low (3 of them false refusals).**
Reviewer: independent AI reviewer (Opus 5.6). This does not take the place of the owner's yes. Cases: `review-programs-b/cases/`; what was tried and held: `cases/held/`; the patch tried: `review-programs-b/repair-1.patch`.

The general comparison sees all the new forms that I tried but one: Lean text given as the value of `do-run` (M1). It also cannot see which variable or constant a name is (M2, M3).

## Findings

### M1 (high, new): `lean[ t ]lean do-run` is read as an action, not as a value, and is accepted

`src/text/actions.fs`, `act-value`; `src/text/shape.fs`, `sort-of`. `m1-lean-value-is-action.lf`, status 0:

```text
def f1
  Nat explicit: n
  Nat Id
:= do[
  lean[ do return n ]lean do-run
  n 3 + do-return
]do
end f1
example
  7 f1 7 =
:= by by-rfl
end example
```

- Reads as: run the value `do return n`; its `return` leaves that value only ("`do-return` leaves the nearest `do[ ]do`"); then return n + 3, so `f1 7` is 10.
- Is: `do return n` alone in its line is Lean's nested `do`, whose `return` leaves f1. `f1 7 = 7` is accepted.
- The same with `lean[ if n = 5 then return 0 ]lean do-run` (`f5 5 = 0`, same file) and `lean[ return 2 ]lean do-run`. `lean[ x := 5 ]lean do-run` and `lean[ let n := 0 ]lean do-run`, which are no values at all, are accepted as actions too; the second hides n for the lines behind it.

Why: `act-value` puts parentheses around a value that begins with `do`, `if`, `return` and so on, but it looks up the whole token, and for Lean text that is the whole text. The writer then writes Lean's node as `do-lean[ .. ]lean`, and a Lean text has the same sort in a shape whether `lean[` or `do-lean[` opened it. When the action stands alone in its block it is refused; with a second action beside it, it passes.

Repair, tried (`repair-1.patch`): Lean text as the value of an action always stands in parentheses, so Lean must read a term.

```forth
: act-value ( v -- p )
  dup leftmost  dup piece piece-raw @  swap piece-text act-words name-table-find  or
  if parenthesized else alone then ;
```

With it f1 is refused (a value that is run must give Unit), f5 and the `let` are refused by Lean's parser, and `lean[ do return 5 ]lean do-let← x` and `.. ←_`, refused today, are accepted with the right result (`m1-after-repair.lf`: its other commands have no error; f1 is the one refused). A Lean text over several lines still goes. As a second fence, give the text of `do-lean[` and `by-lean[` a sort of its own in the shape (not tried). `tests/text/actions.fs` and `action-words.fs` pass on the repaired copy unchanged, so none of their tests sees the difference: a test and a planted fault are missing.

**Answer (8cc99de78):** both fences. The text of `do-lean[` and `by-lean[` has a sort of its own in the shape (`raw-step`), so a value that Lean reads as an action is refused whatever its first word. Lean text whose first word begins an action (`do`, `let`, `if`, `return` ..) stands in parentheses as the value of one. Not always, as proposed: `convert` compares Lean's own parentheses, and with them 14 commands of 25 files of Mathlib went back to Lean text (all with a quotation, `` `(..) ``). f1, f5 and the `let` are refused, `lean[ do return 5 ]lean do-let← x` is read. Faults lean-value-is-action, lean-act-sort, lean-step-sort; `tests/elab/text/pattern-names.lf` and `given-values.lf`.

### M2 (high; older for the alternatives of a value, new for `if-let[`, `do-let[`, `match-with`): a name bound by a pattern is read as the library's function

`m2-pattern-name.lf`, status 0, with `dbl n := 2 * n` in the file:

```text
def a1
  Nat Nat → Option explicit: e
  Nat Id
:= do[
  e if-let[ ' dbl some ] 5 dbl do-return then
  0 do-return
]do
end a1
example var: x 1 x + fun some a1 6 = := rfl end example
```

- Reads as: `5 dbl` gives a value to `dbl`. LF_PROGRAMS.md: a name bound by a pattern "takes no values there", so it can only be the library's; LF_TEXT.md: "the names in the patterns of an alternative do not hide those of the library". By both it is 10.
- Is: the variable of the pattern, `1 + 5`. `a1 .. = 6` is accepted; so with `do-let[ ' dbl some | .. ]` and with `match-with`.
- **`convert` writes this itself** and counts it as translated (`conv1.lean`, p1). The constants are right (`--compare`: all equal); the text misleads. The report has no line that warns.
- d2f6a7937 does the same for a `def` with alternatives (run). Names of `do-let:=`, `for:`, `catch:`, `tuple[ ]`, `do-if:`, `equation:` and `do-result←` are right: there `3 dbl` is refused.

A shape cannot see it: `5 dbl` and `5 dbl $` are the same groups. Repair (not tried): in a pattern (`pattern-read`, and between `|` and `=>`), a name without values that is neither a constructor nor marked `match_pattern` in the environment becomes a variable of the scope (`local+`), in the reader and in the writer. Then `5 dbl` is refused, `dbl 5 $` is what `convert` writes, and `[ dbl some ]` needs no tick. Correct the sentence in LF_TEXT.md with it.

**Answer (8cc99de78):** repaired in one place for all patterns, reader and writer: in a pattern a name of one part takes no values, and behind it it is a variable, unless one of its meanings is a constructor or has `@[match_pattern]` (Lean's own function is asked), or it is a sign of Lean's grammar, as ℕ. `5 dbl` is refused, `convert` writes `dbl 5 $`, `[ dbl some ]` needs no tick. Tried with a case each, right and refused: alternatives of a `def`, `fun[ | ]`, `match[ ]`, `if-let[ ]`, `else-if-let[ ]`, `do-let[ | ]`, `match-with`, `by-match-with`; and those that were right before: `var: tuple[ ]`, `let:= tuple[ ]`, `have:= << >>`, `catch:`, `by-obtain`, `by-intro`, `by-rintro`, `by-cases-with`, `by-induction-with`, `by-let:=`. `intro` with alternatives has no words and stays Lean text. LF_TEXT.md and the design's list are corrected.

### M3 (medium): a name bound by `do-lean[ .. ]lean` is read as the library's

`m3-name-bound-by-lean-text.lf`: behind `do-lean[ let dbl := fun x => x + 1 ]lean`, `n dbl do-return` is n + 1, and `3 l1 4 =` is accepted, where the words say 6. `convert` writes the same behind `let rec dbl` (`conv1.lean`, p2; counted as mixed). The report does name it ("Can change what the words after it mean: do-lean[ (1)"), so this is told, but LF_PROGRAMS.md does not say it.
Repair (not tried): from Lean's tree of a `do-lean[` text take the names that it binds, and refuse a later word of the block that the reader took for a library's function of that name. At the least a sentence in LF_PROGRAMS.md, "Lean text among actions".

**Answer (8cc99de78):** refused, that costs less than a place in the report: a name list from Lean's tree is not there when the next word is read. Behind a `do-lean[` text with `let` or `have` in it each of its names is a variable, but for constructors; `convert` writes `dbl n $`. What a form of the file names without either word is not seen, and `by-lean[ obtain .. ]lean` is as on main: the report names the text. Both are in LF_PROGRAMS.md or the design's list.

### Low

- **M4, false refusal.** `do[ 3 some do-return ]do do-let←[ x some | none do-return ]` is refused: `fitted` puts no parentheses around the `do`, so Lean reads a nested block whose `return` leaves the function. The comparison catches it. Repair, tried in the same patch: `swap act-value part+` in the place of `swap +alone` in `fitted`.
**Answer (8cc99de78):** repaired as proposed; `given-values.lf`.

- **M5, false refusal.** `do-lean[ let some x := e | return 1 ]lean` with actions behind it: "this Lean text is not whole by itself". Lean's node takes the rest of the block in. The page should say that such a text must hold the rest too, or the message should.
**Answer (8cc99de78):** the page says it: such a text holds the actions behind it too, and `do-let[ ]` does not need that.

- **M6, false refusal.** `"a {x}" throwError_`: the plain text is read by Lean as one with a value. Refused rightly as it stands; parentheses around a text in quotes would make it right (not tried).
**Answer (8cc99de78):** repaired: a plain text as the value of `throwError_`, `throwErrorAt_`, `panic!_`, `do-trace_[ ]` and `do-dbg_trace_` stands in parentheses.

- **M7, message.** An action that the file itself defines, `do-tick`, is refused with two texts that are word for word the same, and the reason only in the last line. The page says "of a library"; say that it must be written as `do-lean[ tick ]lean`.

**Answer (8cc99de78):** the page says that a form of the file is `do-lean[ tick ]lean`. The message is unchanged: it is that of every form of the file, and its last line has the reason.

## What held

- **Own forms.** `syntax "break"` with a higher priority, `syntax "return" term`, `"continue"`, `"if " .. " then "` beside Lean's, `s!` with a higher priority, a sign `return` between two terms that takes the next line, a notation `x` beside a variable x of `for:` or `do-let:=`: all refused. A scoped `==` is refused by Lean as ambiguous.
- **Lean 4.35's soft words.** `2 assert do-run` with a function `assert` of the file is Lean's assertion, which does nothing: refused, also as `lean[ assert 2 ]lean`.
- **Which `if` an `else` belongs to**, nested in words and with a `do-lean[ if .. ]lean` before the `else`: right (five results by `rfl`). An inner `try` without `catch:` would take the outer one's: refused.
- **Order and scope.** `s!` with two and three values, a backslash before a hole, `\{`, one text in another; `for:[ ]`; `do-block` against `do[ ]do`; a name of a branch behind its `then`; the name of a pattern in `else` and behind the `|` of `do-let[`; changes of a `mut` pair; `try`, `catch:`, `finally` with a state.
- **`macro_rules` for `return`** changes the program with status 0. That is in the design's list of what cannot be seen, and the report names the Lean text.
- **`convert`.** Two files of mine (37 commands: many results by `rfl`, `match` with several patterns, `catch` with alternatives, `let rec`, loops) and five of Lean's own source as files of their own (Injection, GeneralizeVars, AbstractMVars, Check, KAbstract: 53 commands, 46 translated, 3 mixed, 4 still Lean): status 0, and `--compare` finds no constant different, missing or added. In Check one is "equal but for the place of a panic".

## Not tried

Mathlib and Qq (`~q( )`, `Q( )`), `matches[ ]` beyond the branch's own sample; forms and signs that come from an import of one's own (only the file's own); `--final`; plain gforth and 0.7.3; the suites, but for `tests/text/actions.fs` and `action-words.fs` on the repaired copy; Forth style and the planted faults. M2's and M3's repairs are proposals only. One process at a time at nice 15; nothing outside `review-programs-b/` was written but this page and one scratch file.

## Second look (2026-12-31, 84adf04dd, source as of 42894a851)

**GO WITH ONE SMALL CHANGE (N1, medium).** M1 and M2 are closed; all cases of the first look are refused or right. Cases: `review-programs-b/cases/second/`; repair tried: `review-programs-b/repair-2.patch`.

**M1: closed. The parentheses rule only decides what is refused; the sort of its own (`raw-step`) is what makes it safe.** 32 Lean texts as the value of `do-run` (`values.lf`): a comment before the first word (`/- -/`, `--`, `/--/ -/`), a line break behind `do`, `do{ }`, `return(n)`, `if(..)`, `let(..)`, `have`, `letI'`, `haveI'`, `erased`, `x := 0`, `(x, _) := ..`, `x ← ..`, `for`, `unless`, `try`, `repeat`, `match`, `dbg_trace`, the file's own `leave n` (a macro that is a `return`) and `tick`. None is accepted as an action. Those that Lean can read as a term are terms: `for`, `unless` and `match` with `return ()` inside leave the inner block only (`passed.lf`, three results by `rfl`).
Cost: a comment before a word that begins an action (`lean[ /- c -/ do return n ]lean do-run`) is refused, where the same text without it is taken. Safe; a comment before any other text goes. Values and actions over several lines with `--` in front: right (v3 in `last.lf`).

**M2: closed for words.** Refused, each with `5 dbl` behind it: `«dbl»` against `dbl` both ways, in patterns, `do-let:=`, a header and `do-lean[`; a name that is one of Lean's signs but quoted (`«from»`); Lean text as a pattern, with a comment and with parentheses inside; `fun[ | ]`, `match[ ]`, `<< >>`, `_@_` on both sides, `_ ::`, `[ dbl _ ]`, `.some`; `@dbl`; `by-rename-i[ ]`, `by-rintro[ ]`. The exceptions for constructors, `@[match_pattern]` and signs of the token table are Lean's own rule in a pattern, and I found no text where they mislead there. `convert` now writes `dbl 5 $` in the branch and `5 dbl` in the `else`.

### N1 (medium): behind `do-lean[ let succ := .. ]lean` the exception for constructors is wrong

`lean-names-bound` uses the rule for patterns, but the name directly behind `let` or `have` is always a new variable, a constructor's name too. `lean-lets.lf`, status 0, behind `open Nat`:

```text
def b5
  Nat explicit: n Nat Id
:= do[ do-lean[ let succ := fun x => x + 5 ]lean n succ do-return ]do
end b5
example 3 b5 8 = := rfl end example
```

`3 succ` reads as 4, and LF_PROGRAMS.md says so ("no name of that text takes values, but for constructors"); it is 8. The same with a function marked `@[match_pattern]`. `convert` writes it for `let rec succ` (`conv2.lean`, p1, counted as mixed). The report names the `do-lean[`, hence medium.
Repair, tried: the name behind `let`, `have`, `mut`, `rec` is a variable whatever it is; the other names of the text go by the pattern rule, as now (Lean keeps a constructor in `let ⟨..⟩`). Then b5 is refused and `convert` writes `succ n $`; `actions.fs`, `action-words.fs` and `lean.fs` of tests/text pass. The page's sentence, a test and a planted fault go with it. The patch also takes `erased` (Lean 4.35's `erased x := v`), which names something without `let`.

### Low, older than the branch

- **N2.** `open[ Nat ]`, alone in brackets, is refused by the comparison ("a form of the file or of an import is in it"), also at e48d98912; `open Nat` and `open[ Lean Meta ]` go. A false refusal; I did not look for the cause.

**Run besides:** `convert` and `--compare` on three files of mine (46 commands): no constant different, missing or added. RInjection converts to the same text as before. **Not run again:** the other four files of Lean's source, Mathlib, the suites, plain gforth; `by-lean[ obtain .. ]lean` stays a stated limit. One process at a time at nice 15.

**Answer to the second look (the commit after 84adf04dd):**
- N1: done as proposed, with one table of words (`naming-words`: let, have, mut, rec, erased) for both questions (read-only; the ratchet row of open.fs for tables grows by one); three refusals and one that stays, the fault lean-let-constructor, the page's sentence.
- N2: repaired. `open` was a name for the comparison in `open Nat` and a sign of Lean's in `open[ Nat ]`; both now begin alike (so do `universe`, `include`, `omit`). Test in round.fs, fault open-one-name.
