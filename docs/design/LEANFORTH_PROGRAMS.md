# Programs in LeanForth text: `do` blocks, quotations, commands that define grammar (design, 2026-12-30)

Status: designed, nothing built, not reviewed; the spellings wait for the owner's yes. It details slice T7 of [LEANFORTH_TEXT.md](LEANFORTH_TEXT.md), whose rules all hold here:
values stand before the word that takes them, a word may read the next name, structure words are closed, and a sign of Lean's or Mathlib's is its own word with `_` for each value.
Numbers are marked M (measured, [section 7](#7-how-it-was-measured)), R (read in Lean's source) or E (estimated).

**In short.** In `Mathlib/Tactic`, `Lean`, `Util`, `Testing` and `Deprecated` 58.9 % of the commands are translated (5,040 of 8,551, M). With the words below every syntax kind of 96 % would have a spelling;
about 95 % is what to expect, since some commands whose kinds all have words fail for other reasons today (E). About 4 % stay Lean text or mixed.
Most of the words are not new: a program is written with `:`-like words that read a name, Forth's `if ... else ... then` and `begin ... while ... repeat`, and Lean's own signs.

## 1. What stands in Lean text today

The section "Tactic" of the runs of 2026-12-29 has 490 files; 25 of them, `Mathlib/Control`, are mathematics (96.7 % translated) and are left out here. That is why the figure is 58.9 % and not the 62.6 % of that section's summary.
The other 465 files hold 3,511 commands that are mixed or still Lean; 3,499 of them (99.7 %) could be matched with Lean's own tree of the same command. For each, the syntax kinds inside its Lean
parts that no translated command has were counted. *Alone*: nothing else stops the command. *With others*: it is one of several.

### Programs: 3,499 commands with a Lean part (M)

| Syntax | Alone | With others | Words in |
| --- | ---: | ---: | --- |
| `do` with `let`, `←`, `if`, `return` and plain actions (and `return` as a value) | 118 | 2,023 | [3.1](#31-blocks-of-actions) |
| `(← x)` inside a value | 0 | 1,229 | 3.1 |
| quotations `` `(...) `` with `$x` | 56 | 866 | [3.4](#34-quotations) |
| `s!"..{x}.."`, `m!`, `throwError`, `logInfo`, `trace[c]`, `panic!` | 24 | 715 | [3.3](#33-values) |
| a string, a character | 97 | 542 | 3.3 |
| an array `#[a, b]` | 50 | 532 | 3.3 |
| `Q(T)`, `q(t)`: typed quotations of the library Qq | 12 | 550 | 3.3 |
| `syntax`, and the pattern of `macro` and `elab` | 220 | 277 | [3.5](#35-commands-that-define-grammar) |
| a name as data, `` `a `` and ``` ``a ``` | 32 | 435 | 3.3 |
| `match` with actions | 0 | 464 | [3.2](#32-choices-loops-errors) |
| `for` | 0 | 318 | 3.2 |
| `if let` | 7 | 291 | 3.2 |
| `x := v`, `x ← v`: assigning again | 0 | 266 | 3.1 |
| <code>let p := v &#124; other</code> | 0 | 262 | 3.2 |
| `unless` | 0 | 247 | 3.2 |
| signs whose rule exists, but which were never met (`a != b`, `[a:b]`, `x@p`) | 5 | 236 | none needed |
| `elab`, `elab_rules` | 0 | 233 | 3.5 |
| `initialize` | 0 | 194 | [3.6](#36-other-commands) |
| `register_option`, `register_simp_attr`, `declare_config_elab` and their like | 94 | 97 | 3.6 |
| `try`, `catch`, `finally` | 0 | 150 | 3.2 |
| functions behind `where`, `let rec` | 6 | 121 | 3.6 |
| `nat_lit 1` | 55 | 38 | 3.3 |
| `macro`, `macro_rules` | 0 | 83 | 3.5 |
| `break`, `continue` | 0 | 69 | 3.2 |
| `mutual` | 4 | 23 | 3.6 |
| `match_expr`, `let_expr` | 1 | 24 | 3.2 |
| `simproc` | 8 | 12 | 3.5 |
| `while`, `repeat` | 0 | 13 | 3.2 |
| `opaque` | 2 | 0 | 3.6 |
| the small languages JSX and JSON inside Lean | 0 | 31 | stay Lean |
| `leading_parser` | 1 | 16 | stay Lean |
| single steps of tactics | 17 | 18 | not planned here |
| about 30 rare kinds (`declName%`, `unsafe`, `StateRefT`, `include_str`) | 39 | 94 | not planned here |
| nothing missing: all kinds have words, and the command stays Lean all the same | 108 | | repairs, [section 5](#5-slices) |

So a program is stopped by several things at once: plain actions of `do` stand in 2,141 of the 3,499 commands and are the only cause of 118. Building one kind brings little; the slices of section 5 join those that go together.

### Mathematics: a sample (M)

150 files drawn at random from the 838 of the finished mathematics sections that are not translated in full; 361 of their 365 commands with a Lean part were matched. The whole of these sections has 128,567 commands, 2,027 of them (1.6 %) with
a Lean part. Those texts were made before the twelve spellings of branch `tr-spell`.

| Syntax | Alone | With others |
| --- | ---: | ---: |
| nothing missing: repairs | 160 | |
| rare kinds, many with a word since `tr-spell` (`deprecated_module`, `recommended_spelling`, fields in brackets) | 42 | 42 |
| single steps of tactics | 42 | 5 |
| signs whose rule exists | 35 | 8 |
| a string | 2 | 38 |
| quotations | 0 | 19 |
| `do` | 4 | 12 |
| `Q( )`, `q( )` | 0 | 14 |
| `s!`, `throwError` | 2 | 9 |

Programs are not what is left in the mathematics: 30 of these 361 commands. The words of this page change that figure hardly at all.

## 2. How it looks

Mathlib's `getVarsToClear` (`Mathlib/Tactic/ClearExcept.lean`): all hypotheses but the named ones, and but those that are instances.

```lean
def getVarsToClear (preserve : Array FVarId) : MetaM (Array FVarId) := do
  let mut toClear : Array FVarId := #[]
  for decl in ← getLCtx do
    unless preserve.contains decl.fvarId || decl.isAuxDecl do
      if let none ← isClass? decl.type then
        toClear := toClear.push decl.fvarId
  return toClear
```

```text
def getVarsToClear
  FVarId Array explicit: preserve
  FVarId Array MetaM
:= do
  FVarId Array #[ ] do-mut: toClear
  getLCtx ←_ for: decl
    preserve.contains decl.fvarId $ decl.isAuxDecl || unless
      decl.type isClass? if-let←[ none ]
        toClear.push decl.fvarId $ do-to:= toClear
      then
    then
  end for
  toClear do-return
end getVarsToClear
```

**Four rules read all of it.**

1. *A program is a list of actions between `do` and `end do`*; directly behind the `:=` of a declaration `end NAME` closes it, as it closes the steps of `:= by`. Nothing separates the actions: each one ends with its own word.
2. *An action that takes a value ends with a word in `do-`*, as a step of a proof ends with one in `by-`: `e do-run`, `e do-let← x`, `e do-return`. Where no such word stands, it is still a value being built.
3. *A block opens with Lean's word and has its own closer*: `if` and `unless` have `then`, as in Forth; `for:`, `try`, `match-with` have `end for`, `end try`, `end match`.
4. *`:=` in a word means the value itself, `←` means run it first and take what it gives.* So `e do-let:= x` names e, and `e do-let← x` names the result of running e. `←` may be typed `<-`.

**No name of a program is hidden.** Every new word is one of Lean's own reserved words (`do`, `if`, `else`, `then`, `unless`, `try`, `break`, `continue`), or has a sign that no Lean name can have (`-`, `:`, `[`). This matters: `run` alone stands 468
times in these files as a name (M). Two exceptions are the loop words `begin` and `again` (3 and 16 uses as words of these files, M); `' begin` names such a thing, as the tick does for every word.

## 3. The words

### 3.1 Blocks of actions

| Word | Stack, or what it reads | Lean | LeanForth |
| --- | --- | --- | --- |
| `do ... end do` | `( -- v )` | `do a; b` | `do a do-run b do-run end do` |
| `do-run` | `( e -- )` | `modifyMCtx f` as an action | `f modifyMCtx do-run` |
| `do-let:= x`, `do-let: x` | `( e "x" -- )`, `( T e "x" -- )` | `let x := e`, `let x : T := e` | `e do-let:= x`, `T e do-let: x` |
| `do-let← x`, `do-let←: x` | the same | `let x ← e`, `let x : T ← e` | `e do-let← x`, `T e do-let←: x` |
| `do-mut:=`, `do-mut:`, `do-mut←`, `do-mut←:` | the same | `let mut x := e` | `e do-mut:= x` |
| `do-to:= x`, `do-to← x` | `( e "x" -- )` | `x := e`, `x ← e` | `e do-to:= x` |
| `do-return` | `( e -- )` or `( -- )` | `return e`, `return` | `e do-return` |
| `do-have:= h`, `do-have: h` | as `do-let` | `have h : T := e` | `T e do-have: h` |
| `do-def f x T := v end f` | `( "name" -- )` | `let f (x : Nat) : T := v` | as `by-def` in a proof |
| `←_` | `( e -- v )` | `(← e)` | `e ←_` |
| `return_` | `( e -- v )` | `return e` where a value stands, outside a block | `var: x  x return_  fun` |

- In the place of x can stand `_`, `<< a b >>` or `tuple[ a b ]`, as behind `let:=` today.
- `do-mut` makes what Forth calls a VALUE, and `do-to` is Forth's `TO`. Lean allows it only for a variable made with `mut`, and inside its block.
- `←_` is no new idea: it is Lean's sign with a place for its value, as `x ‖_‖`. It also tells the truth about the order: `a ←_ b ←_ isDefEq` runs a, then b, then compares, and so does Lean.
- The action behind `do-let←` can be a block: `b if ... else ... then do-let← x` is `let x ← if b then ... else ...`. The word takes the value on the stack; where there is none, the block that ended just before it; where there is neither, it is an error.
- *A `do` that is an action by itself* (Lean allows it) is `do ... end do do-run`: a block is always a value, so nothing hangs on what comes next.

### 3.2 Choices, loops, errors

| Word | Stack, or what it reads | Lean | LeanForth |
| --- | --- | --- | --- |
| `if ... else ... then` | `( c -- )` | `if c then s else t`; `else` may be missing | `c if s else t then` |
| `else-if` | `( c -- )` | `else if d then` | `c if s  d else-if t  else u then` |
| `do-if: h` | `( c "h" -- )` | `if h : c then s` | `c do-if: h s then` |
| `unless ... then` | `( c -- )` | `unless c do s` | `c unless s then` |
| `if-let[ p ]`, `if-let←[ p ]`, `else-if-let[ p ]` | `( e -- )` | `if let some x := e then s` | `e if-let[ x some ] s then` |
| <code>do-let[ p &#124; s ]</code>, <code>do-let←[ p &#124; s ]</code>, `do-mut[ ]` | `( e -- )` | <code>let some x := e &#124; s</code> | <code>e do-let[ x some &#124; s ]</code> |
| `match-with`, then <code>&#124; p => s</code>, `end match` | `( v1 .. vn -- )` | <code>match x with &#124; p => s</code> | <code>x match-with &#124; p => s end match</code> |
| `for: x ... end for` | `( xs "x" -- )` | `for x in xs do s` | `xs for: x s end for` |
| `for:[ x y ]` | `( xs ys -- )` | `for x in xs, y in ys do s` | `xs ys for:[ x y ] s end for` |
| `membership: h` | `( xs "h" -- xs )` | `for h : x in xs do s` | `xs membership: h for: x s end for`, as `equation: h` stands behind a value today |
| `begin c while s repeat` | `while ( c -- )` | `while c do s` | the same words |
| `begin s again`, `begin s c until` | `until ( c -- )` | `repeat s`, `repeat s until c` | the same words |
| `break`, `continue` | `( -- )` | the same | the same |
| `try s catch: e t finally u end try` | `( "e" -- )` | `try s catch e => t finally u` | the same order |
| <code>match-expr[ e &#124; Eq a b => s ]</code>, `do-let-expr[ ]` | | `match_expr`, `let_expr` | names in a pattern of Lean's own order |

- A pattern is written as in the alternatives of today (`fun[`, `match[`): `x some` is `some x`. A name in it that is no constructor is a new variable.
- What stands behind `|` in `do-let[ ]` runs when e does not fit, and must leave the block (`do-return`, an error). In Lean's tree all actions behind such a `let` are parts of it; the reader need not know, because Lean's parser builds the tree, but the writer must lay them out as one flat list.
- `else-if` is a word of its own, since Lean has two trees: `if a .. else if b ..` is one choice of three, and `a if .. else b if .. then then` is a choice inside another.

### 3.3 Values

| Word | Stack, or what it reads | Lean | LeanForth |
| --- | --- | --- | --- |
| `"a b"`, `'c'` | `( -- v )` | the same | one token to the closing quote, blanks and all |
| `` `a.b ``, ``` ``a.b ``` | `( -- v )` | the same: a name as data | the same; the second one is checked by Lean to exist |
| `#[ ... ]` | `( -- v )` | `#[a, b]` | `#[ a b ]` |
| `nat_lit` | `( n -- v )` | `nat_lit 1` | `1 nat_lit` |
| `s!"..{_}.."`, `m!"..{_}.."` | `( v1 .. vn -- v )` | `s!"{x}_def"` | `x s!"{_}_def"` |
| `throwError ".."`, `logInfo ".."`, `trace[c] ".."`, `panic! ".."` | `( v1 .. vn "text" -- v )` | `throwError "no {x}"` | `x throwError "no {_}"` |
| `Q(_)`, `q(_)`, `q(_:_)` | `( T -- v )` | `Q($a ≤ $b)`, `q($p : $T)` | `$a $b ≤ Q(_)`, `$p $T q(_:_)` |
| `$x`, `e $(_)` | `( -- v )`, `( e -- v )` | the same, inside a quotation | as in `congr(_)` today |

- **A text with values** has a hole `{_}` for each, and they stand before it in the order of the holes. A programmer knows it from `printf`; `x throwError "no {_}"` is built as Forth's `flag ABORT" text"` is, with the text behind the word.
  Nothing is lost: inside such a text a `{` always begins a value in Lean, so `{_}` can be nothing else. In a plain string `{_}` stays the three characters.
- `throwError` with a message made elsewhere takes it from the stack: `msg throwError`. A text directly behind the word is always the word's own.

### 3.4 Quotations

A quotation is a piece of program text as a value, with places `$x` where values go in. Forth has the idea: `POSTPONE`, and Gforth's `]] ... [[`. **What stands in it are the same LeanForth words as outside**, so nothing new is to be learned:

| Word | Stack, or what it reads | Lean | LeanForth |
| --- | --- | --- | --- |
| `` `(_) `` | `( v -- q )` | `` `($a + $b) `` | `` $a $b + `(_) `` |
| `` `(tactic\| ... ) `` | steps, to `)` | `` `(tactic\| exact $h) `` | `` `(tactic\| $h by-exact ) `` |
| `` `(doElem\| ... ) ``, `` `(command\| ... ) `` | an action, a command, to `)` | | the same way |
| `$x:term`, `$xs,*`, `$xs*` | `( -- v )` | the same | one token |
| `` `[[ kind\| ... ]] `` | Lean's own order, to `]]` | `` `(tactic\| clear * - $hs:ident*) `` | `` `[[ tactic\| clear * - $hs:ident* ]] `` |

**The last row is a picture.** 451 commands have a quotation; in 131 of them everything inside has words (M). The others show the shape of a tactic or a sign that this very file has just defined, `clear * - $hs:ident*`, or repeat a part, `$[at $l]?`.
No word can exist for that before the file is read, and the shape *is* what the line is about. So it stands between `[[ ]]` as Lean writes it, the form that attributes and `recommended_spelling[[ ]]` have already. The names behind `$` in a picture are variables of
what follows, exactly as the operands in the pattern of `notation` are.

*Is that Lean text?* By the rule of 2026-12-28 for `notation`, names and signs in a pattern are arguments of the word, and a term in it is Lean text. A picture often has terms in it (`show $a from rfl`). It matters for the count: 306 commands. This is
question 2 for the owner; the figures on this page count pictures as translated, and give the other figure beside it.

### 3.5 Commands that define grammar

As for `notation`: between the command's name and `:=` stands Lean's pattern, token for token, a picture of the finished line. Behind `:=` stand Forth words, with the names of the pattern as variables. `end` and the command's name close it.

| Lean | LeanForth |
| --- | --- |
| `syntax (name := foo) "foo " ident : tactic` | `syntax (name := foo) "foo " ident : tactic end syntax` |
| `syntax rule := ident " ↔"? ident` | `syntax rule := ident " ↔"? ident end syntax` |
| `` macro "foo " x:term : tactic => `(tactic\| exact $x) `` | `` macro "foo " x:term : tactic := `(tactic\| $x by-exact ) end macro `` |
| `elab "foo " x:ident : tactic => do ...` | `elab "foo " x:ident : tactic := do ... end elab` |
| <code>macro_rules &#124; q => v</code> | <code>macro_rules &#124; q => v end macro_rules</code> |
| <code>elab_rules : tactic &#124; q => v</code> | <code>elab_rules : tactic &#124; q => v end elab_rules</code> |
| `simproc_decl foo (f _) := v` | `simproc_decl foo  _ f := v  end foo` |
| `declare_syntax_cat foo` | `declare_syntax_cat[[ foo ]]` |

#### What follows such a command is read by the new rule

This is the hard part, and it is solved for `notation` already, in the way Forth solves it: a defining word makes a word, and the next line can use it.

1. *The reader takes one command at a time.* It reads the words, hands the command to Lean, and Lean runs it before the next one is read. So at the next command Lean's grammar has the new rule, and the reader asks that grammar, not a list of ours.
2. *A new sign for a value* gets its word by the rule of today: the sign, `_` for each operand. *A new tactic* gets `by-NAME`, with values before it when its shape is one that has a word (alone, one term, one list), and else `by-NAME[[ ... ]]`, Lean's order.
3. *A new word of Lean's hides nothing in silence.* If its first sign is spelled like a word of LeanForth's, the LeanForth word stays, and the new one is written by its pattern or as Lean text.
4. *A new rule for an old sign* (`macro_rules` that makes `+` something else) changes what later lines mean without changing how they look. That cannot be prevented, in Lean neither. The report names it: `Can change what the words after it mean`, with the
   place, and the printed statement of each theorem is Lean's own reading without the file's notations. **Each word of this section and `initialize` must therefore call `act+` in the reader**, and `lean-tables.fs` compares Lean's tables before and after as today. A test for each is part of its slice.

How often it matters (M): 520 commands define grammar, in 208 of the 465 files. Of the commands behind them 103, in 22 files, use the new rule as a word of the text; 267 use it only inside a quotation, which is the picture of 3.4. (Rules made by `local` commands may be missing from these two counts.)

**So none of the 520 has to stay Lean text because of what it does to the lines behind it.** What stays, and why:

| Stays Lean text | Commands (M) |
| --- | ---: |
| `leading_parser`, `trailing_parser`: grammar written as a program that joins parsers; they are ordinary values, but each one is another little language | 17 |
| JSX and JSON written inside Lean, for pictures in an editor | 31 |
| single steps of tactics and about 30 rare kinds | 168 |

### 3.6 Other commands

| Lean | LeanForth |
| --- | --- |
| `initialize foo : T ← e` | `initialize foo T ← e do-run end foo` |
| `initialize a; b` | `initialize a do-run b do-run end initialize` |
| `register_option foo : Bool := { defValue := true }` | `register_option foo Bool := struct[ field defValue := true ] end foo` |
| `register_simp_attr foo`, `declare_config_elab f Config` | `register_simp_attr[[ foo ]]`, `declare_config_elab[[ f Config ]]`, names in Lean's order |
| `register_hint 950 abel` | `950 register_hint by-abel end register_hint` |
| `opaque foo : T` | `opaque foo T end foo` |
| `mutual ... end` | `mutual ... end mutual`, whole commands between |
| `def f := v` with functions behind `where` | `def f := v where def go ... := w end go end f` |
| `let rec go x := v; e` | `let-rec go var: x := v end go e in`; as an action `do-let-rec go ... end go` |

- `where` begins the fields of a structure when it stands in the place of `:=`, and local functions when a value stands before it: the reader knows which, for a declaration has its `:=` or has it not. The words inside are those of any `def`.
- *A local function takes nothing from the stack by itself*, like every name of the text: `go 1 $`. Its `def` stands behind its first use, so the reader could not know its number when it needs it.

## 4. Where a Forth word would mislead

| Forth has | Lean's meaning | Taken |
| --- | --- | --- |
| `DO ... LOOP`, a counted loop | `do` begins a list of actions; nothing is repeated | **Lean's `do`, always closed by `end do` or `end NAME`, never by `loop`.** The one word of this page that means something else in Forth: question 1 |
| `IF ... ELSE ... THEN` | the same, with a true or false instead of a number | `if ... else ... then` |
| `BEGIN ... WHILE ... REPEAT`, `AGAIN`, `UNTIL` | the same: the condition is computed again each time | the same words. `c while: ...` would look as if c were computed once |
| Gforth's `FOR ... NEXT`, counting down | walks through the members of a list, an array, a range | `for:` with a colon, since it reads a name, and `end for`; not `next` |
| `CASE x OF ... ENDOF ENDCASE`, equal numbers | takes a value apart and names its parts | not `case`: `match-with` and the bars of today |
| Gforth's `TRY ... IFERROR ... THEN ENDTRY`, with the error's number on the stack and the stack put back | the error has a name; a variable of `do-mut` that `try` had changed has its old value again in `catch:`, but what was written into the *state* stays (M, tried) | `try ... catch: e ... end try` |
| `TO x` changes a VALUE anywhere | only inside the block that made x | `do-to:= x` |
| locals `{: a b :}` take values from the stack, the last one on top | one name at a time, from one value | `do-let:= x`; no `{: :}` |
| `EXIT` | leaves the block with a value | `do-return`, Lean's word |
| `EXECUTE` | the action on the stack is run, and may change the state | `do-run`: `execute` could be a name in Lean |
| `AND` works on both sides | `&&` too, as soon as `(← x)` stands in it: `false && (← tick)` runs `tick` (M, tried). In postfix one sees it | `a b ←_ &&` |

## 5. Slices

By gain. The figures are the share of the 8,551 commands all of whose kinds have words then: a ceiling, not a promise (E, from section 1). Of the 5,148 commands whose kinds all have words today 108 (2.1 %) are Lean text all the same; the same loss on all of it gives the last column.
Lines are E. The slices before took up to twice their estimate ([LEANFORTH_TEXT.md](LEANFORTH_TEXT.md), section 8), so read the lines the same way.

| Slice | In it | From, to (ceiling) | Expected | Lines of Forth | Lines of tests |
| --- | --- | --- | ---: | ---: | ---: |
| **P1** values, and commands that are pictures | strings, names, `#[ ]`, `nat_lit`, `Q(_)`, `q(_)`; `syntax`, `declare_syntax_cat`, `register_...`, `declare_...`; `opaque` | 58.9 to 67.2 % | 67 % | 260 | 220 |
| **P2** `do` | section 3.1, `if ... else ... then`; `s!`, `m!`, `throwError`, `trace` | to 73.6 % | 73 % | 420 | 380 |
| **P3** choices, loops, errors | section 3.2 | to 81.0 % | 80 % | 380 | 400 |
| **P4** quotations, `macro`, `elab`, `simproc` | sections 3.4 and 3.5 | to 92.3 % | 91 % | 400 | 380 |
| **P5** `initialize`, local functions, `mutual` | section 3.6 | to 96.1 % | 95 % | 260 | 240 |

- **P1 comes first**: it is the cheapest, its words need no `do`, and it is useful in the mathematics too. P4 before P3 would give 81.2 % at the third step instead of 81.0 %; P3 goes first because nearly every `elab` holds a program, and because P4 waits for question 2.
- If pictures count as Lean text, the ceiling is 92.5 % and not 96.1 %.
- Files translated in full: 34 of 465 today, 317 at the ceiling (E).
- Each slice ends with a run of `convert` over the 465 files (about 3.7 processor hours for all three ways, M, or read and written back only) and with the real figure beside the estimate.
- The 108 commands with nothing missing are looked at in P1: they are faults of the converter or forms of known kinds, and each one repaired helps all slices.

**What is reused.** No parser and no table of our own is new.

| Exists | Used for |
| --- | --- |
| `bracket:` and `list-opened`, `list-closed` (`rows.fs`, `terms.fs`) | `#[ ]` |
| `kind-row`, `notation-value` (`notation.fs`) | `←_`, `Q(_)`, `q(_)`, `` `(_) ``, `return_`: a row each |
| `string-token?`, `next-token` (`read.fs`) | strings; a text with holes needs one new word that puts pieces in for `{_}` |
| `pattern-taken`, `sign-begun`, `sign-noted` (`notation.fs`) | the patterns of `syntax`, `macro`, `elab` |
| `tokens-given`, `arguments-to` (`notation.fs`, `command.fs`) | `register_...[[ ]]`, and the pictures `` `[[ ]] `` |
| `block-opened`, `steps-done`, `last-step` (`blocks.fs`, `steps.fs`) | the actions of a block, their layout and their closers |
| `arm`, `arm-assigned`, `arms-opened` (`arms.fs`), `patterns.fs` | `match-with`, `do-let[ p \| s ]`, `macro_rules`, `elab_rules` |
| `local-def`, `fact` (`steps.fs`) | `do-def`, `let-rec`, `where def` |
| `any-ended` (`arms.fs`) | `end do`, `end for`, `end try`, `end match`: it reads the next word already |
| `has-words`, `form-in`, `in-words-or-lean`, the layout of `words.fs` | the writer, a row for each kind |
| `act+`, `program` rows, `src/cli/lean-tables.fs` | the report on what can change later words |

New modules: `src/text/actions.fs` (read) and `src/text/action-words.fs` (written) for P2 and P3, `src/text/quoted.fs` for P4. State stays in the reader's record.

**Tests of each slice**: every word read and written with golden texts; each closer missing, doubled or of another block; a value too few and one left over at each `do-` word; `do-to:=` for a variable that is not `mut` (Lean's error, at our place); the wrong twins of section 6;
a hole too many and one too few in a text; new grammar used in the next command, in a section that has ended, and under a name of ours; `macro_rules` that turn `+` around, named in the report. Planted faults: `:=` written for `←`, `else-if` as a nested `if`, `do-let` for `do-to`, the order of holes turned round, `act+` left out.

## 6. Reading it back

**Why no text has two readings.**

- *Where an action ends*: at its `do-` word or at the closer of its block. A value that is left when the next opener, closer or `|` comes is an error ("this value is left over").
- *`if`, `match-with`, `unless`, `for:`, `try` stand only where an action can*: in a block, with nothing but their own values above the block's floor. As values Lean has other words: `c a b if_then_else_`, `match[ ]`. That is also why `if h : c` is `do-if: h` here: `if: h` begins the value `p if: h a b then-else`, and the two cannot be told apart at that word.
- *Each closer names its opener.* `end for` where an `if` is open is an error at that place. `then` closes `if`, `do-if:`, `if-let[` and `unless`; an `else` in an `unless` is refused.
- *The number of values*: as in every text, the arguments that `#check` shows; `MetaM` is not unfolded, or `getMainGoal` would take nine (M).
- *`do ... end NAME`* without `end do` is allowed only for the `do` directly behind the declaration's `:=`, the rule of `by`.
- *Lean's layout* means something in Lean: where an action begins. The reader writes each action on a line of its own, two columns further in for each block, and Lean's parser reads it; for every conversion the tree is compared with that of the file.

**What a wrong text can do.** A program is no theorem, so the kernel cannot see that it does something other than its Lean twin. Conversion compares the trees, so there it cannot happen. In a text written by hand two slips are easy, and Lean accepts neither in general: `do-let:=` for `do-let←`
gives the action and not its result, almost always a type error; `do-let:= x` for `do-to:= x` makes a second x, which can go unnoticed, in Lean just as well. A program that a later proof or notation runs is covered by point 4 of section 3.5.

### Seven real pieces of Mathlib

**How they were checked.** The LeanForth texts were written by hand. A throwaway reader of 148 lines of Python, not part of the product, read them by the rules above, with the numbers of arguments that pinned Lean gives for the names, and wrote Lean text with a pair of parentheses around every operand. Pinned Lean 4.35.0
parsed that text and Mathlib's own file, and the two trees were compared node for node. **All eight commands of the seven pieces have Mathlib's tree.** Left out of the comparison: places, comments and attributes, parentheses, `=>` or `↦`, and `;` or a new line behind a `let`.
Three planted slips were found, each at its place: `n₁` for `n₂`; a missing `←_`; `do-let:=` for `do-to:=`. This says that the words are enough and unambiguous *for these pieces*, not that a reader exists.

**1.** `getVarsToClear` is in section 2.

**2. `runAndFailIfNoProgress`** (`Mathlib/Tactic/FailIfNoProgress.lean`): runs steps on a goal and fails if they changed nothing.

```lean
def runAndFailIfNoProgress (goal : MVarId) (tacs : TacticM Unit) : TacticM (List MVarId) := do
  let l ← run goal tacs
  try
    let [newGoal] := l | failure
    goal.withContext do
      -- Check that the local contexts are compatible
      let ctxDecls := (← goal.getDecl).lctx.decls.toList
      let newCtxDecls := (← newGoal.getDecl).lctx.decls.toList
      guard <|← withNewMCtxDepth <| withReducible <| lctxIsDefEq ctxDecls newCtxDecls
      -- They are compatible, so now we can check that the goals are equivalent
      guard <|← withNewMCtxDepth <| withReducible <| isDefEq (← newGoal.getType) (← goal.getType)
  catch _ =>
    return l
  throwError "no progress made on\n{goal}"
```

```text
def runAndFailIfNoProgress
  MVarId explicit: goal
  Unit TacticM explicit: tacs
  MVarId List TacticM
:= do
  goal tacs run do-let← l
  try
    l do-let[ [ newGoal ] | failure do-run ]
    goal.withContext
      do
        \ Check that the local contexts are compatible
        goal.getDecl ←_ .lctx.decls.toList do-let:= ctxDecls
        newGoal.getDecl ←_ .lctx.decls.toList do-let:= newCtxDecls
        ctxDecls newCtxDecls lctxIsDefEq ' withReducible <| ' withNewMCtxDepth <| ←_
        ' guard <| do-run
        \ They are compatible, so now we can check that the goals are equivalent
        newGoal.getType ←_ goal.getType ←_ isDefEq ' withReducible <|
        ' withNewMCtxDepth <| ←_ ' guard <| do-run
      end do $ do-run
  catch: _
    l do-return
  end try
  goal throwError "no progress made on\n{_}" do-run
end runAndFailIfNoProgress
```

Each part of Lean's tree, by hand:

| Lean | In the text |
| --- | --- |
| the name, two variables with their types, the type of the result | lines 1 to 4 |
| `do`, three actions: `let ←`, `try`, `throwError` | `do-let← l`; `try ... end try`; the last `do-run`. The first `do` closes with `end runAndFailIfNoProgress` |
| `run goal tacs`: a name and two arguments | `goal tacs run` |
| <code>let [newGoal] := l &#124; failure</code>: pattern, value, the other way | <code>l do-let[ [ newGoal ] &#124; failure do-run ]</code> |
| `goal.withContext do`: a function and one argument, a block of four actions | `goal.withContext do ... end do $`, and `do-run` for the whole |
| twice `(← g.getDecl).lctx.decls.toList` | `g.getDecl ←_ .lctx.decls.toList` |
| twice `guard <\|← a <\| b <\| c`: three `<\|`, the first with `←` behind it | three `<\|`, `←_` before the last; the names behind ticks, since `<\|` applies them |
| `isDefEq (← ..) (← ..)`: two arguments, each run first | `newGoal.getType ←_ goal.getType ←_ isDefEq` |
| `catch _ =>`, `return l` | `catch: _`, `l do-return` |
| the text with one value | `goal throwError "...{_}"` |

**3. The tactic `swap_var`** (`Mathlib/Tactic/SwapVar.lean`), a whole command that defines grammar and holds its program.

```lean
elab "swap_var " swapRules:(colGt swapRule),+ : tactic => do
  let mvarId ← getMainGoal
  let mdecl ← mvarId.getDecl
  let localInstances := mdecl.localInstances
  let lctx ← swapRules.getElems.foldlM (init := mdecl.lctx) fun lctx swapRule ↦ do
    withLCtx lctx localInstances do
      let `(swapRule| $n₁:ident $[↔]? $n₂:ident) := swapRule
        | Elab.throwUnsupportedSyntax
      let n₁ := n₁.getId
      let n₂ := n₂.getId
      let fvarId₁ := (← getLocalDeclFromUserName n₁).fvarId
      let fvarId₂ := (← getLocalDeclFromUserName n₂).fvarId
      return lctx.setUserName fvarId₁ n₂ |>.setUserName fvarId₂ n₁
  let mdecl := { mdecl with lctx := lctx }
  modifyMCtx fun mctx ↦ { mctx with decls := mctx.decls.insert mvarId mdecl }
```

```text
elab "swap_var " swapRules:(colGt swapRule),+ : tactic := do
  getMainGoal do-let← mvarId
  mvarId.getDecl do-let← mdecl
  mdecl.localInstances do-let:= localInstances
  swapRules.getElems.foldlM
    mdecl.lctx named: init $
    var:[ lctx swapRule ]
      do
        lctx localInstances
          do
            swapRule do-let[ `[[ swapRule| $n₁:ident $[↔]? $n₂:ident ]]
              | Elab.throwUnsupportedSyntax do-run ]
            n₁.getId do-let:= n₁
            n₂.getId do-let:= n₂
            n₁ getLocalDeclFromUserName ←_ .fvarId do-let:= fvarId₁
            n₂ getLocalDeclFromUserName ←_ .fvarId do-let:= fvarId₂
            lctx.setUserName fvarId₁ $ n₂ $ |>.setUserName[ fvarId₂ n₁ ] do-return
          end do
        withLCtx do-run
      end do
    fun $
  do-let← lctx
  struct[ mdecl field lctx := lctx ] do-let:= mdecl
  var: mctx struct[ mctx field decls := mctx.decls.insert mvarId $ mdecl $ ] fun
  modifyMCtx do-run
end elab
```

By hand: the pattern stands token for token; seven actions outside (four `let`, of them three with `←`, a `let` with a structure, one plain) and seven inside the inner `do` (the `let` with another way, two names, two with `(← )`, `return`); `foldlM` has its named argument and the function; `withLCtx` its three; both structures their source and one field.

**4. `allNamesByModule`** (`Mathlib/Lean/Name.lean`): `if`, `match`, and a function that is a program.

```lean
def allNamesByModule (p : Name → Bool) : CoreM (Std.HashMap Name (Array Name)) := do
  (← getEnv).constants.foldM (init := ∅) fun names n _ => do
    if p n && !(← isBlackListed n) then
      let some m ← findModuleOf? n | return names
      -- TODO use `modify` and/or `alter` when available
      match names[m]? with
      | some others => return names.insert m (others.push n)
      | none => return names.insert m #[n]
    else
      return names
```

```text
def allNamesByModule
  Name Bool → explicit: p
  Name Name Array Std.HashMap CoreM
:= do
  getEnv ←_ .constants.foldM ∅ named: init $
    var:[ names n _ ]
      do
        p n $ n isBlackListed ←_ !_ && if
          n findModuleOf? do-let←[ m some | names do-return ]
          \ TODO use `modify` and/or `alter` when available
          names m _[_]? match-with
          | others some => names.insert m $ others.push n $ $ do-return
          | none => names.insert m $ #[ n ] $ do-return
          end match
        else
          names do-return
        then
      end do
    fun $ do-run
end allNamesByModule
```

By hand: one action outside, a function applied to a named argument and a `fun` of three variables; in it one `if` with both ways; in its first way the `let` with another way and a `match` of one value with two alternatives, one `return` in each.

**5. A program with a function of its own** (`mkFreshLevelName`, `Mathlib/Tactic/TypeStar.lean`).

```lean
partial def mkFreshLevelName (usedLevelNames : List Name) (namePrefix : Name := `u) : Name :=
  go 1
where
  go n : Name :=
    let u := namePrefix.appendIndexAfter n
    if usedLevelNames.contains u then go (n+1) else u
```

```text
partial def mkFreshLevelName
  Name List explicit: usedLevelNames
  Name `u default: namePrefix
  Name
:= go 1 $
where
  def go
    var: n
    Name
  :=
    namePrefix.appendIndexAfter n $ let:= u
    usedLevelNames.contains u $ go n 1 + $ u if_then_else_ in
  end go
end mkFreshLevelName
```

**6. A macro** (`Mathlib/Tactic/ExistsI.lean`) **and 7. a tactic by its shape** (`Mathlib/Tactic/ClearExcept.lean`).

```lean
macro "existsi " es:term,+ : tactic =>
  `(tactic| refine ⟨$es,*, ?_⟩)

syntax (name := clearExceptTactic) "clear " "*" " -" (ppSpace colGt ident)* : tactic

elab_rules : tactic
  | `(tactic| clear * - $hs:ident*) => do
    let fvarIds ← getFVarIds hs
    liftMetaTactic1 fun goal ↦ clearExcept fvarIds goal
```

```text
macro "existsi " es:term,+ : tactic :=
  `(tactic| << $es,* ?_ >> by-refine )
end macro

syntax (name := clearExceptTactic) "clear " "*" " -" (ppSpace colGt ident)* : tactic
end syntax

elab_rules : tactic
| `[[ tactic| clear * - $hs:ident* ]] =>
  do
    hs getFVarIds do-let← fvarIds
    var: goal fvarIds goal clearExcept fun liftMetaTactic1 do-run
  end do
end elab_rules
```

## 7. How it was measured

Read only: the 490 texts of `.claude/work/sections/all` (code 431001c70, 62fac052a, 4252c2171) and the summaries there. Pinned Lean parsed Mathlib's files over their finished modules, no proof run, the first 142 files one by one and the others up to 25 to one import; so each command has Lean's own tree, with the place of each node. The text between `lean[` and `]lean` was looked up in the file, which gives the nodes that are Lean text.

- *Check of the matching*: for the 490 files it finds 2,194 mixed commands and 1,336 still Lean; the converter's reports say 2,202 and 1,340. Twelve commands in ten files are missing, probably where the same short text stands in two commands. (`Mathlib/Util/Notation3.lean` and `Mathlib/Tactic/Simps/Basic.lean` define signs that their finished module has already, so Lean's parser reports errors in them; a few of their commands may be counted under a wrong kind.)
- *A kind has words* when a command that is translated today contains it. That is generous (a kind can have words in one place and none in another) and is why the expected figure is below the ceiling.
- *The mathematics* is a sample of files, and the texts are older than branch `tr-spell`; the programs' texts are older too. The spellings of that branch concern programs hardly at all.
- *Not measured*: how many commands fail for the layout of nested blocks. Section 6 tried seven pieces.

The scripts, the lists and the examples are in `.claude/work/text/programs-tools/` of the main checkout (not in git).

## 8. Open

- The words of `match_expr` and `let_expr` (24 commands) and of `catch` with alternatives are named here and not worked out.
- `Q( )` holds terms with `$x`; whether each notation inside is found by its pattern there as outside was not tried.
- Whether `initialize` in a text gets the same made-up constant names as in Lean: LEANFORTH_TEXT.md, section 5, says that `notation` and `initialize` hold such numbers. The comparison may need its class widened, which is the owner's to grant.
- The place of a `panic!` and of `q(sorry)` differs in a text (classes `placed`); more translated programs means more of them.
