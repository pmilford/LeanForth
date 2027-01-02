# Programs in LeanForth text: `do` blocks, quotations, commands that define grammar (design, 2026-12-30)

Status: designed, reviewed once ([answers](#9-answers-to-the-design-review)), spellings approved by the owner on 2026-12-30 ([his answers](#10-the-owners-answers-2026-12-30)), branch A built and reviewed, in batch 7, approved by the owner on 2026-12-31 ([what it does](#11-what-branch-a-built-2026-12-30)), branch B built, reviewed twice, its findings answered, its words approved by the owner on 2026-12-31 ([OWNER_DECISIONS](../project/OWNER_DECISIONS.md#batch-eight-words-for-programs-seeds-of-our-own-memory-for-the-loading-threads-2026-12-31)), on `main` with batch 8, the same day ([what it does](#12-what-branch-b-built-2026-12-30)). It details slice T7 of [LEANFORTH_TEXT.md](LEANFORTH_TEXT.md), whose rules all hold here:
values stand before the word that takes them, a word may read the next name, structure words are closed, and a sign of Lean's or Mathlib's is its own word with `_` for each value.
Numbers are marked M (measured, [section 7](#7-how-it-was-measured)), R (read in Lean's source), T (a text search, so only a size) or E (estimated).

**In short.** In `Mathlib/Tactic`, `Lean`, `Util`, `Testing` and `Deprecated` 58.9 % of the commands are translated (5,040 of 8,551, M). With the words below **about 90 %** would be all in words (E; the count of syntax kinds gives at most 91.6 %, M).
**Beside them** about 3 % would be in words but for a *picture*, a few tokens in Lean's order that show the shape of a tactic; they are counted by themselves and never as translated. The rest, 6 to 7 %, keeps Lean text.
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
| `mutual` | 4 | 23 | left until asked for |
| `match_expr`, `let_expr` | 1 | 24 | stays Lean text |
| `simproc` | 8 | 12 | 3.5 |
| `while`, `repeat` | 0 | 13 | 3.2 |
| `opaque` | 2 | 0 | 3.6 |
| the small languages JSX and JSON inside Lean | 0 | 31 | stays Lean text |
| `leading_parser` | 1 | 16 | stays Lean text |
| single steps of tactics | 17 | 18 | not planned here |
| about 30 rare kinds (`declName%`, `unsafe`, `StateRefT`, `include_str`) | 39 | 94 | not planned here |
| nothing missing: all kinds have words, and the command stays Lean all the same | 108 | | repairs, [section 5](#5-slices) |

So a program is stopped by several things at once: plain actions of `do` stand in 2,141 of the 3,499 commands and are the only cause of 118. Building one kind brings little; the branches of section 5 join those that go together.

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
:= do[
  FVarId Array #[ ] do-mut: toClear
  getLCtx ←_ for: decl
    preserve.contains decl.fvarId $ decl.isAuxDecl || unless
      decl.type isClass? if-let←[ none ]
        toClear.push decl.fvarId $ do-to:= toClear
      then
    then
  end for
  toClear do-return
]do end getVarsToClear
```

**Four rules read all of it.**

1. *A program is a list of actions between `do[` and `]do`.* Nothing separates the actions: each one ends with its own word.
2. *An action that takes a value ends with a word in `do-`*, as a step of a proof ends with one in `by-`: `e do-run`, `e do-let← x`, `e do-return`. Where no such word stands, it is still a value being built. Three words in `do-` open something instead and have a closer: `do-block`, `do-if: h`, `do-def f`.
3. *A block opens with Lean's word and has its own closer*: `if` and `unless` have `then`, as in Forth; `for:`, `try`, `match-with` have `end for`, `end try`, `end match`.
4. *`:=` in a word means the value itself, `←` means run it first and take what it gives.* So `e do-let:= x` names e, and `e do-let← x` names the result of running e. `←` may be typed `<-`.

**Why not Lean's bare `do`.** Two values and `do` are a limit, a start and a counted loop to every Forth programmer, and programs need just that line: `lctx localInstances do ... end do withLCtx` (piece 3 below). Nothing is counted there, and the two values wait for the word behind the block.
The closer that says so may stand twenty lines further down. `do[ ... ]do` is made as `lean[ ... ]lean` is, keeps Lean's word, and no Lean name can hold the bracket. The words `do-run`, `do-let←` stay: a word with `do-` is no `DO`.

**No name of a program is hidden in silence.** Every new word is one of Lean's own reserved words (`if`, `else`, `then`, `unless`, `try`, `break`, `continue`), or has a sign that no Lean name can have (`-`, `:`, `[`), or ends in `_` as `if_then_else_` does. This matters: `run` alone stands 468
times in these files as a name (M). `return_` and `throwError_` could be names of Lean's; Mathlib has none (M), and like every such word they give way to the tick. The loop words `begin` and `again` stand 3 and 16 times as words of these files (M); `' begin` names such a thing.

## 3. The words

### 3.1 Blocks of actions

| Word | Stack, or what it reads | Lean | LeanForth |
| --- | --- | --- | --- |
| `do[ ... ]do` | `( -- v )` | `do a; b` as a value, a `do` of its own | `do[ a do-run b do-run ]do` |
| `do-block ... end do-block` | an action | `do a; b` where an action stands | `do-block a do-run b do-run end do-block` |
| `do-run` | `( e -- )` | `modifyMCtx f` as an action | `f modifyMCtx do-run` |
| `do-let:= x`, `do-let: x` | `( e "x" -- )`, `( T e "x" -- )` | `let x := e`, `let x : T := e` | `e do-let:= x`, `T e do-let: x` |
| `do-let← x`, `do-let←: x` | the same | `let x ← e`, `let x : T ← e` | `e do-let← x`, `T e do-let←: x` |
| `do-mut:=`, `do-mut:`, `do-mut←`, `do-mut←:` | the same | `let mut x := e` | `e do-mut:= x` |
| `do-to:= x`, `do-to← x` | `( e "x" -- )` | `x := e`, `x ← e` | `e do-to:= x` |
| `do-result← x`, <code>do-result←[ p &#124; s ]</code> | `( "x" -- )`, right behind a closed block | `let x ← if c then a else b` | `c if a do-run else b do-run then do-result← x` |
| `do-return` | `( e -- )`, or `( -- )` with nothing before it | `return e`, `return` | `e do-return` |
| `do-have:= h`, `do-have: h` | as `do-let` | `have h : T := e` | `T e do-have: h` |
| `do-haveI': h` | `( T e "h" -- )`, `_` for no name | `haveI' : T := e` | `T e do-haveI': _` |
| `do-NAME` | `( -- )` | an action that a library defines and that is one word | `do-assumeInstancesCommute`, by the rule of `by-NAME` |
| `do-def f x T := v end f` | `( "name" -- )` | `let f (x : Nat) : T := v` | as `by-def` in a proof |
| `←_` | `( e -- v )` | `(← e)` | `e ←_` |
| `return_` | `( e -- v )` | `return e` where a value stands, outside a block | `var: x  x return_  fun` |

- In the place of x can stand `_`, `<< a b >>` or `tuple[ a b ]`, as behind `let:=` today.
- `do-mut` makes what Forth calls a VALUE, and `do-to` is Forth's `TO`. Lean allows it only for a variable made with `mut`, and inside its block.
- `←_` is no new idea: it is Lean's sign with a place for its value, as `x ‖_‖`. It also tells the truth about the order: `a ←_ b ←_ isDefEq` runs a, then b, then compares, and so does Lean.
- *`do-return` leaves the nearest `do[`. `if`, `for:`, `try`, `match-with` and `do-block` are no such border.* Lean has two kinds of inner `do`, told apart by a pair of parentheses or by the place, and `return` means another thing in each. So there are two words. Both were tried in pinned Lean (M):

  | Lean | LeanForth | Gives |
  | --- | --- | ---: |
  | `let x ← do return 1`, then `return x + 10` | `do-block 1 do-return end do-block do-result← x` ... | 1: the whole function is left |
  | `let x ← (do return 1)`, then `return x + 10` | `do[ 1 do-return ]do do-let← x` ... | 11: only the inner block is left |

  103 commands with a Lean part have such a `do-block` (M), most of them behind a bar of `match`. `]do do-run` for it is another tree, and the comparison finds it (M).
- *A word that names a value never reaches back past a finished action.* `do-let←` with no value before it is an error. Where Lean gives a name to what an `if`, a `match`, a `try` or a `do-block` gives, the word is `do-result←`, and it stands directly behind that block's closer.
  Lean's files have 204 such places, 152 with a plain name and 52 with a pattern, none with a type and none that assigns again (M): the two forms in the table are enough.
- *Parentheses.* `←_` writes the pair that Lean needs and none where Lean needs none: `x ←_ if` is `if ← x then`. Of the 3,613 places in the five folders 73 have a pair that is not needed, `if (← x) then` (M). There the text says `x ←_ parens if`, with the `parens` of today.
- `<-` before a value makes `← a` today outside a list, where it means nothing. It is refused there when `←_` comes.

### 3.2 Choices, loops, errors

| Word | Stack, or what it reads | Lean | LeanForth |
| --- | --- | --- | --- |
| `if ... else ... then` | `( c -- )` | `if c then s else t`; `else` may be missing | `c if s else t then` |
| `else c else-if` | `( c -- )` | `else if c then` | `c if s else d else-if t else u then` |
| `do-if: h`, `else c else-if: h` | `( c "h" -- )` | `if h : c then s` | `c do-if: h s then` |
| `unless ... then` | `( c -- )` | `unless c do s` | `c unless s then` |
| `if-let[ p ]`, `if-let←[ p ]`; `else e else-if-let[ p ]` and `else-if-let←[ p ]` | `( e -- )` | `if let some x := e then s` | `e if-let[ x some ] s then` |
| <code>do-let[ p &#124; s ]</code>, <code>do-let←[ p &#124; s ]</code> | `( e -- )` | <code>let some x := e &#124; s</code> | <code>e do-let[ x some &#124; s ]</code> |
| `match-with`, then <code>&#124; p => s</code>, `end match` | `( v1 .. vn -- )` | <code>match x with &#124; p => s</code> | <code>x match-with &#124; p => s end match</code> |
| `for: x ... end for` | `( xs "x" -- )` | `for x in xs do s` | `xs for: x s end for` |
| `for: tuple[ k v ]` | | `for (k, v) in m do s` | `m for: tuple[ k v ] s end for`: one list whose members are pairs |
| `for:[ x y ]` | `( xs ys -- )` | `for x in xs, y in ys do s` | `xs ys for:[ x y ] s end for`: two lists side by side |
| `membership: h` | `( xs "h" -- xs )` | `for h : x in xs do s` | `xs membership: h for: x s end for`, as `equation: h` stands behind a value today |
| `begin c while s repeat` | `while ( c -- )` | `while c do s` | the same words |
| `begin s again` | `( -- )` | `repeat s` | the same words |
| `break`, `continue` | `( -- )` | the same | the same |
| `try s catch: e t finally u end try` | `( "e" -- )` | `try s catch e => t finally u` | the same order |
| `do-dbg_trace ".."` | `( v1 .. vn "text" -- )` | `dbg_trace "..{x}"` | `x do-dbg_trace "..{_}"` |

- A pattern is written as in the alternatives of today (`fun[`, `match[`): `x some` is `some x`. A name in it that is no constructor is a new variable.
- What stands behind `|` in `do-let[ ]` runs when e does not fit, and must leave the block (`do-return`, an error). In Lean's tree all actions behind such a `let` are parts of it; the reader need not know, because Lean's parser builds the tree, but the writer must lay them out as one flat list.
- *`else` ends a branch, always; `else-if` says that the condition before it goes on with the same choice, and one `then` closes all.* So d is computed where it is run, behind `else`, when c was false. Lean has two trees, and so has the text: `a if .. else b else-if .. then` is one choice of three,
  `a if .. else b if .. then then` is a choice inside another. `else-if` directly behind `if ...` without `else`, or behind a finished action, is an error.
- Forth allows actions between `begin` and the condition; Lean has no twin of that, and the reader refuses it.
- A pattern `~q( $a + $b )` of the library Qq is written with its opener first, as the quotations of 3.4.

### 3.3 Values

| Word | Stack, or what it reads | Lean | LeanForth |
| --- | --- | --- | --- |
| `"a b"`, `'c'` | `( -- v )` | the same | one token to the closing quote, blanks and all |
| `` `a.b ``, ``` ``a.b ``` | `( -- v )` | the same: a name as data | the same; the second one is checked by Lean to exist |
| `#[ ... ]` | `( -- v )` | `#[a, b]` | `#[ a b ]` |
| `nat_lit` | `( n -- v )` | `nat_lit 1` | `1 nat_lit` |
| `s!"..{_}.."`, `m!"..{_}.."` | `( v1 .. vn -- v )` | `s!"{x}_def"` | `x s!"{_}_def"` |
| `throwError ".."`, `logInfo ".."`, `trace[c] ".."`, `panic! ".."` | `( v1 .. vn "text" -- v )` | `throwError "no {x}"` | `x throwError "no {_}"` |
| `throwErrorAt ".."` | `( r v1 .. vn "text" -- v )` | `throwErrorAt r "no {x}"` | `r x throwErrorAt "no {_}"` |
| `throwError_`, `logInfo_` | `( m -- v )` | `throwError m`, a message made elsewhere | `m throwError_` |
| `Q( T )`, `q( t )`, `q( t T : )` | `( -- v )`, to `)` | `Q($a ≤ $b)`, `q($t)`, `q($p : $T)` | `Q( $a $b ≤ )`, `q( $p $T : )` |
| `$x`, `e $(_)` | `( -- v )`, `( e -- v )` | the same, inside a quotation | as in `congr(_)` today |

- **A text with values** has a hole `{_}` for each, and they stand before it in the order of the holes, as with `printf`. Inside such a text a `{` begins a value in Lean unless `\` stands before it, so `{_}` is a hole and `\{_}` is a brace (M). In a plain string `{_}` stays the three characters.
- `throwError` always reads the text behind it and `throwError_` always takes a message from the stack, so no word has two stack effects by what follows it.
- A text may go on over several lines, as Lean's may. The reader of today ends every string at the line's end, and `' '`, a blank as a character (18 places, T), is a tick to it: both are repaired with the strings.

### 3.4 Quotations

A quotation is a piece of program text as a value, with places `$x` where values go in. Forth has the idea: `POSTPONE`, and Gforth's `]] ... [[`. **What stands in it are the same LeanForth words as outside**, so nothing new is to be learned. **The opening sign comes first**, as `]]` does: nothing between it and `)` is computed now.

| Word | Stack, or what it reads | Lean | LeanForth |
| --- | --- | --- | --- |
| `` `( ... ) `` | a value, to `)` | `` `($a + $b) `` | `` `( $a $b + ) `` |
| `` `(tactic\| ... ) `` | steps, to `)` | `` `(tactic\| exact $h) `` | `` `(tactic\| $h by-exact ) `` |
| `` `(doElem\| ... ) ``, `` `(command\| ... ) `` | an action, a command, to `)` | | the same way |
| `$x:term`, `$xs,*`, `$xs*` | `( -- v )` | the same | one token |
| `` `[[ kind\| ... ]] `` | Lean's own order, to `]]` | `` `(tactic\| clear * - $hs:ident*) `` | `` `[[ tactic\| clear * - $hs:ident* ]] `` |

- Between the opener and `)` *the reader hides the variables of the program*: `f` in `` `( 1 2 f ) `` is the library's f with its two arguments, also inside a function that has a variable f, as in Lean. Only `$f` is the program's.
- `$x` outside a quotation is an error. Today the reader takes it: `$a b +` becomes `$a + b` (M).
- *The same `$h` makes a variable or uses one.* Left of `=>` and in `do-let[ ]` it is new, everywhere else it must be there already. Lean does the same; [LF_TEXT.md](../user/LF_TEXT.md) must say it.

**The last row is a picture.** 451 commands have a quotation; in 131 of them everything inside has words (M). The others show the shape of a tactic or a sign that this very file has just defined, `clear * - $hs:ident*`, or repeat a part, `$[at $l]?`.
No word can exist for that before the file is read, and the shape *is* what the line is about. So it stands between `[[ ]]` as Lean writes it, the form that attributes and `recommended_spelling[[ ]]` have already. The names behind `$` in a picture are variables of
what follows, exactly as the operands in the pattern of `notation` are.

*Is that Lean text?* Yes, for the count. The rule of 2026-12-28 for `notation` lets signs, names and numbers of a pattern be arguments, and a picture often holds more: a term, a whole step. So every report has **four counts: in words; in words with a picture; mixed; still Lean**, and the second is never added to the first.
A picture that has a `$( ... )` with more than a name in it holds a program in Lean's order, and its command is mixed. At the end of the work that is 258 commands with a picture (3.0 %) and 50 more that are mixed (M). The pattern of `syntax`, `macro` and `elab` counts as that of `notation` does: in words.

### 3.5 Commands that define grammar

As for `notation`: between the command's name and `:=` stands Lean's pattern, token for token, a picture of the finished line. Behind `:=` stand Forth words, with the names of the pattern as variables. `end` and the command's name close it.

| Lean | LeanForth |
| --- | --- |
| `syntax (name := foo) "foo " ident : tactic` | `syntax (name := foo) "foo " ident : tactic end syntax` |
| `syntax rule := ident " ↔"? ident` | `syntax rule := ident " ↔"? ident end syntax`; a precedence is `syntax :65 ...`, as `infixl :50` |
| `` macro "foo " x:term : tactic => `(tactic\| exact $x) `` | `` macro "foo " x:term : tactic := `(tactic\| $x by-exact ) end macro `` |
| `elab "foo " x:ident : tactic => do ...` | `elab "foo " x:ident : tactic := do[ ... ]do end elab` |
| <code>macro_rules &#124; q => v</code> | <code>macro_rules &#124; q => v end macro_rules</code> |
| <code>elab_rules : tactic &#124; q => v</code> | <code>elab_rules : tactic &#124; q => v end elab_rules</code> |
| `simproc_decl foo (f _) := v` | `simproc_decl foo  _ f := v  end foo` |
| `declare_syntax_cat foo` | `declare_syntax_cat[[ foo ]]` |

#### What follows such a command is read by the new rule

This is the hard part, and it is solved for `notation` already, in the way Forth solves it: a defining word makes a word, and the next line can use it.

1. *The reader takes one command at a time.* It reads the words, hands the command to Lean, and Lean runs it before the next one is read. So at the next command Lean's grammar has the new rule, and the reader asks that grammar, not a list of ours.
2. *A new sign for a value* gets its word by the rule of today: the sign, `_` for each operand. *A new tactic* gets `by-NAME`, with values before it when its shape is one that has a word (alone, one term, one list), and else `by-NAME[[ ... ]]`, Lean's order. *A new command* gets `COMMAND[[ ... ]]` (76 commands of these files define one, T).
3. *A new word of Lean's hides nothing in silence.* If its first sign is spelled like a word of LeanForth's, the LeanForth word stays, and the new one is written by its pattern or as Lean text.
4. *A new rule for an old sign* (`macro_rules` that makes `+` something else) changes what later lines mean without changing how they look. That cannot be prevented, in Lean neither. The report names it: `Can change what the words after it mean`, with the
   place, and the printed statement of each theorem is Lean's own reading without the file's notations. **Each word of this section and `initialize` must therefore call `act+` in the reader**, and `lean-tables.fs` compares Lean's tables before and after as today. A test for each is part of its branch.

How often it matters (M): 520 commands define grammar, in 208 of the 465 files. Of the commands behind them 103, in 22 files, use the new rule as a word of the text; 267 use it only inside a quotation, which is the picture of 3.4. (Rules made by `local` commands may be missing from these two counts.)

**So none of the 520 has to stay Lean text because of what it does to the lines behind it. The lines that use it are mostly, not always, in words.** Three cases fail:

- *`open Foo in ...`*: Lean opens Foo inside the one command, and the reader asks its questions with the names that were open before it. 107 of the 3,499 commands have an `in` (M). The reader must add the names of that `open` to its question; this is part of the first branch.
- *`mutual ... end`*: it is one command, and the second name is unknown while the first is read. It is left until somebody needs it.
- *A new sign with a list, a part that may be missing, or a kind named by hand*: 253 of 477 commands of `syntax`, `macro` and `elab` have `(name := ...)` (T), and the word is looked up by the kind's name; a pattern with `term,*` or `ident` has no levels. The definition is in words and a *value* written with it stays Lean text. For steps and commands the `[[ ]]` forms above answer it.

A category that the file itself declares holds from the next command on; the reader then takes any name before the bar of `` `[[ kind| ``. What stays, and why:

| Stays Lean text | Commands (M) |
| --- | ---: |
| `leading_parser`, `trailing_parser`: grammar written as a program that joins parsers; they are ordinary values, but each one is another little language | 17 |
| JSX and JSON written inside Lean, for pictures in an editor | 31 |
| `match_expr` and `let_expr`: two more words with an order of their own | 25 |
| `mutual` (27), `let rec` as an action (19), `match (dependent := ...)` (23), `catch` with alternatives (2): until asked for | 71 |
| single steps of tactics and about 30 rare kinds | 168 |

(A command can stand in two rows.)

### 3.6 Other commands

| Lean | LeanForth |
| --- | --- |
| `initialize foo : T ← e` | `initialize foo T ← e do-run end foo` |
| `initialize a; b` | `initialize a do-run b do-run end initialize` |
| `register_option foo : Bool := { defValue := true }` | `register_option foo Bool := struct[ field defValue := true ] end foo` |
| `register_simp_attr foo`, `declare_config_elab f Config` | `register_simp_attr[[ foo ]]`, `declare_config_elab[[ f Config ]]`, names in Lean's order |
| `register_hint 950 abel`, and every other `register_...` | `register_hint[[ 950 abel ]]`: one general form, no word of its own for each |
| `opaque foo : T` | `opaque foo T end foo` |
| `def f := v` with functions behind `where` | `def f := v where-def go ... := w end go end f`; behind a program `]do where-def go ... end go end f` |
| `let rec go x := v; e` | `let-rec go var: x := v end go e in` |

- *`where-def` and not `where`*: `where` begins the fields of a structure today. And a plain `def` inside a command would look like the next command to the reader when it goes on after an error. The first `where-def` writes Lean's `where`.
- *A local function takes nothing from the stack by itself*, like every name of the text: `go 1 $`. Its `def` stands behind its first use, so the reader could not know its number when it needs it.

## 4. Where a Forth word would mislead

| Forth has | Lean's meaning | Taken |
| --- | --- | --- |
| `DO ... LOOP`, a counted loop | `do` begins a list of actions; nothing is repeated | **not `do`: `do[ ... ]do`** (section 2, question 1) |
| `IF ... ELSE ... THEN` | the same, with a true or false instead of a number | `if ... else ... then` |
| `BEGIN ... WHILE ... REPEAT`, `AGAIN` | the same: the condition is computed again each time | the same words; `UNTIL` is left out, 2 lines use it. `c while: ...` would look as if c were computed once |
| Gforth's `FOR ... NEXT`, counting down | walks through the members of a list, an array, a range | `for:` with a colon, since it reads a name, and `end for`; not `next` |
| `CASE x OF ... ENDOF ENDCASE`, equal numbers | takes a value apart and names its parts | not `case`: `match-with` and the bars of today |
| Gforth's `TRY ... IFERROR ... THEN ENDTRY`, with the error's number on the stack and the stack put back | the error has a name; a variable of `do-mut` that `try` had changed has its old value again in `catch:`, but what was written into the *state* stays (M, tried) | `try ... catch: e ... end try` |
| `TO x` changes a VALUE anywhere | only inside the block that made x | `do-to:= x` |
| locals `{: a b :}` take values from the stack, the last one on top | one name at a time, from one value | `do-let:= x`; no `{: :}` |
| `EXIT` leaves the word | leaves the nearest `do[` with a value, not always the function | `do-return`, Lean's word, and `do-block` for a block that is no border (3.1) |
| `ABORT" text"` throws only when a flag is true | `throwError` always throws | `throwError`, Lean's word |
| `EXECUTE` | the action on the stack is run, and may change the state | `do-run`: `execute` could be a name in Lean |
| `AND` works on both sides | `&&` too, as soon as `(← x)` stands in it: `false && (← tick)` runs `tick` (M, tried). In postfix one sees it | `a b ←_ &&` |

## 5. Slices

Three branches, one after the other: each costs a review, a done check and a full run, and a `do` without loops and choices would serve few programs. The count is the share of the 8,551 commands all of whose kinds have words then (M): at most that. Of the 5,148 commands whose kinds all have words today 108 (2.1 %) are Lean text all the same;
the same loss gives *expected* (E). Lines are E, from what this module has needed: 5,983 lines for 262 spellings, 23 for each in both directions, and 1.9 lines of tests for each line of source (M, by the review).

| Branch | In it | All in words, at most | Expected | With a picture, beside it | Lines of Forth | Lines of tests |
| --- | --- | --- | ---: | ---: | ---: | ---: |
| **A** the shared pieces, values, commands that are patterns | the pieces below; strings, names, `#[ ]`, `nat_lit`, `Q( )`, `q( )`; `syntax`, `declare_syntax_cat`, `register_...[[ ]]`; `opaque`; repairs | from 58.9 to 67.3 % | 67 % | 0.1 % | 500 to 700 | 900 to 1,300 |
| **B** programs | sections 3.1 and 3.2, texts with holes, `~q( )` | to 80.7 % | 80 % | 0.3 % | 1,000 to 1,500 | 1,900 to 2,900 |
| **C** quotations, `macro`, `elab`, `simproc`, `initialize`, local functions | sections 3.4 to 3.6 | to 91.6 % | about 90 % | 3.0 % | 700 to 1,200 | 1,300 to 2,300 |
| Together | | | | | 2,200 to 3,400 | 4,000 to 6,500 |

- **Built first in A**, because every later word leans on them:
  1. *Closers by what is open.* `bracket:` keeps the word that closes it, one more cell, and `]` and `end` run that of the newest. It replaces the chain of six words in `list-closed` and of three in `any-ended`, to which these branches would add about twelve. About 60 lines.
  2. *Rows beside their words.* `spelled`, `kind-row` and their tables go into a small file; the new modules bring their own rows, and `rows.fs` only loads.
  3. *The names of `open ... in`* in `ask.fs`; *a string inside brackets* in `pattern-taken`: `(" at " x)?` is refused today, and 74 of 477 commands have one (T); strings over several lines and `' '`.
- *The repairs*: 96 commands without a quotation have nothing missing and are Lean text all the same (M). They are faults of the converter or forms of known kinds, not in the figures above; all of them together would add 1.1 points.
- Before C the comparison of made-up constant names must be settled (section 8): `macro` and `elab` make them.
- Files all in words: 34 of 465 today, at most 216 at the end, and 306 if a picture may stand in them (M, from the same count).
- Each branch ends with a run of `convert` over the 465 files (about 3.7 processor hours for all three ways, M, or read and written back only) and with the four real counts beside the estimate.

**What is reused.** No parser and no table of our own is new.

| Exists | Used for |
| --- | --- |
| `bracket:` and `list-opened`, `list-closed` (`rows.fs`, `terms.fs`) | `#[ ]` |
| `taken-in` (`terms.fs`) as the model | `←_`, `return_`, the quotations, `Q( )`, `q( )`: *new words*, no rows, for `kind-row` needs the grammar's data and these are parsers built into Lean; `q( t )` and `q( t T : )` are one kind of node |
| `string-token?`, `next-token` (`read.fs`) | strings, after the repair of `string-end`; a text with holes needs one new word that puts pieces in for `{_}` |
| `pattern-taken`, `sign-begun`, `sign-noted` (`notation.fs`) | the patterns of `syntax`, `macro`, `elab`, after the repair above |
| `tokens-given`, `arguments-to` (`notation.fs`, `command.fs`) | `register_...[[ ]]`, and the pictures `` `[[ ]] `` |
| `block-opened`, `steps-done`, `last-step` (`blocks.fs`, `steps.fs`) | the actions of a block, their layout and their closers |
| `arm`, `arm-assigned`, `arms-opened` (`arms.fs`), `patterns.fs` | `match-with`, `do-let[ p \| s ]`, `macro_rules`, `elab_rules` |
| `local-def`, `fact` (`steps.fs`) | `do-def`, `let-rec`, `where-def` |
| `bracket:` with its closer (new, piece 1) | `]do`, `end do-block`, `end for`, `end try`, `end match`, `)` of a quotation |
| `has-words`, `form-in`, `in-words-or-lean`, the layout of `words.fs` | the writer, a row for each kind |
| `act+`, `program` rows, `src/cli/lean-tables.fs` | the report on what can change later words |

New modules: `src/text/actions.fs` (read) and `src/text/action-words.fs` (written) for B, `src/text/quoted.fs` for A (`Q( )`, `q( )`) and C. State stays in the reader's record.

**Tests of each branch**: every word read and written with golden texts; each closer missing, doubled or of another block; a value too few and one left over at each `do-` word; `do-to:=` for a variable that is not `mut` (Lean's error, at our place); the wrong twins of section 6;
a hole too many and one too few in a text; new grammar used in the next command, in a section that has ended, and under a name of ours; `macro_rules` that turn `+` around, named in the report; actions between `begin` and its condition; `<-` without a mark's place.

*Planted faults*: `:=` written for `←`; `do-let` for `do-to`; the order of holes turned round; `act+` left out; the operands of `<|`; `$x` outside a quotation; a variable of the program seen inside one; an inner `do` of the wrong kind; `else-if` before its condition; `do-result←` behind an action that is no block.

*In the same branch, not after it*: reader and `convert` in one commit for each word; a `.lean` and `.lf` pair in `tests/elab` with its constants compared with pinned Lean's (`elab_text.py`); `every-word.fs`; `LF_TEXT.md` (the words for programs on a page of their own) and `LANGUAGE_REFERENCE.md`; a row in `met.fs` and `lean-tables.fs` for each word that changes grammar.
So that the branches collide less, a faults file for each and the list `CONVERTED` read from the folder.

## 6. Reading it back

**Why no text has two readings.**

- *Where an action ends*: at its `do-` word or at the closer of its block. A value that is left when the next opener, closer or `|` comes is an error ("this value is left over").
- *`if`, `match-with`, `unless`, `for:`, `try` stand only where an action can*: in a block, with nothing but their own values above the block's floor. As values Lean has other words: `c a b if_then_else_`, `match[ ]`. That is also why `if h : c` is `do-if: h` here: `if: h` begins the value `p if: h a b then-else`, and the two cannot be told apart at that word.
- *Each closer names its opener.* `end for` where an `if` is open is an error at that place. `then` closes `if`, `do-if:`, `if-let[` and `unless`; an `else` in an `unless` is refused, and so is an `else-if` with no `else` and one condition directly before it.
- *The number of values*: as in every text, the arguments that `#check` shows; `MetaM` is not unfolded, or `getMainGoal` would take nine (M).
- *`do[` is always closed by `]do`*, also behind the `:=` of a declaration: `]do end NAME`. A `by` there is closed by `end NAME` alone, but a bracket that is never closed would have to be explained.
- *Lean's layout* means something in Lean: where an action begins. The reader writes each action on a line of its own, two columns further in for each block, and Lean's parser reads it; for every conversion the tree is compared with that of the file.

**What a wrong text can do.** A program is no theorem, so the kernel cannot see that it does something other than its Lean twin. Conversion compares the trees, so there it cannot happen. In a text written by hand three slips are easy, and Lean refuses most of them, not all: `do-let:=` for `do-let←`
gives the action and not its result, almost always a type error; `do[ ]do` for `do-block`, which changes what `do-return` leaves and is often a type error, but not always; `do-let:= x` for `do-to:= x` makes a second x, which can go unnoticed, in Lean just as well. A program that a later proof or notation runs is covered by point 4 of section 3.5.

### Nine real pieces of Mathlib

**How they were checked, and by which reader (M).** The texts were written by hand. They have 561 words. **332 of them were read by the real reader**, `src/text/rows.fs` of tr-spell 7819b88b4 under Gforth, in 109 calls: every header, name in a value, sign, bracket, `fun`, `let:=`, `struct[ ]`, `|>.f[ ]`, `if_then_else_`, list and step.
Lean's answers (how many values a name takes, how a sign binds) were given by a table made from pinned Lean 4.35.0 for these names, not asked by the reader itself. **The other 229 were read by a throwaway program, since no real reader knows them yet**: `do[ ]do`, the actions with the names they make and their closers, `←_`, `#[ ]`, texts, names as data, the openers of quotations, the frames of `elab`, `macro`, `syntax`, `where-def`;
28 of them are tokens of pictures and patterns, which it carried over as they stand. The two together wrote Lean text; pinned Lean parsed that and Mathlib's own file, and compared the trees node for node. **All ten commands of the nine pieces have Mathlib's tree.**

*Not compared*: places, comments, attributes, **parentheses**, `=>` or `↦`, `;` or a new line behind a `let`; of piece 9 the `open ... in` before it. So this does not show that `←_` puts its parentheses where Lean's file has them (3.1 has the count).
*Six planted slips were found*, each at its place: `n₁` for `n₂`; `←_` one word too late; `do-let:=` for `do-to:=`; the operands of `<|` turned round; `do[ ]do` for `do-block`; a nested `if-let←` for `else-if-let←`. It says that the words are enough and unambiguous *for these pieces*, not that a reader for the new ones exists.

*What was wrong before*: the first version of this page said the same of seven pieces, and it rested on the throwaway program alone, which took the operands of `<|` in the wrong order. So piece 2 was wrong in the text and right in the check. `a b <|` is `a <| b`: the function first.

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
:= do[
  goal tacs run do-let← l
  try
    l do-let[ [ newGoal ] | failure do-run ]
    goal.withContext
      do[
        \ Check that the local contexts are compatible
        goal.getDecl ←_ .lctx.decls.toList do-let:= ctxDecls
        newGoal.getDecl ←_ .lctx.decls.toList do-let:= newCtxDecls
        ' guard ' withNewMCtxDepth ' withReducible
          ctxDecls newCtxDecls lctxIsDefEq <| <| ←_ <| do-run
        \ They are compatible, so now we can check that the goals are equivalent
        ' guard ' withNewMCtxDepth ' withReducible
          newGoal.getType ←_ goal.getType ←_ isDefEq <| <| ←_ <| do-run
      ]do $ do-run
  catch: _
    l do-return
  end try
  goal throwError "no progress made on\n{_}" do-run
]do end runAndFailIfNoProgress
```

Each part of Lean's tree, by hand:

| Lean | In the text |
| --- | --- |
| the name, two variables with their types, the type of the result | lines 1 to 4 |
| `do`, three actions: `let ←`, `try`, `throwError` | `do-let← l`; `try ... end try`; the last `do-run`; around them `do[ ... ]do` |
| `run goal tacs`: a name and two arguments | `goal tacs run` |
| <code>let [newGoal] := l &#124; failure</code>: pattern, value, the other way | <code>l do-let[ [ newGoal ] &#124; failure do-run ]</code> |
| `goal.withContext do`: a function and one argument, a block of four actions | `goal.withContext do[ ... ]do $`, and `do-run` for the whole |
| twice `(← g.getDecl).lctx.decls.toList` | `g.getDecl ←_ .lctx.decls.toList` |
| twice `guard <\|← a <\| b <\| c`: three `<\|`, the first with `←` behind it | the three functions first, behind ticks, since `<\|` applies them; then their value and three `<\|`, with `←_` before the last |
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
elab "swap_var " swapRules:(colGt swapRule),+ : tactic := do[
  getMainGoal do-let← mvarId
  mvarId.getDecl do-let← mdecl
  mdecl.localInstances do-let:= localInstances
  swapRules.getElems.foldlM
    mdecl.lctx named: init $
    var:[ lctx swapRule ]
      do[
        lctx localInstances
          do[
            swapRule do-let[ `[[ swapRule| $n₁:ident $[↔]? $n₂:ident ]]
              | Elab.throwUnsupportedSyntax do-run ]
            n₁.getId do-let:= n₁
            n₂.getId do-let:= n₂
            n₁ getLocalDeclFromUserName ←_ .fvarId do-let:= fvarId₁
            n₂ getLocalDeclFromUserName ←_ .fvarId do-let:= fvarId₂
            lctx.setUserName fvarId₁ $ n₂ $ |>.setUserName[ fvarId₂ n₁ ] do-return
          ]do
        withLCtx do-run
      ]do
    fun $
  do-let← lctx
  struct[ mdecl field lctx := lctx ] do-let:= mdecl
  var: mctx struct[ mctx field decls := mctx.decls.insert mvarId $ mdecl $ ] fun
  modifyMCtx do-run
]do end elab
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
:= do[
  getEnv ←_ .constants.foldM ∅ named: init $
    var:[ names n _ ]
      do[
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
      ]do
    fun $ do-run
]do end allNamesByModule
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
where-def go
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
  do[
    hs getFVarIds do-let← fvarIds
    var: goal fvarIds goal clearExcept fun liftMetaTactic1 do-run
  ]do
end elab_rules
```

**8. A choice of three with patterns** (`stringMorOrEqM?`, `Mathlib/Tactic/Widget/StringDiagram.lean`).

```lean
def stringMorOrEqM? (e : Expr) : MetaM (Option Html) := do
  forallTelescopeReducing (← whnfR <| ← inferType e) fun xs a => do
    if let some html ← stringM? (mkAppN e xs) then
      return some html
    else if let some html ← stringEqM? a then
      return some html
    else
      return none
```

```text
def stringMorOrEqM?
  Expr explicit: e
  Html Option MetaM
:= do[
  ' whnfR e inferType ←_ <| ←_
  var:[ xs a ]
    do[
      e xs mkAppN stringM? if-let←[ html some ]
        html some do-return
      else a stringEqM? else-if-let←[ html some ]
        html some do-return
      else
        none do-return
      then
    ]do
  fun forallTelescopeReducing do-run
]do end stringMorOrEqM?
```

**9. A tactic with an inner `do`** (`Mathlib/Tactic/Change.lean`): a block that is no border, the result of a `match` with a name, an error at a place, a quotation in words and a picture.

```lean
elab_rules : tactic
| `(tactic|change?%$tk $[$sop:term]?) => withMainContext do
  let stx ← getRef
  let expr ← match sop with
    | none => getMainTarget
    | some sop => do
      let tgt ← getMainTarget
      let ex ← withRef sop <| elabTermEnsuringType sop (← inferType tgt)
      if !(← isDefEq ex tgt) then throwErrorAt sop "\
        The term{indentD ex}\n\
        is not defeq to the goal:{indentD tgt}"
      instantiateMVars ex
  let dstx ← delabToRefinableSyntax expr
  addSuggestion tk (← `(tactic| change $dstx)) (origSpan? := stx)
```

```text
elab_rules : tactic
| `[[ tactic|change?%$tk $[$sop:term]? ]] =>
  do[
    getRef do-let← stx
    sop match-with
    | none => getMainTarget do-run
    | sop some =>
      do-block
        getMainTarget do-let← tgt
        ' withRef sop $ sop tgt inferType ←_ elabTermEnsuringType <| do-let← ex
        ex tgt isDefEq ←_ !_ if
          sop ex indentD tgt indentD throwErrorAt "\
        The term{_}\n\
        is not defeq to the goal:{_}" do-run
        then
        ex instantiateMVars do-run
      end do-block
    end match do-result← expr
    expr delabToRefinableSyntax do-let← dstx
    tk `(tactic| $dstx by-change ) ←_ addSuggestion stx named: origSpan? $ do-run
  ]do withMainContext
end elab_rules
```

## 7. How it was measured

Read only: the 490 texts of `.claude/work/sections/all` (code 431001c70, 62fac052a, 4252c2171) and the summaries there. Pinned Lean parsed Mathlib's files over their finished modules, no proof run, the first 142 files one by one and the others up to 25 to one import; so each command has Lean's own tree, with the place of each node. The text between `lean[` and `]lean` was looked up in the file, which gives the nodes that are Lean text.

- *Check of the matching*: for the 490 files it finds 2,194 mixed commands and 1,336 still Lean; the converter's reports say 2,202 and 1,340. Twelve commands in ten files are missing, probably where the same short text stands in two commands. (`Mathlib/Util/Notation3.lean` and `Mathlib/Tactic/Simps/Basic.lean` define signs that their finished module has already, so Lean's parser reports errors in them; a few of their commands may be counted under a wrong kind.)
- *The four counts* (`counts4.py`): a command with a quotation is in words only if every kind inside it has words; a picture with `$( ... )` around more than one name makes it mixed. The kinds left out in 3.5 count as Lean text; `~q( )`, `throwErrorAt`, `dbg_trace`, `haveI'` and `assumeInstancesCommute`, which the first version counted without giving them a word, have one now.
- *A kind has words* when a command that is translated today contains it. That is generous (a kind can have words in one place and none in another) and is why the expected figure is below the ceiling.
- *The mathematics* is a sample of files, and the texts are older than branch `tr-spell`; the programs' texts are older too. The spellings of that branch concern programs hardly at all.
- *Not measured*: how many commands fail for the layout of nested blocks. Section 6 tried nine pieces.

The scripts, the lists and the examples are in `.claude/work/text/programs-tools/` of the main checkout (not in git).

## 8. Open

- `Q( )` holds terms with `$x`; whether each notation inside is found by its pattern there as outside was not tried.
- **To be settled before branch C**: whether `initialize`, `macro` and `elab` in a text get the same made-up constant names as in Lean: LEANFORTH_TEXT.md, section 5, says that `notation` and `initialize` hold such numbers. The comparison may need its class widened, which is the owner's to grant.
- The place of a `panic!` and of `q(sorry)` differs in a text (classes `placed`); more translated programs means more of them.

## 9. Answers to the design review

The review of 2026-12-30 (independent architect, AI; `.claude/work/text/REVIEW-programs-design.md` of the main checkout, not in git) found the first version not ready for the owner. Each point and what became of it:

| | Finding | Answer |
| --- | --- | --- |
| F1 | operands of `<\|` turned round; the check used its own rule | Corrected in piece 2. All pieces read again: every existing word by the real reader, the new ones by a throwaway program. Section 6 says which word was read by which, and what was wrong before |
| F2 | `do` after two values is a counted loop | `do[ ... ]do`. Unlike the review, `]do` also closes it behind `:=`: a bracket is never left open |
| F3 | two meanings of `do-return` in an inner `do` | `do[ ]do` is a border, `do-block ... end do-block` is none; the rule stands in 3.1, both tried in pinned Lean |
| F4 | quotations behind their text | Opener first: `` `( ... ) ``, `Q( ... )`, `q( ... )`, `~q( ... )`. The reader hides the program's variables inside, and `$x` outside is an error. `congr(_)` stays |
| F5 | `else-if` behind its condition | `c if s else d else-if t else u then`; the same for `else-if-let[ ]` |
| F6 | pictures counted as translated | Four counts everywhere. In words at most 91.6 %, about 90 % expected; pictures 3.0 % beside it; pictures with a program in them are mixed |
| F7 | `do-let←` reached back to a block | `do-result← x` and `do-result←[ p \| s ]`; 204 places (M), and no further form is needed. `do-let←` without a value is an error |
| F8 | "command by command" fails in three cases | Named in 3.5. `open ... in` is repaired in branch A, `mutual` waits, steps and commands get `[[ ]]`. The page says "mostly" |
| F9 | 205 commands counted without a word for them | Words given: `~q( )`, `throwErrorAt`, `do-dbg_trace`, `do-haveI':`, `do-NAME`. The kinds left out are taken out of the count |
| F10 | parentheses of `(← x)` | Counted in Lean's trees: 73 of 3,613 places have a pair that is not needed. They are written `x ←_ parens` |
| F11 | what is not reuse | The table in section 5 says so; the four repairs are in branch A |
| F12 | tests and slices | Three branches, the pieces first, the review's sizes, the missing work named |
| F13.1 | `ABORT"` | Out; only `printf` is named, and section 4 says how `ABORT"` differs |
| F13.2 | two stack effects | `throwError_`. `do-return` keeps both, since Lean's `return` has them; a value left before it can be nothing else |
| F13.3 | words in `do-` that open | Rule 2 names the three. `do-let-rec` is left out |
| F13.4 | pairs in `for` | `m for: tuple[ k v ]`; two lists are `for:[ x y ]` |
| F13.5, 6 | `<-` in a wrong place; actions before the condition of `while` | Refused, with a test each |
| F13.7 | `def` behind `where` | `where-def`; the form behind a program is in 3.6 |
| F13.8 | `950 register_hint` | `register_hint[[ 950 abel ]]`, one general form |
| | `$h` makes or uses a variable by its place | Said in 3.4, and to be said in LF_TEXT.md |

**Left out for good, and why.**

- JSX and JSON (31 commands): whole languages of their own, for pictures in an editor.
- `leading_parser` (17): grammar written as a program; Lean's text is its shortest form.
- `match_expr`, `let_expr` (25): two words with an order of their own for 20 more commands in words.
- `begin ... until`: 2 lines in all of these files.
- `do-mut[ ]`: a pattern whose parts may change; `do-mut:=` for each part says it more clearly.
- a word of its own for each `register_...`: one general form serves them all.
- a picture counted as translated: it is Lean text.

**Until somebody asks:** `mutual` (27 commands, 4 of them stopped by it alone, and the reader has one record for one command), `let rec` as an action (19), `match (dependent := ...)` (23 commands, 21 more in words), `catch` with alternatives (2).

## 10. The owner's answers (2026-12-30)

Asked with the page for the owner (`.claude/work/text/programs-for-owner.md` of the main checkout, not in git), five questions with a recommendation each; answered at about 10:00 with "yes to your open questions and merge",
which the coordinating agent, who asked, reads as a yes to all five as recommended:

1. `do[ ... ]do` for Lean's `do`.
2. A picture such as `` `[[ tactic| ... ]] `` may stay in Lean's order. It is counted by itself, never as translated: every report has four counts, in words, in words with a picture, mixed, still Lean.
3. `do-` before the words for actions.
4. Three pieces of work, one after the other: A, B and C of section 5.
5. The rest (section 9, "Left out for good" and "Until somebody asks") stays Lean text until something needs it.

Open findings of the review when branch A began, all of them work and none a question: F8 (names of `open ... in`), F11 (the patterns, strings and characters), F12 (the shared pieces), all three in branch A; F13.5 and F13.6 in branch B; made-up constant names, before branch C.

## 11. What branch A built (2026-12-30)

**Measured** (`convert` over the same 465 files, code 20732a08b; then the one file with numbers to the base 16 again, code 8472dfacd, and the one file whose count a later rule changed, a command with a value behind `=>`, code 7233f397d; of the other 463 only `Tactic/Ring/Common` was converted again with the last code, with the same counts): of 8,551 commands **5,979 (69.9 %) are translated**, 1,785 mixed, 787 still Lean; before 5,040 (58.9 %), 2,180 and 1,331. In words with a picture: 0. 54 files are translated in full, before 34. No file has fewer than before branch A. Section 5 said at most 67.3 %, and 1.1 points more with the repairs.

**Seventeen of the texts were run and compared with Mathlib's module files** (code 8472dfacd, `elab --no-kept --all --compare-all`; 827 commands, 617 translated, before 335): no declaration refused, no constant different. Eleven have status 0: `Tactic/Ring/Common`, `CrossRefAttribute`, `NormNum/Result`, `NormNum/BigOperators`, `NormNum/Pow`, `Determinant/Bird/Cert`, `ToExpr`,
`LinearCombination/Lemmas`, `Linter/TextBased/UnicodeLinter`, `Util/Notation3`, `Util/Qq`. Six have status 7, for constants whose own name holds a made-up number, the same count on both sides: `TacticAnalysis/Declarations` 21, `Attr/Register` 82, `Translate/Core` 8, `SetNotationForOrder` 1, `Linter/FlexibleLinter` 1, and `Util/CompileInductive` 124 (status 7 before too, for the place of a panic). **The other five had status 0 when these commands were Lean text**: that is the price of the words, until the question below is answered.

*The pieces.* `bracket:` keeps three cells, what `]`, `end NAME` and `)` do where that bracket is the newest open thing; `closes` fills one, and `closed-by` runs it. The chains of `...-ended?` words are gone. The rows of a word stand in its module (`spelled`, now in `read.fs`); `rows.fs` keeps the table for the rest.
The values are in `src/text/quoted.fs`, written by `term-words.fs`; the commands in `signs.fs`, written by `sign-words.fs`. The user's page is [LF_PROGRAMS.md](../user/LF_PROGRAMS.md).

*Other than designed:*

- *`$x` outside a quotation* is not refused by our reader: `congr(_)` and its like stand behind their value, so at `$x` it is not known what follows. Lean refuses it, at its place, and no text is accepted by it.
- *`COMMAND[[ ... ]]` is any command*, not a list of ours. It is translated when only names, numbers, texts, comments and the command's signs stand in it. One term or step of one word (`register_hint[[ 200 abel ]]`) makes it mixed, by the rule for attributes; with a longer one, or with a value behind `:=` or `=>` (`mutual ... end` holds whole declarations), `convert` does not write it, and the command stays Lean text. So branch A makes no pictures, and its fourth count is 0.
- *The names of `open A in`*: Lean is asked with A among the open namespaces. For `open A (b) in`, `open A hiding b in` and `open scoped A in` it is not: names of A take their values by `$` there. *Its signs* are asked for behind `open A in` and `open scoped A in`, for Lean's parser opens those two and no other command before an `in` (`withOpenFn` in `Lean/Parser/Extension.lean`; review P1).
- *Not in the design:* `x@p` as `_@_`, `StateRefT`, `delta%_`, `beta%_`, `decl_name%`, numbers as `0x1F`, and texts of several lines and names with blanks between `[[` and `]]`. They were the repairs with the most commands.

*Names that Lean makes up for constants* (section 8, asked before branch C) are met already: `register_option` and `register_simp_attr` define `initFn._@.M.N._hygCtx._hyg.K` with N made from the command's characters. The comparison calls them `only here` and `only in Lean's` (status 7), as it does for a text with `initialize`. 88 of the 465 texts have such a command. Whether a class of its own may count them as Lean's is the owner's to say; nothing is built or widened.

*A first proposal was too wide* (all constants that differ in N alone, one by one): the review showed two files with `initialize small ... mkRef 0` and `initialize large ... mkRef 9`, the two numbers exchanged, whose constants differ in nothing but N; which program belongs to `small` stands only in the attribute `init`, which the comparison does not read.
**The narrower class that is proposed**, for a LeanForth text only, counted and named apart ("equal but for a made-up number in its own name: n"):

1. One renaming for the whole file: each made-up number N of Lean's module goes with exactly one N of the text, and the other way round. It is used in names, types, values and quoted names alike.
2. Each constant is matched exactly once; where two could be the one, both are `different`.
3. All else is exactly equal under that renaming, the statements included.
4. The entries of the attribute `init` (`Lean.regularInitAttr`: a constant and the program that fills it) are equal under it too. Without this it is not for `initialize`.
5. Never for a constant whose name a person wrote, that is, one that has not Lean's made-up form.

*Approved by the owner on 2026-12-31* ([decision](../project/OWNER_DECISIONS.md#six-new-spellings-of-leanforth-text-and-a-class-of---compare-for-made-up-numbers-in-names-2026-12-31)); built on `tr-texts-9` in `src/bridge/renamed.fs` (which number goes with which), `inits.fs` (what `initialize` leaves) and `paired.fs` (the five conditions), for constants kept as Lean's objects and as lines. The six texts named above that had status 7 for such names alone have status 0 with it (`elab --all --compare-all`, 2026-12-31).
*After its trust review (2026-12-31):* inside one command Lean makes up further numbers for bound variables (a `match`, a `for`, a nested `←`); they too are paired one with one for the whole file, but in names of variables alone, so a number in a name that is data still has to be the same or a command's. And the list of condition 4 is compared for every LeanForth text: `@[init p]` and `@[init q]` exchanged are not Lean's, with or without a constant of this class.
What it cannot see: `implemented_by` and other attributes on a renamed constant, as for any constant; and the list of condition 4 is read from the environment by the process that ran the file's code, as the rest of that process's word (ADR 0025).

*Left as Lean text without a do block, a quotation or a match in it*, each seen in the texts: `termination_by structural x => x`, alternatives of an `inductive` with a comment of their own, `matches`, `include_str` with a joined name, `eval_prio default`, `#guard_msgs` in front of a command with a term, `simp? says`, `let f (x : T) := v`, patterns `{ a := b }` behind `let` and `fun`.

## 12. What branch B built (2026-12-30)

**Measured** (`convert` over the same 465 files, code c02aaf81f, and d899ceac5 for the 25 files where it can differ; every command held against Lean's reading of it): of 8,551 commands **7,219 (84.4 %) are translated**, 548 mixed, 784 still Lean; after branch A 5,979 (69.9 %), 1,785 and 787, before it 5,040 (58.9 %), 2,180 and 1,331. In words with a picture: 0. 106 files are translated in full, before 34. No file has fewer translated commands than before branch A. Before the comparison came in one more was translated: `#adaptation_note` in the file that defines it is Lean text now, for its form is not Lean's or a library's there.
Section 5 expected about 80 %. These figures and the runs below are from before the answers to the reviews (up to e7b019d25), which changed the converter too; they were not measured again.

**Twenty-nine of the texts were run and compared with Mathlib's module files** (code 022dc3956, and before the comparison be7c2f189, with the same result; `elab --no-kept --all --compare-all`; 1,339 commands, 1,149 translated): no declaration refused, no constant different. 22 have status 0. Seven have status 7, all for constants whose own name holds a made-up number, the same count on both sides (the question in section 11): `TacticAnalysis/Declarations` 21, `Attr/Register` 82, `CompileInductive` 124, `Translate/Core` 8, `SetNotationForOrder` 1, `FlexibleLinter` 1, `TextBased` 6).

*The pieces.* Read: `src/text/actions.fs` (the actions and their blocks) and `holes.fs` (texts with values in them). Written: `action-words.fs` and `hole-words.fs`. The words, with an example each: [LF_PROGRAMS.md](../user/LF_PROGRAMS.md). Section 5 estimated 1,000 to 1,500 lines; it is about 700 in these four files, for the blocks, the alternatives and the closers of branch A and before did the rest.

*Other than designed:*

- *`do-result←` takes a name or a pattern of names,* `do-result← tuple[ a b ]`. The form with a second way, <code>do-result←[ p &#124; s ]</code>, is not built: such an action is written as `do-lean[ ... ]lean`.
- *`logInfo ".."` has no word.* It is a function of the library, and its text with values is a value: `x m!"x is {_}" logInfo do-run`.
- *Not in the design* (approved by the owner on 2026-12-31 with the other words that his page had not shown): `matches[ ]`, `do-letI':`, `do-have:` without a name, `unreachable!`, `do-dbg_trace_`. A field of a value that is no name, `"x".length` (review P9), is `"x" .length`.
- *Every command is held against Lean's reading of it* here too ([LEANFORTH_TEXT.md](LEANFORTH_TEXT.md)): Lean's tree goes into words again and both are compared, and each form that these words stand for has its whole name in `src/text/own-kinds.fs`. Where they differ the command stays Lean text, and a text is refused.

*Left as Lean text*, by the count of the 1,514 parts between `lean[` and `]lean` that remain (one part can hold several):
a quotation in 727 (alone in 439); `macro`, `elab`, `simproc` or their rules in 389 (150); `initialize` in 184 (159); a term `if let` in 118 (72); `let rec` in 29 (20); `match_expr` or `let_expr` in 25 (18); none of these in 358 (a text search, so only a size).
The most of it is branch C.
