# LeanForth text: words for programs

A part of [LF_TEXT.md](LF_TEXT.md), the text that `bin/leanforth elab FILE.lf` reads and `bin/leanforth convert FILE.lean -o FILE.lf` writes. Lean is a programming language too: Mathlib's tactics are Lean programs, and a file
can define new notation. This page has the words for the *data* of such programs, for their *actions* (Lean's `do` blocks) and for the commands that define grammar. Quotations have a section of their own below.
`macro` and `elab` have no words yet: they stand between `lean[` and `]lean` ([the design](../design/LEANFORTH_PROGRAMS.md), branch C).

Every longer sample is from `tests/elab/convert/`: `programs`, `options` or `actions`, each as `.lean` and `.lf`, which `make test-elab-text` converts and runs. The one with `Q( )` and `q( )` is `typed`, which it runs where a built Mathlib is, for the two words are of its library Qq.

## Values

| Word | Stack | Meaning |
| --- | --- | --- |
| `"a  b"` | `( -- v )` | a text, one token up to its closing quote: blanks, `\"`, `\n` and new lines in it are kept as they stand |
| `'c'`, `' '`, `'\n'` | `( -- v )` | a character. (`' NAME` with a blank behind the tick is still the name, not applied) |
| `` `a.b ``, ``` ``Nat.add ``` | `( -- v )` | a name as data; with two ticks Lean looks the name up first |
| `#[ a b ]` | `( -- v )` | an array: Lean's `#[a, b]` |
| `0x1F600` | `( -- v )` | a number to the base 16, as Lean writes it |
| `nat_lit` | `( n -- v )` | the bare number, without Lean's `OfNat`: `3 nat_lit` is `nat_lit 3` |
| `_@_` | `( x p -- v )` | in a pattern: a name for all of it. `whole a _ :: _@_` is Lean's `whole@(a :: _)` |
| `StateRefT` | `( S M -- v )` | Lean's `StateRefT S M`, a type of actions that can change a value of type S; `S ' MetaM StateRefT Unit $` is `StateRefT S MetaM Unit` |
| `delta%_`, `beta%_` | `( v -- v )` | Mathlib's `delta% v` and `beta% v` |
| `decl_name%` | `( -- v )` | the name of the declaration it stands in, as data |
| `unreachable!` | `( -- v )` | a value for a place that is never reached; the program stops with a message if it is |
| `Q( T )`, `q( t )` | `( -- v )` | Mathlib's (Qq): an expression of type T, and the expression t, as data for a program |
| `q( t T : )` | `( -- v )` | Lean's `q(t : T)`. A pair of parentheses of its own, `q((t : T))`, is `q( t T : apart )` |

**Between `Q(` or `q(` and its `)` is another text.** The variables of the program around it are no names there, as in Lean; `$x` takes the value of one of them in. Behind the `)` they are names again.
**One limit:** what `$(_)` puts in is a part of the program again, and Lean knows the program's variables there. The reader does not: it meets `$(_)` only behind the value, and has read the names in it as the library's. With a function `dbl` in the library and a variable `dbl`, `q( mkNatLitQ 3 dbl $ $(_) )`
looks like the library's `dbl` and means the variable. Give the value a name of its own before the `q(`, and write `$x` inside.

```text
def next                                   def next (n : Q(Nat)) : Q(Nat) := q($n + 1)
  Q( Nat ) explicit: n
  Q( Nat )
:= q( $n 1 + )
end next
def two                                    def two : Q(Nat) := q(2 : Nat)
  Q( Nat )
:= q( 2 Nat : )
end two
def same                                   def same (n : Q(Nat)) : Q(Nat) := q(($n : Nat))
  Q( Nat ) explicit: n
  Q( Nat )
:= q( $n Nat : apart )
end same
```

`~q( p )` is a pattern of Mathlib's Qq, behind a bar of `match-with` or in `do-let[ ]`: `~q( $a $b + )` is Lean's `~q($a + $b)`.
`e matches[ p | q ]` says whether e has one of these forms: `n matches[ ' .anonymous ]` is Lean's `n matches .anonymous`. A name in p can not be used elsewhere.

## Texts with values in them

| Word | Stack | Lean | LeanForth |
| --- | --- | --- | --- |
| `s!"..{_}.."` | `( v1 .. vn -- v )` | `s!"{x}_def"` | `x s!"{_}_def"` |
| `m!"..{_}.."`, `f!"..{_}.."` | `( v1 .. vn -- v )` | a message, a text with line breaks to choose | the same way |
| `throwError ".."` | `( v1 .. vn "text" -- v )` | `throwError "no {x}"` | `x throwError "no {_}"` |
| `throwErrorAt ".."` | `( r v1 .. vn "text" -- v )` | `throwErrorAt r "no {x}"` | `r x throwErrorAt "no {_}"` |
| `throwError_`, `throwErrorAt_` | `( m -- v )`, `( r m -- v )` | `throwError m` | `m throwError_`, for a message that is a value |
| `panic! ".."`, `panic!_` | `( "text" -- v )`, `( v -- v )` | `panic! "bad"`, `panic! s!"bad {x}"` | `panic! "bad"`, `x s!"bad {_}" panic!_` |
| `do-trace[ c ] ".."`, `do-trace_[ c ]` | `( v1 .. vn "text" -- )`, `( m -- )` | `trace[c] "a {x}"`, `trace[c] m` | `x do-trace[ c ] "a {_}"`, `m do-trace_[ c ]` |
| `do-dbg_trace ".."`, `do-dbg_trace_` | the same | `dbg_trace "a {x}"` | `x do-dbg_trace "a {_}"` |

**A text with values has a hole `{_}` for each, and they stand before it in the order of the holes**, as with `printf`. A brace that is one is written `\{`; any other `{` is refused, for Lean would read a value there. In a plain text, `"{_}"`, and behind `panic!`, nothing is a hole.
A word without `_` always reads the text behind it, a word with `_` always takes a value from the stack.

## Quotations

A quotation is a piece of Lean's syntax as a value, which a program takes apart or puts together: Lean's `` `(...) ``. It stands in words where all of it has some, and else in Lean's own order, as a *picture*.

| Word | Stack | Meaning |
| --- | --- | --- |
| `` `( v ) `` | `( -- v )` | the term v as syntax: `` `( $e 1 + ) `` is `` `($e + 1) `` |
| `` `(tactic\| step .. ) `` | `( -- v )` | one step or several: `` `(tactic\| by-simp $s by-exact ) `` is `` `(tactic\| simp; exact $s) `` |
| `` `[[ text ]] `` | `( -- v )` | a picture: what stands between `[[` and `]]` is Lean's text of the quotation, blanks and lines as they are. `` `[[ tactic\| abel ! ]] `` is `` `(tactic\| abel !) `` |
| `$x`, `$x:term` | `( -- v )` | the syntax that the variable x of the program holds, with its category or without |
| `$xs*`, `$xs,*` | `( -- v )` | a row of them: `` `( foo $xs* $ ) ``, `` `( << $xs,* a >> ) `` |
| `$(_)` | `( v -- v )` | the syntax that the program v gives |

**Between the two signs is another text**, as in `q( )`: a variable of the program is no name there and `$x` takes its value in. **As a pattern**, behind `|` in a `match`, a quotation names what stands behind each `$`, in a picture
too: `` | `[[ tactic| bar! $[$xs]* ]] => .. `` has `xs` in its value. Any name can stand there, also one that the library has (`$zero`).

**What a picture counts as.** It shows the shape of a tactic or a sign that has no words, often one that this very file has just defined. Its command is counted by itself, *with a picture*, and never as translated. One with a
program in it, `$(f x)`, makes the command *mixed*, for there Lean text says what is done.

**`convert` takes words only if they give the same syntax sign by sign**, for Lean keeps a quotation as data. `` `(fun x ↦ x) `` stays a picture, since the words give `=>`; so does `(simp; rfl)` in parentheses, whose `;` they would give as a new line.

```text
def four                                          def four (x : Ident) : MacroM (TSyntax `tactic) :=
  Ident explicit: x                                 `(tactic| bar! $x y)
  `tactic TSyntax MacroM
:= `[[ tactic| bar! $x y ]]
end four
match[ stx                                        match stx with
  | `( $succ foo!_ ) => `( $succ succ + )         | `(foo! $succ) => `($succ + succ)
  | `( $a:ident $_ + ) => `( $a )                 | `($a:ident + $_) => `($a)
  | _ => `( 0 )                                   | _ => `(0)
]
```

## Actions

`do[ ... ]do` is a value: a program. Between the two stand actions. **An action that takes a value ends with a word `do-NAME`**, and that word stands behind the value, as everywhere in LeanForth. A value that no such word takes is an error.

| Word | Stack, or what it reads | Lean | LeanForth |
| --- | --- | --- | --- |
| `do-run` | `( v -- )` | `f x`, alone in its line | `x f do-run` |
| `do-return` | `( -- )` or `( v -- )` | `return x` | `x do-return` |
| `do-let:= x`, `do-let: x` | `( v "x" -- )`, `( T v "x" -- )` | `let x := v`, `let x : T := v` | `v do-let:= x`, `T v do-let: x` |
| `do-let← x`, `do-let←: x` | the same | `let x ← a`, `let x : T ← a` | `a do-let← x`, `T a do-let←: x` |
| `do-mut:= x`, `do-mut: x`, `do-mut← x`, `do-mut←: x` | the same | `let mut x ...`, a variable that can change | the same way |
| `do-to:= x`, `do-to← x` | `( v "x" -- )` | `x := v`, `x ← a` | `v do-to:= x`, `a do-to← x` |
| `do-have: h`, `do-have:= h` | `( T v "h" -- )`, `( v "h" -- )` | `have h : T := v`, `have h := v` | `do-have: _` when it has no name; the same with `do-haveI'` and `do-letI'` |
| `do-def f ... T := v end f` | a function inside | `let f (x : A) : T := v` | `do-def f A explicit: x T := v end f` |
| `do-block ... end do-block` | actions | `do ...` as an action | |
| `do-result← x` | `( "x" -- )` | `let x ← if ...` | directly behind the closed block |
| `←_` | `( a -- v )` | `(← a)` inside a value | `a ←_` |
| `return_` | `( v -- v )` | `return x` inside a value | `x return_` |
| `do-NAME` | `( -- )` | an action of a library that is one word; one of the file itself is `do-lean[ NAME ]lean` | `do-assumeInstancesCommute` |
| `do-lean[ ... ]lean` | Lean text, one action | what has no word | |

`x` can be `_` or a pattern of names: `do-let← tuple[ a b ]`. `<-` can be written for `←` in each of these words.

**The difference between `:=` and `←`** is Lean's: `:=` names a value, `←` runs an action and names what it gives. `get do-let:= x` names the action `get` itself and runs nothing.

### Choices, loops, errors

| Word | Lean | LeanForth |
| --- | --- | --- |
| `if ... else ... then` | `if c then s else t` | `c if s else t then` |
| `else c else-if` | `else if c then` | `c if s else d else-if t else u then`: one choice, one `then` |
| `do-if: h`, `else-if: h` | `if h : c then s` | `c do-if: h s then`; h is the proof of c, and that c is false behind `else` |
| `unless ... then` | `unless c do s` | `c unless s then` |
| `if-let[ p ]`, `if-let←[ p ]`, `else-if-let[ p ]`, `else-if-let←[ p ]` | `if let some x := e then s` | `e if-let[ x some ] s then` |
| `do-let[ p \| s ]`, `do-let←[ p \| s ]` | `let some x := e \| s` | `e do-let[ x some \| s ]`; s runs when e has another form, and must leave the block |
| `match-with`, `\| p => s`, `end match` | `match x with \| p => s` | `x match-with \| p => s end match`; `x equation: h match-with` for `match h : x with` |
| `for: x ... end for` | `for x in xs do s` | `xs for: x s end for` |
| `for:[ x y ]` | `for x in xs, y in ys do s` | `xs ys for:[ x y ] s end for` |
| `membership: h` | `for h : x in xs do s` | `xs membership: h for: x s end for` |
| `begin c while s repeat` | `while c do s` | the same words; between `begin` and `while` stands one condition and no action |
| `begin s again` | `repeat s` | |
| `break`, `continue` | the same | |
| `try s catch: e t finally u end try` | `try s catch e => t finally u` | |

```text
def sum                                    def sum (xs : List Nat) : Id Nat := do
  Nat List explicit: xs                      let mut total : Nat := 0
  Nat Id                                     for x in xs do
:= do[                                         if x == 3 then
  Nat 0 do-mut: total                            continue
  xs for: x                                    else if h : x = 5 then
    x 3 == if                                    have k : 5 = x := h.symm
      continue                                   total := total + x
    else x 5 = else-if: h                      else
      5 x = h.symm do-have: k                    total := total + x
      total x + do-to:= total                return total
    else
      total x + do-to:= total
    then
  end for
  total do-return
]do
end sum
```

**Where these words are not Forth's.** `begin ... again` ends by `break` or `do-return`, not by `exit`. `do-return` leaves the nearest `do[ ... ]do`; it leaves a `do-block` and all choices and loops in it with it.
A name bound in a block (`do-let`, `for:`, `catch:`, a pattern) takes no values there, whatever a library function of that name takes, and is unknown behind it: behind `e if-let[ f some ]` a value of f is `f 5 $`. The name of a condition holds in all branches behind it, up to `then`. *`then` ends what `if`, `do-if:`, `if-let[` and `unless` began; `else` ends a branch.*

**No word takes a value over the border of an action.** In `a b do-run` the value a is left over, and the reader says so at its place.

**Names like these words.** `begin`, `again` and the like are names in Lean, where a variable can be called `begin`. In a text the word is always the word; the name stands behind a tick: `' begin 1 +`. `convert` writes it so.

**A block that is not closed** is refused at the first word that does not fit, and the message says which word is open and in which line it stands: `what is open here is not closed by this word; 'if' of line 3 is still open`.

**Lean text among actions.** `convert` writes a single action that has no word as `do-lean[ ... ]lean`; the command counts as *mixed*. You can write any action so, one that has words too: `do-lean[ return x ]lean`. These have none: `let rec`, `assert!`, `let_expr`, `match_expr`, `match (dependent := true)`, `catch` with alternatives or a type, `x : T := v`, `while h : c`, a `let mut` or a type for what a block gives, patterns `{ a := x }`, a `do { a; b }`. Two things about such a text:

- If it has a `let`, `have` or `erased`, it may give names to what stands behind it. Which ones only Lean can tell, so behind it no name of that text takes values: `f 5 $`, and not `5 f`. A constructor does, as in a pattern, unless it is the first name behind `let`, `have`, `mut`, `rec` or `erased`: `let succ := ..` hides `Nat.succ`. (Signs are passed over: behind `have := succ n` too `n succ` is refused; write `succ n $`.) (A form of your own that names something without one of these words is not seen; the report of `elab` names each `do-lean[`.)
- It is one action. Lean's `let some x := e | s` has all actions behind it as a part, so they have to stand in the same text; else the message is `this Lean text is not whole by itself`. In words this is `do-let[ ]`, and the actions go on behind it.

## Commands

| Word | Meaning |
| --- | --- |
| `syntax "foo " ident (" at " term)? : tactic end syntax` | Lean's `syntax`: from the word to `end syntax` stands Lean's own pattern, token for token and in Lean's order; so with `syntax NAME := ... end syntax` |
| `declare_syntax_cat[[ shape ]]` | a new category of syntax |
| `opaque NAME ... T end NAME`, `opaque NAME ... T := v end NAME` | Lean's `opaque`: a constant whose value nobody can see. Alone of the declarations it can end behind its type |
| `register_option a.b T := v end a.b` | Lean's `register_option a.b : T := v` |
| `COMMAND[[ ... ]]` | any other command of Lean, of Mathlib or of the file itself, with what stands behind its word in Lean's order: `register_simp_attr[[ my_rules ]]`, `library_note[[ «a b» /-- ... -/ ]]`, `deriving[[ instance Repr for Except ]]` |

`/-- ... -/`, `@[ ... ]`, `scoped`, `local` and `scoped[ N ]` stand before each of them, as before a declaration.

- **What is written as `COMMAND[[ ... ]]`.** `convert` does so when names, numbers, texts and the command's own signs are all that stands behind the word: such a command is *translated*. With one word that is a term or a step, `register_hint[[ 200 abel ]]`, it
  counts as *mixed*. With a term or a step of more than one word it stays Lean text, *still Lean*, between `lean[` and `]lean`, and so does one with a value behind `:=` or `=>` outside of round brackets: `mutual ... end`, `elab ... => f`. You can write a command this way that has no words of its own; what it does is Lean's. `theorem[[ ... ]]`, `open[[ ... ]]` or `attribute[[ ... ]]` are refused: these have words. An action, a command or a step of `conv` inside a command is a program, however short: `run_cmd do return` stays Lean text.
- **What such a command changes.** `syntax`, `COMMAND[[ ]]` and `open` can change how the lines behind them are read. The reader asks Lean's grammar as it is at each command, so a sign that the line before has defined is known in the next one. The report names each word that can do this
  ([Can change what the words after it mean](LF_TEXT.md#what-the-report-says)).
- **Names that Lean makes up.** `register_option`, `register_simp_attr` and their like define a program that runs when the file is imported, a constant named `initFn._@.MODULE.N._hygCtx._hyg.K`, where N is made from the characters of the command. The LeanForth text has other characters, so `--compare` finds these constants under other names:
  `only here` and `only in Lean's`, status 7. All else is equal (`options.lf`).

## What does not go

- `if let p := e then a else b`, `try` and `for` as a value without `do`, `unsafe e` and a `where` with functions behind a program: Lean text.
- `$x` alone, outside `Q( )` and `q( )`, is read and handed to Lean, which refuses it.
- A raw text, `r"a\b"`, `x@h:p` with a name for the proof, and `StateRefT S $ M` have no word: Lean text.
