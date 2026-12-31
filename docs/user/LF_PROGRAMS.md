# LeanForth text: words for programs

A part of [LF_TEXT.md](LF_TEXT.md), the text that `bin/leanforth elab FILE.lf` reads and `bin/leanforth convert FILE.lean -o FILE.lf` writes. Lean is a programming language too: Mathlib's tactics are Lean programs, and a file
can define new notation. This page has the words for the *data* of such programs and for the commands that define grammar. `do` blocks, `match` in a program, quotations with parts to
fill in, `macro` and `elab` have no words yet: they stand between `lean[` and `]lean` ([the design](../design/LEANFORTH_PROGRAMS.md), branches B and C).

Every sample is from `tests/elab/convert/programs.lean` and `programs.lf`, or `options.lean` and `options.lf`, which `make test-elab-text` converts and runs; the one with `Q( )` and `q( )` is `typed.lean` and `typed.lf`, which it runs where a built Mathlib is, for the two words are of its library Qq.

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

- `$x` alone, outside `Q( )` and `q( )`, is read and handed to Lean, which refuses it.
- A raw text, `r"a\b"`, a text with holes, `s!"{x}"`, `x@h:p` with a name for the proof, and `StateRefT S $ M` have no word: Lean text.
