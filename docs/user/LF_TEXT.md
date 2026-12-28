# LeanForth text: theorems written as Forth words

`bin/leanforth elab FILE.lf` reads a file of LeanForth text, hands each command to Lean 4.35.0's own front end (compiled to Forth words) and lets
LeanForth's kernel check what comes out. `bin/leanforth convert FILE.lean -o FILE.lf` [makes such a text](#from-lean-to-leanforth) of a Lean file. A file whose name ends in `.lf` is read this way; any other goes to Lean's parser as it stands. Seeds, options,
the report and the exit status are those of [ELAB.md](ELAB.md). This page describes what the reader takes today, slice T1a of the
[design](../design/LEANFORTH_TEXT.md), which also shows where it is going.

## An example

`box.lf`:

```text
/-- Twice a number. -/
def double
  Nat explicit: n   Nat
:=  n n +     \ twice
end double

lean[ notation:65 a " ⊞ " b:66 => double a + b ]lean

theorem box_pos
  Nat explicit:[ a b ]   0 b <  explicit: h
  0  a b ⊞  <
:=  h   b a double Nat.le_add_left   Nat.lt_of_lt_of_le
end box_pos
```

`bin/leanforth elab box.lf` ends with (lines for `double`, the notation and the counts left out):

```text
box_pos: accepted; axioms: none; uses 88 imported constants, all checked in this run
  proved: ∀ (a b : Nat), 0 < b → 0 < double a + b
```

## What the report says

**Read the second line of each declaration, not the text above it.** It is the statement as the kernel holds it. A proof is only as good as the statement it is
of, and a text can mean another thing than it seems to: with a notation of its own that reads `+` as a product, `theorem five  2 3 +  6 =  :=  rfl  end five`
is accepted, and it does not say that 2 + 3 is 6. The report shows what it does say:

```text
five: accepted; axioms: none; uses 29 imported constants, all checked in this run
  proved: Nat.mul 2 3 = 6
Lean texts in the file, between lean[ and ]lean: 1; one can change what the words after it mean
```

- The line begins with `proved:` for a theorem that rests on Lean's three axioms at most, with `states:` for one that is NOT PROVED, was accepted on trust or
  stands in a run that stopped early, and with `type:` for anything else.
- Lean's printer writes it with the notations of the *imports* alone. No notation, macro, printer or option of the file itself acts on it. (The imports' do: a
  file is as clear as what it imports.)
- Nothing is left out for its depth or as a proof. A statement of more than 2,000 characters is cut in this line, which says so and how long it is; `--json` has
  it whole. Each constant of the file itself that the statement uses, also where Lean's custom hides it, is named in the line below: `uses of this file: odd`.
  Look at those before you believe the statement.
- Lean writes a sign without the instance that gives it its meaning, and leaves out implicit arguments; its own `#check` does so for every term. A notation of a
  file can use that: with an addition made for it, `2 2 +  5 =` holds. So this line shows more than `#check` does:
  - The statement is written with **every argument** (`@HAdd.hAdd Nat Nat Nat (@HAdd.mk ...) ...`, long and hard to read) when it holds an instance that the imports
    do not declare as one, or a number for which the file made the instance, or when its types agree only after a definition is unfolded (the order of another name
    of `Nat`, on numbers of `Nat`). Something is then not what its sign says: read which instance or type stands there. It can be harmless.
  - A variable under `∃` or `fun` shows its type, which Lean leaves out: `¬∃ (x : Empty), x = x`.
  - A number that is no `Nat` makes all numbers show their type: `(2 : Fin (5 : Nat)) * (3 : Fin (5 : Nat)) = (1 : Fin (5 : Nat))`. A value taken into another type shows
    that one: `(↑n : Int)`.
- What you still have to look at yourself:
  - What the file's own constants are. An instance to which the file gives a name is only named, not shown: with `def plus5 : HAdd Nat Nat Nat := ⟨fun _ _ => 5⟩` in a
    notation for `+`, the line is `proved: 2 + 2 = 5`, and the next one says `uses of this file: plus5`.
  - What the imports' notations and definitions mean; and, where the imports declare two instances of one class for one type, which of them it is: both are taken
    as declared and neither is shown. `set_option pp.explicit true` in Lean, or `-D pp.explicit=true` here, shows everything of every statement.
- A variable that the header does not declare is told, whatever way it came in: a name that nothing declares, which Lean makes a variable, or a `variable` of
  the file:

```text
typo: accepted; axioms: none; uses 52 imported constants, all checked in this run
  proved: ∀ {m : Nat} (n : Nat), m + n = n + m
    m is not declared in this header: Lean or a `variable` of the file added it
```

- The line before the counts says how many Lean texts the file has. Without one, the words mean what this page and the imports say.
- An `example` has a verdict and no statement: Lean keeps no constant of it. A constant that Lean makes for a declaration (`foo.match_1`) is only counted; one
  that a `theorem` or `def` of the text itself names so is listed as any other.

With `--json` these are the fields `statement`, `ofThisFile`, `addedVariables`, and `leanTexts` of the summary. A list of files (`elab --all`) gives the
verdicts alone: no statements, no added variables.

**Nothing of the file is passed over.** Each word is read, or the file is refused with its place:

- Each `theorem` and `def` of the text must be a constant at the end and stand in the report; else: *in the text, but not declared*. (A macro can make another
  command of it.) If that name is an import's, the run ends with status 5 and *the text declares NAME, but the file made no such constant*. No name is declared twice.
- A Lean text is whole by itself: a bracket, string or comment that it leaves open is an error, and so are two terms in one. A command that ends Lean's reading
  (`#exit`) is refused, as nothing behind it would be read.
- A character that does not show or that turns the line round (control characters, bidirectional marks, U+FEFF, bytes that are not UTF-8) refuses the file,
  in comments and Lean texts too. A tab may stand in a line, and a carriage return only before its line feed.

All this holds for a file whose own Lean code does not write into the process that runs it; see [What a file's code can do](ELAB.md#what-a-files-code-can-do).

## The words

A token stands between blanks. A word of the table is run; digits are a number; anything else is a name or a sign. Case counts.

| Word | Stack | Meaning |
| --- | --- | --- |
| a library name, or one declared before | `( v1 ... vk -- v )` | applied to its k explicit arguments, as `#check` shows them; arguments with a default do not count |
| a variable, `h.symm` of a variable, `_`, `Prop`, `Type`, a number | `( -- v )` | itself |
| `' NAME` | `( "name" -- v )` | the name, not applied |
| `$` | `( f a -- v )` | f applied to a: `f 0 $` |
| `+` `=` `<` `→` `->` `▸` and the other infix signs (not `\`, which begins a comment) | `( a b -- v )` | parentheses are put in where Lean needs them |
| `explicit: x`, `explicit:[ x y ]` | `( T "x" -- )` | a variable of the declaration, of type T |
| `var: x`, `var:[ x y ]` | `( "x" -- )` | one without a type: Lean finds it |
| `theorem NAME`, `def NAME` | `( "name" -- )` | begins a declaration |
| `:=` | `( T -- )` or `( -- )` | the statement or type, if one is there |
| `end NAME` | `( v "name" -- )` | the proof or value; the command goes to Lean |
| `lean[ ... ]lean` | `( "text" -- )` or `( "text" -- v )` | Lean text: one whole command, or one value inside a declaration |
| `\ ...`, `/- ... -/` | | comments, to the end of the line; to the matching `-/` |
| `/-- ... -/`, `/-! ... -/` | | Lean's doc comments, before a declaration; a comment of its own |

Inside its own declaration a name takes as many values as its header has explicit variables. `import`, `module` and `prelude` stand before
everything else and are Lean's; before them only `/- -/` comments may stand.

## When something is wrong

Messages have the line and column of your text, and reading goes on behind the `end NAME` of the command, so one run shows several mistakes.

- *a value is missing: '+' takes 2, and 1 stand before it*; *this value is left over*: count the values of the names before that place. A name that two
  opened namespaces have, with other counts, must be written in full.
- An error of Lean's (a type mismatch, an unknown name) is shown as Lean gives it, at the word it is about. When Lean's *parser* refuses the text that
  the words made, that text is shown below the message.

## From Lean to LeanForth

```text
$ bin/leanforth convert small.lean -o small.lf
...
accepted: 2 declarations and 1 more the elaborator made for them; refused: 0
imported constants: 1457 reached and checked in this run; the other 64515 were not reached and not checked
LeanForth text written: small.lf, 2 commands: 0 in words, 2 whole in Lean between lean[ and ]lean; and 1 comments on the module
$ cat small.lf
import Init.Data.Nat.Basic
/-! Twice a number. -/

lean[
/-- Twice a number. -/
def double (n : Nat) : Nat := n + n
]lean

\ used below
lean[
theorem double_pos (n : Nat) (h : 0 < n) : 0 < double n := by
  unfold double
  omega
]lean
\ Made by bin/leanforth convert; SHA-256 of all before this line: SUM
```

**So far every command stands whole in Lean**, between `lean[` and `]lean`; only comments are LeanForth's: `--` becomes `\`, `/- -/` stays, and a comment on
the module, `/-! -/`, has a word of its own. The last line counts the commands that stand in words, so that a text says itself how much of it is still Lean. What such
a text gives today: the file's commands one by one, each statement printed as the kernel holds it, and a place where words can take over command by command.

`convert` is `elab` with the text written beside: the options, the report on the Lean file and the exit status are [`elab`](ELAB.md)'s, and `elab -o FILE.lf FILE.lean` is the
same command. (With `--syntax`, `--env`, `--snapshot`, `--elab-data` or `--decl` it is the [older `convert`](CONVERT.md), whose text is another one.)

- **Each command is read back at once.** The text's reader and Lean's parser must make of it the tree that Lean has of the file's own command (Lean's
  `Syntax.structEq`, which passes over places alone). Where that fails there is no text at all, and the line names the place. This says that the text holds the same commands, not
  that they mean the same: run it, and compare its constants with Lean's: `elab --compare FILE.olean FILE.lf`.
- **No text is written** when Lean's parser reports an error, when the file holds a character that a text may not have (see above), or when the run stops early. The line says
  why, and the status is 2 at least. Declarations that the kernel refuses, or errors in a proof, do not prevent a text.
- What `#exit` cuts off in Lean is left out, and a comment says so.
- The text of `FOLDER/A/B.lean` must be run as `FOLDER/A/B.lf`, from the same folder below it: a file with a `module` header has its module's name in its private names.
- **Your own texts are kept.** The last line of a text that `convert` wrote is a comment with the SHA-256 of all before it. An existing `FILE.lf` is written over only when that line
  is there and still right. Any other, one that you wrote or one that you changed, is kept: status 4 before anything runs (status 2, and no text, if it changed during the run). To
  write over it all the same give `--write-over`. To take a text over as yours there is nothing to do: the first change does it, and the line can go.

Many files: `bin/leanforth convert --all LIST -o FOLDER` writes `FOLDER/A/B.lf` for each `A/B.lean` of the [list](ELAB.md#many-files-in-one-run), and makes the folders that are not
there; the report ends with a line for each text and their sum. The files must be named below the current folder. A `.lf` file in the list is run and has no text written.

With `--json` a line has the field `text`: `file`, `written`, and `commands`, `inWords`, `inLean` and `comments`, or the `reason`.

## Not yet

Limits: Lean's own limit of nesting holds (a statement of 500 arrows is read, one of 2,000 is an error of Lean's: maximum recursion depth). A value of some
60,000 nested signs ends with status 5, and nothing of the file counts (plan 9.4.10g). Numbers nested deep in signs are slow in Lean itself.

Other binders (`implicit:`, `fun`, `∀`), lists, steps (`by`), and all other commands are written between `lean[` and `]lean` until more of
slice T1b is built. As with `elab`, a file can hold Lean programs that run while it is read: do not run a stranger's file.
