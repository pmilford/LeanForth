# LeanForth text: theorems written as Forth words

`bin/leanforth elab FILE.lf` reads a file of LeanForth text, hands each command to Lean 4.35.0's own front end (compiled to Forth words) and lets
LeanForth's kernel check what comes out. A file whose name ends in `.lf` is read this way; any other goes to Lean's parser as it stands. Seeds, options,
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

**Read the second line of each declaration.** It is the statement as the kernel holds it, printed by Lean: a proof is only as good as the statement it is of.
It begins with `proved:` for a theorem that rests on Lean's three axioms at most, with `states:` for one that is NOT PROVED or was accepted on trust, and with
`type:` for anything else. A name in a header that nothing declares becomes a new variable, as in Lean; the report says so:

```text
typo: accepted; axioms: none; uses 52 imported constants, all checked in this run
  proved: ∀ {m : Nat} (n : Nat), m + n = n + m
    m was not declared in the text: Lean added it
```

With `--json` these are the fields `statement` and `addedVariables`. A list of files (`elab --all`) gives the verdicts without the statements.

## The words

A token stands between blanks. A word of the table is run; digits are a number; anything else is a name or a sign. Case counts.

| Word | Stack | Meaning |
| --- | --- | --- |
| a library name, or one declared before | `( v1 ... vk -- v )` | applied to its k explicit arguments, as `#check` shows them; arguments with a default do not count |
| a variable, `h.symm` of a variable, `_`, `Prop`, `Type`, a number | `( -- v )` | itself |
| `' NAME` | `( "name" -- v )` | the name, not applied |
| `$` | `( f a -- v )` | f applied to a: `f 0 $` |
| `+` `=` `<` `→` `->` `▸` and every infix sign of the grammar | `( a b -- v )` | parentheses are put in where Lean needs them |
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

## Not yet

Other binders (`implicit:`, `fun`, `∀`), lists, steps (`by`), and all other commands are written between `lean[` and `]lean` until slice T1b. There is no
`convert` to this text yet. As with `elab`, a file can hold Lean programs that run while it is read: do not run a stranger's file.
