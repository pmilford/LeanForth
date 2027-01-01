# LeanForth text: theorems written as Forth words

`bin/leanforth elab FILE.lf` reads a file of LeanForth text, hands each command to Lean 4.35.0's own front end (compiled to Forth words) and lets
LeanForth's kernel check what comes out. `bin/leanforth check FILE.lf` does the same as [the final run](ELAB.md#the-final-run): use it for a text that is finished, or that somebody else wrote. A proof that interrupts itself is still not seen: the status is 0 and the theorem is missing from the report (Lean issue 17691). So look for your theorem's name in the report. `bin/leanforth convert FILE.lean -o FILE.lf` [makes such a text](#from-lean-to-leanforth) of a Lean file. To try a text again and again, give it to [`bin/leanforth warm`](WARM.md#leanforth-texts), which loads the imports once. A file whose name ends in `.lf` is read this way; any other goes to Lean's parser as it stands. Seeds, options,
the report and the exit status are those of [ELAB.md](ELAB.md). This page describes what the reader takes today, slices T1a and T1b up to its third step, of the
[design](../design/LEANFORTH_TEXT.md), which also shows where it is going.

A value is written with its operands first and the word behind them: `n n +` is n + n, and `a b =` says that a and b are equal. In a theorem the statement stands before
`:=` and the proof behind it.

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

`bin/leanforth elab --seeds SEEDS --lean-path "$(lean --print-prefix)/lib/lean" box.lf` ends with (the lines for `double` and the notation, the line on what the
notation can change, and the counts are left out):

```text
box_pos: accepted; axioms: none; uses 88 imported constants, all checked in this run
  proved: ∀ (a b : Nat), 0 < b → 0 < double a + b
    uses of this file: double
```

The two options are needed for every text, also for one without imports; `LEANFORTH_SEEDS` and `LEAN_PATH` in the environment do the same ([ELAB.md](ELAB.md)). The
commands below leave them out.

## What the report says

**Read the second line of each declaration, not the text above it.** It is the statement as the kernel holds it. A proof is only as good as the statement it is
of, and a text can mean another thing than it seems to: with a notation of its own that reads `+` as a product, `theorem five  2 3 +  6 =  :=  rfl  end five`
is accepted, and it does not say that 2 + 3 is 6. The report shows what it does say:

```text
five: accepted; axioms: none; uses 29 imported constants, all checked in this run
  proved: Nat.mul 2 3 = 6
Can change what the words after it mean: lean[ (1); the first at 1:0
```

- The line begins with `proved:` for a theorem that rests on Lean's three axioms at most, with `states:` for one that is NOT PROVED, was accepted on trust or
  stands in a run that stopped early, and with `type:` for anything else.
- Lean's printer writes it with the notations of the *imports* alone. No notation, macro, printer or option of the file itself acts on it. (The imports' do: a
  file is as clear as what it imports.)
- Nothing is left out for its depth or as a proof. A statement of more than 2,000 characters is cut in this line, which says so and how long it is; `--json` has
  it whole. Each constant of the file itself that the statement uses, also where Lean's custom hides it, is named in the line below: `uses of this file: odd`.
  Look at those before you believe the statement.
- `autoParam T steps →` and `optParam T v →` before a statement are ordinary conditions: the argument is one of type T, which Lean fills in by the steps, or with v, where a
  call leaves it out. So `proved: autoParam (1 = 2) h1._auto_1 → 1 = 2` says no more than "if 1 = 2, then 1 = 2".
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
  - A statement with `match[` or `tuple[ ]` in it (the set of pairs `p {_|_}` too): it is printed with the function that Lean makes of the cases, `f.match_1 (fun x => Nat) x (fun _ => 0) fun n => n`. That is true and hard
    to read; a definition by cases with a name of its own, and a statement about that, reads better.
  - What the imports' notations and definitions mean; and, where the imports declare two instances of one class for one type, which of them it is: both are taken
    as declared and neither is shown. `set_option pp.explicit true` in Lean, or `-D pp.explicit=true` here, shows everything of every statement.
- A variable that the header does not declare is told, whatever way it came in: a name that nothing declares, which Lean makes a variable, or a `variable` of
  the file:

```text
typo: accepted; axioms: none; uses 52 imported constants, all checked in this run
  proved: ∀ {m : Nat} (n : Nat), m + n = n + m
    m is not declared in this header: Lean or a `variable` of the file added it
```

- The line before the counts names each word of the file that can change what the words after it mean, how often it stands, and where the first one is (line and
  column, as in Lean's messages): a Lean text; `open`, `open[`, `open-scoped[` and `namespace`, which let names stand for others and can bring notations of the imports;
  `set_option`; and an attribute, unless it is one of the few that change no word (`simp`, `ext`, `to_additive` and such), also one that another attribute gives,
  `to_additive[[ ( attr := macro ) ]]`; and a word that runs a program of the file, such as `act by-run_tac`, or `autoParam`, whose steps run where a call leaves the argument out.
  Two forms that the file or an import of your own made are named too, for they look like Lean's: a notation that is a name alone, as `E` once `notation "E" => False` is open (where a variable of that name is in
  scope the text is refused), and a step `by-NAME` anywhere but in the proof of a theorem, for the value of a `def`, or the statement itself (`5 by-exact` in it), is then what that step makes.
  Such an attribute or program can make `+` a product, in words alone:

```text
add_comm_of: accepted; axioms: none; uses 80 imported constants, all checked in this run
  proved: ∀ (a b : Nat), a * b = b * a
Can change what the words after it mean: attribute macro (1); the first at 11:11
```

  Behind that list of words stands a second look: before each command LeanForth asks whether the one before it changed Lean's own tables of macros, elaborators, syntax, printers,
  aliases (`export`) or default instances. A command that did, and has none of the words above, is named with the table, by the name that it declares: `evil, which changed Lean's
  macros (1)`. So also a program that runs in a way that is not on the list is told. Of the words above, a Lean text, an attribute, a notation, and an `open`,
  `export` or `namespace` that is the command itself stand for such a change; behind `open ... in`, `set_option` or a word that runs a program, a table that changed is named all the same. Not seen is a change that is taken back within the same command, and a change of anything
  else than these tables, such as an instance. Without the line, words mean what this page and the imports say, except for what the file itself declares: an `instance` of the file (then the statement shows every
  argument) and a definition with a known name are told below the statement that uses them, not here.
- An `example` has a verdict and no statement: Lean keeps no constant of it. A constant that Lean makes for a declaration (`foo.match_1`) is only counted; one
  that a `theorem` or `def` of the text itself names so is listed as any other.

With `--json` these are the fields `statement`, `ofThisFile`, `addedVariables`, and `leanTexts` and `changesMeaning` (each such word, with its place) of the summary.

**In a final run (`--final`), with `--kept` and in a list (`--all`)** the report is made by a process that ran none of the file's code, and Lean's printer is run by the one that did. So the
line then says whose word it is, `proved, as the file's process printed it: ...`, and `--json` has `"statementHandedOver": true`. For a file that you wrote it is the same statement. Code made to deceive could hand over another text than the
statement that was proved; then also run the file without `--final`, read its `.lf` text, or use [`--compare`](ELAB.md#the-same-constants-as-leans). When no text came for a declaration the report says
`the file's process gave no statement`. The lines below the statement (`uses of this file`, `is not declared in this header`), and that one is missing, are that
process's word too. A list shows statements only with `--json`.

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
| a library name, or one declared before | `( v1 ... vk -- v )` | applied to its k explicit arguments, as `#check` shows them; one with a default does not count, nor does one behind it (they are given with `$`). A name that Lean makes at its first use (`f.induct`, `f.eq_1`) takes 0 always, so that a text reads the same before and after that use: `f.eq_1 n $` |
| a variable, `h.symm` of a variable, `_`, `?_`, `Prop`, `Type`, `Type*`, `nofun`, a number | `( -- v )` | itself |
| `u Type`, `u Sort` | `( v -- v )` | Lean's `Type u`, and `_ Type` its `Type _`: only behind a name that is nothing else, neither a variable of the command itself (one of an earlier `variable` may have the name) nor a constant; `1 Type`, `u v max Type`, `u 1 + Type` are `Type 1`, `Type max u v`, `Type (u + 1)` |
| `' NAME` | `( "name" -- v )` | the name, not applied |
| `@NAME`, `@NAME.{u}` | `( -- v )` | Lean's `@NAME`, whose every argument is given with `$` |
| `' .NAME` | `( -- v )` | Lean's `.NAME`, a name whose first part Lean finds from the type: `' .refl x $` |
| `NAME.{u, v}` | as NAME | the name at these universes: `α Small.{u}`. All up to the `}` is one word, blanks too, in one line. `theorem NAME.{u, v}` declares NAME with universes of its own, and ends with `end NAME` |
| `$` | `( f a -- v )` | f applied to a: `f 0 $`. A name behind the values that it takes is a whole value. So where f takes x and has a second argument with a default, `1 f` is f 1 with that default, and `1 f 2 $` applies the result to 2: Lean's `(f 1) 2`. To give the second argument itself, name it, `1 f 2 named: k $`, or give all with `$`: `' f 1 $ 2 $` is Lean's `f 1 2` |
| `named: x` | `( v "x" -- v )` | an argument by its name: `f 3 named: n $` is Lean's `f (n := 3)` |
| `..` | `( -- v )` | in the place of an argument: all that are still missing are left to Lean. `f .. $` is Lean's `f ..` |
| `.1`, `.NAME` | `( v -- v )` | a field of the value before it, or what its type's names hold: `h k $ .symm`. Behind a name that takes no value it can stand without a blank: `h.1`, `h.1.symm` |
| `+` `=` `<` `→` `->` `▸` and the other infix signs (not `\`, which begins a comment) | `( a b -- v )` | parentheses are put in where Lean needs them. (A Lean text among the operands gets none: write its own, `lean[ (fun x => x) ]lean`) |
| `¬` `⁻¹` `‖_‖` `-_` `↑_` `if_then_else_` `_≡_[MOD_]` and every other notation | `( v1 ... vn -- v )` | named by its pattern, `_` for each operand: `x ‖_‖`. A sign behind its one operand needs no `_`: `x ⁻¹`; nor does `¬` |
| `:` | `( e T -- v )` | e, read at type T: Lean's `(e : T)` |
| `<< ... >>`, `[ ... ]`, `set[ ... ]`, `tuple[ ... ]` | `( -- v )` | Lean's `⟨a, b⟩`, `[a, b]`, `{a, b}`, `(a, b)`: every value written inside |
| `_[_]` | `( xs i -- v )` | Lean's `xs[i]` |
| `![ a b ]`, `K ⟮ x y ⟯` | `( -- v )`, `( K -- v )` | Mathlib's `![a, b]` and `K⟮x, y⟯` |
| `parens`, `apart` | `( v -- v )` | a pair of parentheses more than Lean needs, which a macro or `(f) x` can tell from none; keeps two `fun` or `∀` from becoming one |
| `·` | `( -- v )` | the open place of a function: `· 1 + parens` is Lean's `(· + 1)`. The function ends at the next `parens`, `:` or `tuple[ ]`; without one the text is refused |
| `by ... by-end` | `( -- v )` | a proof by [steps](#steps) |
| `explicit: x`, `explicit:[ x y ]` | `( T "x" -- )` | opens a variable x of type T; `_ explicit: x` is Lean's `(x)`, and `'_ explicit: x` its `(x : _)` |
| `T v default: x`, `T v default:[ x y ]` | `( T v "x" -- )` | a variable that a call may leave out, and has the value v then: Lean's `(x : T := v)`. Behind the name `$` does not give it, `named: x` does (see `$`); v can be `by ... by-end`. (`convert` writes steps parted by `;` here, and those of a field, as `by-lean[ a; b ]lean`: Lean keeps them as data, with the `;`.) It does not count among the arguments that a name takes |
| `implicit:`, `strict-implicit:`, each with `[ x y ]` too | `( T "x" -- )` | the same in `{ }`, in `⦃ ⦄` |
| `instance: x`, `instance: _` | `( C "x" -- )` | the same in `[ ]`, with a name or without |
| `var: x`, `var:[ x y ]` | `( "x" -- )` | one without a type: Lean finds it |
| `∈: x`, `<: x` and `∉:` `⊆:` `⊂:` `⊇:` `⊃:` `≤:` `>:` `≥:` `≠:` | `( s "x" -- )` | opens x in s, below s: Lean's `∀ x ∈ s, p` is `s ∈: x  p  ∀`; so with `∃`, `Π` and Mathlib's `∃!` |
| `fun` `∀` `∃` `∃!` `Σ` `Σ'` `Π`, `{_\|_}` `{_//_}` | `( v -- v )` | closes the newest open variable, or `[ x y ]` of them, around the value behind it; the last two are Lean's `{x \| p}` and `{x // p}` |
| `T explicit: tuple[ a b ] p {_\|_}` | `( T -- v )` | the set of the pairs of T for which p holds: Lean's `{(a, b) : T \| p}`. The names a and b are opened by `tuple[ ]` and closed by `{_\|_}`; `explicit: tuple[ ]` goes with that word alone |
| `@fun` | `( v -- v )` | as `fun`, but Lean's `@fun`: a hidden argument of the expected type is not filled in, the variables take it. `var:[ a b ] e @fun` is `@fun a b => e` |
| `→` `->` `×` `×'` behind an open variable and one value | `( v -- v )` | closes the variable: `A explicit: a  a B $  →` is Lean's `(a : A) → B a` |
| `theorem` `lemma` `def` `abbrev` `instance`, each with NAME | `( "name" -- )` | begins a declaration; `instance _` has no name and ends with `end instance` |
| `example`, `variable` | `( -- )` | the same without a name; their ends are `end example` and `end variable`, which has no `:=` |
| `@[ a b ]`, `protected` `private` `public` `noncomputable` `nonrec` `meta` `partial` `unsafe` | `( -- )` | stand before a declaration, or before `section`; an attribute with arguments is in [Other commands](#other-commands) |
| `:=` | `( T -- )` or `( -- )` | the statement or type, if one is there |
| `end NAME` | `( v "name" -- )` | the proof or value; the command goes to Lean |
| `namespace N`, `section N`, `end N`, `section _`, `end _` | `( "name" -- )` | Lean's own commands of one line; `_` where Lean has no name |
| `open A`, `open[ A B ]`, `universe u`, `universe[ u v ]`, `include h`, `include[ h k ]` | `( "names" -- )` | the same |
| `"a b"` `'c'` `` `a.b `` `#[ ]` `nat_lit` `_@_` `StateRefT` `Q( )` `q( )` `opaque` `register_option` `syntax` `COMMAND[[ ]]` | | texts, characters and other data of programs, and commands that define grammar: [Words for programs](LF_PROGRAMS.md) |
| `lean[ ... ]lean` | `( "text" -- )` or `( "text" -- v )` | Lean text: one whole command, or one value inside a declaration |
| `\ ...`, `/- ... -/` | | comments, to the end of the line; to the matching `-/` |
| `/-- ... -/`, `/-! ... -/` | | Lean's doc comments, before a declaration; a comment of its own |

**The words of a term of several lines** stand, as `convert` writes them, like `if` and `then`: a word that opens, what is inside two columns further in, the word that closes
below its opener. `f x $` with long arguments begins with `f` and has a line for each, ending in its `$`. Layout means nothing to the reader.

**Open variables.** From `Nat explicit: n` on, n can be named, until a word closes it; those that are still open at `:=` are the declaration's own. What stands on the stack
below an open variable or bracket cannot be taken before it is closed. Words that close stand together: `var: x  var: y  x y =  ∀ ∀` is `∀ x y, x = y`. A variable hides a library
name while it is open. So does a name of `variable`, up to the end of its section or namespace, and one of `variable .. in` for the one command behind it: behind
`variable Nat Nat → explicit: dbl end variable` the text `5 dbl` is refused, whatever else is called dbl, and `dbl 5 $` applies the variable.

Inside its own declaration a name takes as many values as its header has explicit variables. `import`, `module` and `prelude` stand before
everything else and are Lean's; before them only `/- -/` comments may stand.

### Steps

A step runs a *tactic*, a command of Lean's that builds a part of the proof and may leave goals for the steps behind it.

Behind `:=` a proof can be `by` and steps up to `end NAME`; as a value inside a term it is `by ... by-end`. Each step is one or more lines; what Lean writes behind a tactic
stands before the word.

```text
theorem t2
  Prop explicit:[ p q ]
  p q ∧ explicit: h
  q p ∧
:= by
  h by-obtain[ << hp hq >> ]
  by-constructor
  { hq by-exact }
  { hp by-exact }
end t2
```

| Word | Meaning |
| --- | --- |
| `by-NAME`, `e by-NAME` | Lean's tactic NAME, alone or with one value; a `-` stands for each `_` of Lean's: `by-rfl`, `e by-exact`, `by-norm-num` |
| `by-NAME[ a b ]` | with a list: `by-simp[ h ' Nat.add_comm ]`, `by-simp-only[ ... ]`, `by-rw[ <- h ]` (`<-` is Lean's `←`; `'*` its `*`; `' a ↓` its `↓a`, which simp uses before it looks inside). Numbers stand before it: `2 by-nth-rw[ h ]`. With settings alone it takes a value: `' Not by-push[ +distrib ]` is `push +distrib Not` |
| `' f [=]`, and `[→]` `[←]` `[←=]` `[=_]` `[_=_]` `[⇒]` `[⇐]` `[.]` `[·]` `[usr]` `[cases]` `[intro]` `[ext]` `[inj]` | in the list of `by-grind[ ]` and its like, behind a name: how `grind` uses it, Lean's `grind [= f, → h]` is `by-grind[ ' f [=] ' h [→] ]`. The mark stands in the brackets that Lean's messages give it, since `=` alone takes two values. `[cases eager]` and `!f` have no word. A mark of a rule anywhere else is refused, inside a value of the list too (`' ax n ↑ $`), and so is a second mark on one rule, but `↓` or `↑` behind `<-`; refused are also `↓`, `↑` and `-' f` outside the list of a step that takes simp's rules (`-' f` also in that of `by-grind`, `by-apply-rules`, `by-solve-by-elim`), `<-` and `'*` outside a list, and `add[ ]` and `erase[ ]` behind another step than `by-aesop` |
| `e by-simpa-using!`, `e by-simpa-using![ a ]` | Mathlib's `simpa [a] using! e` |
| `e n by-NAME-using` | a value, and one behind Lean's `using`: `h 2 by-convert-using` is `convert h using 2` |
| `at[ h ]`, `using: r`, `generalizing[ x ]` | behind a step: where it works, and Lean's words of that name |
| `with[ h << a b >> ]` | behind a step: the names it gives, or patterns: `by-split-ifs with[ h ]`, `1 by-congr! with[ x ]` |
| `\| a x => ?_` | in `by-cases-with` and `by-induction-with`: a case left open; its goal waits behind `by-end` |
| `e by-using` | behind `by-induction-with` or `by-cases-with`: the eliminator, where it is more than a name (`using:`): `U by-induction-with S cover $ by-using | ...`. Behind a step with `with[ ]`: Lean's `using e` that stands last and can name what `with` names: `by-filter-upwards[ h ] with[ x hx ]  hx by-using` |
| `{ ... }` | steps for the next goal: Lean's `·`. No block of steps may be empty; `by-skip` does nothing |
| `<;>` | the step behind it for every goal that the one before it leaves. A step that ends with steps of its own (`by-if`, `by-try ... by-end`, `{ ... }`, a value `by ... by-end`) needs `by-parens ... by-end` around it, since Lean would give `<;>` to the last of them; so it does before `at[ ]`, `with[ ]` and the other words that stand behind a step |
| `<;>[ by-left by-right ]` | a step for each of these goals, in their order: Mathlib's `<;> [left; right]`; `by-skip` leaves one as it is, and `by-parens` ... `by-end` holds several |
| `by-intro: x`, `by-intro[ x y ]`, `by-introv: h`, `by-rintro[ x << a b >> ]`, `by-ext[ x ]`, `by-ext1[ x ]` | names or patterns for what comes in; `tuple[ x y ]` is `(x, y)`, for `intro` (`introv` names the hypotheses only) |
| `h by-obtain[ p ]`, `h by-rcases[ p \| q ]` | take h apart: `<< a b >>` for "and", `\|` for "or", `( p \| q )` for an "or" inside another; `T h by-obtain[ p ]` says first that h is a T; one name alone for a variable, `h by-obtain[ x ]`, is refused, since Lean then gives no new name (write `h by-have:= x`); `a b by-rcases[ << p q >> ]` takes several apart, and `a b by-induction using: P` or `a b by-cases-with` too |
| `@<< a b >>` in a pattern | Lean's `@⟨a, b⟩`: a name for every part, the hidden ones too |
| `h by-choose[ f hf ]` | functions out of `∀ x, ∃ y, ...`: Lean's `choose f hf using h` |
| `p of[ T ]` in a pattern | its part p is a T, also behind `var:` and `let:`: `h by-obtain[ << y  hy of[ y x = ] >> ]` is Lean's `obtain ⟨y, (hy : y = x)⟩ := h` |
| `e equation: h` before `by-rcases[ ]`, `by-cases-with`, `by-induction-with`, `by-match-with`; `a b =  equation: h  by-generalize` | in each case h says that e is that case: Lean's `cases h : e with` |
| `h by-cases-with`, `h by-induction-with` | then `\| NAME x y => steps` for each case, and `by-end`; `\| a \| b => steps` serves two. The last one can end before its `=>`: the steps for it come behind `by-end`, and see its names |
| `T e by-have: h`, `e by-have:= h`; the same with `let`, `replace`, `haveI`, `letI`, `set` | a fact in one line, with its statement or without; `_` for no name, `'_` for Lean's own `_`. Behind `set` can stand `with[ h ]`, or `with[ <- h ]` for the equation the other way round |
| `T e by-suffices: h` | it suffices to prove T, since e proves the goal from h; e can be `by ... by-end` |
| `1 2 → e by-tfae-have: _` | Lean's `tfae_have 1 → 2 := e`; `by-tfae-finish` ends such a proof |
| `by-replace NAME T := e end NAME` | `by-fact` for a name that is there already: Lean's `replace` |
| `by-fact NAME T := e end NAME` | a fact over several lines, written as a theorem is; it can have variables, and e can be `by` and steps |
| `by-def NAME T := e end NAME` | the same for a value, which steps can unfold: `by-def next  Nat explicit: n  Nat  := n 1 +  end next` is Lean's `let next (n : Nat) : Nat := n + 1` |
| `P by-cases: h`, `P by-cases!: h` | P or not P, called h |
| `c by-if: h { s } else { t }`, `c by-if { s } else { t }` | steps for c, and steps for not c: Lean's `if h : c then s else t` as a step, h being the proof of c, or of not c; without a name when no step needs it. Lean's `else ?_` has no words |
| `P by-by-contra: h`, `by-by-contra: h`, the same with `by-by-contra!:` | Mathlib's `by_contra h : P`, and without the P: the goal is false, called h |
| `P by-wlog: h`, `P by-wlog!: h` | P can be assumed, called h; `generalizing[ x ]` and `with[ H ]` can stand behind it |
| `x h by-match-with` | then `\| p q => steps` for each case with its patterns, and `by-end`; `x equation: h` keeps the equation, as below |
| `by-first` | then `\| steps` for each attempt, and `by-end`: the first that works |
| `n T by-lift`, `n T h by-lift-using` | Lean's `lift n to T` and `lift n to T using h`; `with[ m hm ]` behind it for the names |
| `2 by-on-goal ... by-end`, `2 4 by-slice-lhs ... by-end`, `by-slice-rhs` | steps for the second goal alone, as by `on_goal 2 =>`; steps on the second to the fourth arrow of a composition, as by `slice_lhs 2 4 =>` |
| `1 by-ext: x`, `1 by-ext[ x y ]`, `1 by-ext` | the number says how deep: Lean's `ext x : 1` |
| `by-conv`, `by-conv-lhs`, `by-conv-rhs`, each with `-at: h` too; `p by-conv-in` | with steps up to `by-end` that change a part of the goal, of h, or what looks like p. Some of these steps: `1 by-arg`, `by-enter[ 1 x 2 ]`, `by-lhs`, `by-rw[ h ]` |
| `add[ simp a b ]`, `erase[ simp a ]` | behind `by-aesop`: rules for this step, Lean's `(add simp [a, b])`. Words say what a rule is (`safe`, `norm`, `unsafe`, `simp`, `apply`, `unfold`, `forward`, `cases`, `50%` and the others of aesop), its names follow; where such a word stands behind a name, the next rule begins: `add[ 50% apply h safe And.intro ]`. Names in brackets of their own are Lean's `simp [a, b]`: `add[ simp [ a b ] ]`; without the brackets they are read the same, and `convert` writes the brackets where Lean's text has them |
| `100 setting: maxSteps`, `disch[ by-positivity ]` | inside the list of a step: Lean's `simp (maxSteps := 100)` and `simp (disch := positivity)`; `disch[ ]` takes steps, and `discharger[ ]` is the same with Lean's longer word |
| `by-clear-except[ h ]` | Lean's `clear * - h`; the brackets can be empty |
| `by-exacts[ a b ]`, `by-use[ a b ]`, `by-exists[ a b ]` | a list of values |
| `by-parens` | with steps up to `by-end`: Lean's `( ... )` around steps |
| `by-try` `by-all-goals` `by-any-goals` `by-repeat` `by-repeat'` `by-focus` `by-fail-if-success` `by-with-reducible` `by-with-unfolding-all` | with steps up to `by-end` |
| `by-next x =>`, `by-case: NAME x =>` | steps for the next goal, or the one of that name, with names for what it brings; up to `by-end` |
| `calc[ rel proof ... ]`, `by-calc[ rel proof ... ]` | a chain of relations each with its proof; `_` is the right side before. It can begin with a value alone: `calc[ a  _ b = h  _ c = k ]` |
| `by-lean[ ... ]lean` | steps in Lean's own text |

Some of these together:

```text
theorem small
  Nat explicit: n
  n 3 < explicit: h
  n 0 =  n 1 =  n 2 =  ∨ ∨
:= by
  n h by-match-with
  | 0 _ => by-simp
  | n 1 + h =>
    n 2 <  by by-omega by-end  by-have: hn
    by-first
    | by-omega
    | by-simp[ 100 setting: maxSteps  disch[ by-assumption ]  hn ]
    by-end
  by-end
end small
```

### By cases

A definition can have alternatives behind its statement, where `:=` would stand: `|`, the patterns, `=>`, the value. A pattern is written as a value is, `n 1 +` for Lean's
`n + 1`; several patterns stand side by side, and `| p | q => v` has one value for both. Here `x _ ::` is Lean's `x :: _`.

```text
def pred1
  Nat Nat →
| 0 => 0
| n 1 + => n
end pred1

theorem swap
  Prop implicit:[ p q ]
  p q ∧ q p ∧ →
:= var: << a b >> << b a >> fun
end swap

def first_or
  Nat List explicit: xs
  Nat explicit: d
  Nat
:= match[ xs | [ ] => d | x _ :: => x ]
end first_or
```

| Word | Stack | Meaning |
| --- | --- | --- |
| `\| p q => v` | | an alternative of a definition, of `by-fact`, of `field`, or inside the next two |
| `fun[ \| p => v ... ]` | `( -- v )` | a function by cases |
| `match[ x y \| p q => v ... ]` | `( -- v )` | x and y by cases; `x equation: h` in it keeps the equation, Lean's `match h : x with` |
| `var: << a b >>`, `var: tuple[ a b ]` | `( -- )` | opens a and b, the two parts of what the function is given, Lean's `fun ⟨a, b⟩` and `fun (a, b)`; `var: tuple[ ]` is `fun ()`; closed by `fun` |
| `var: struct[ field a field b := p .. ]` | `( -- )` | the parts of a structure by their names, Lean's `fun { a, b := p, .. }`: `field a` alone gives the part a the name a, `:=` gives it another name or a pattern p, and `..` leaves the other fields unnamed. The same stands wherever a pattern does, behind `let:=`, `do-let:=`, `for:` and `\|`. One field alone, without `..`, is written in full behind `var:` and `let:=`, `struct[ field a := a ]`: Lean's `fun { a } =>` is a function of a variable a that is not written, and no pattern |
| `termination-by n`, `termination-by[ x y ] x y +` | `( v -- )` | behind the value or the alternatives: what gets smaller with each call of the function by itself. The names in the brackets stand for the variables that the function takes behind its header |
| `termination-by-structural n`, `termination-by-structural[ x ] x` | `( v -- )` | the same, where Lean is to see it by the structure of n: Lean's `termination_by structural n` |
| `decreasing-by` and steps | | behind that: why it gets smaller, where Lean does not find it alone. `end NAME` ends the steps |

A name in a pattern is a variable, whatever else the library calls so, but for constructors and functions marked `@[match_pattern]`: these are what they are, as in Lean, also behind a field's `:=`: with `open[ Mode ]` and a constructor `Mode.fast`, `| fast =>` and `| struct[ field speed := fast .. ] =>` take the fast ones only. Behind `var:`, `let:=`, `for:` and their like such a name alone is a variable; one inside a pair or a structure Lean refuses there, as the other cases are missing. A variable takes no values. So in `| f some => f 5 $` f is the function that the pattern takes out of `some`, and `5 f` is refused there. The same holds for `var: << a b >>`. The names in a type that the pattern gives are none of them, and of a `~q( )` only what `$` takes in is one: behind `| y List Nat $ : some =>` stands `Nat List` as elsewhere. (In the pattern itself no name but a constructor takes a value.)

#### Every name that a text gives is asked of Lean

A word that gives a name promises that the name stands for what the word took. Lean can read it otherwise: in the pattern of an alternative `field fast` is the constructor `Mode.fast` where `Mode` is open, and `u by-obtain[ << fast >> ]` with a u that has no parts gives no name at all, silently. What stands behind would then mean another thing than the text says, and could prove another theorem.
So for each command that Lean accepts, its own record of the names is read, the one that an editor shows when the mouse is on a name, and the file is refused in two cases:

| Lean | Message, at the name |
| --- | --- |
| has a constant where the text gives a name or uses a given one | `field gives the name 'fast' here, and Lean reads the constant Mode.fast` |
| has a variable of that name that was there before the word of the text | `'h' is a variable by the words of the text, which by-obtain[ gives at 23:58, and Lean reads another one` |

Lean has a number of its own for each variable, and its record says which ones each goal knew before a step; so the second case needs no guess. Lean reads some places several times, for several goals (behind `<;>` and in `by-all-goals`) or for several patterns (`| p | q =>`). Each reading is asked about, and one that is otherwise is enough: `u by-rcases[ << << fast >> >> | fast ] <;> fast by-exact` is refused where the first goal has no part for the name. A name of one alternative only, the h of `[ h | h' ]`, is for that goal; in the other one an older h is meant, and right. Behind `by-clear[ h ]`, `by-subst[ h ]` and `by-revert[ h ]`, or `h by-clear`, the name is free for an older one, and behind a step that takes h apart too (`h by-rcases[ << a b >> ]`, `h by-obtain[ .. ]`, `h by-cases`).

A name that Lean has nowhere in its record is not refused: an alternative behind `by-first` that was not tried, a step for which no goal was left and the inside of a quotation are never looked at by Lean, and prove nothing. Some steps give names and do not tell Lean (`by-injection with[ h ]`, `by-wlog: h`, `by-split-ifs with[ h ]`); what stands behind them is asked all the same, and if such a step drops a name, an older one of that name is refused. Of a name without a type (`_ explicit: x`, which can be the x that is there already) only the first line of the table is asked. Of the names in a Lean text, which no word of the text gives, nothing is asked. A name alone in an alternative, `| fast =>`, or behind a field's `:=`, is what Lean makes of it, as said above, and is no such promise; nor is the label of a case, `| refl =>`, whatever hypothesis has that name too.

**Two cases are not found.** Both need a pattern with a name too many behind a step, and an older variable of the same name and a fitting type. So they can be in a proof, or in the value of a definition that is made by steps, and never in a statement:

- `p by-rcases[ << i >> ] h by-subst i.val by-exact`, where p has no part for the name i, and where a step then changes the type of the older i (here `a b = explicit: h` puts a for the b in `b Fin explicit: i`). Lean then makes the older i anew and does not say that it is the same one. `rfl` in the pattern does this too, and so does taking apart a value that the type of the older one names (`u by-rcases[ << m >> ]` with an older m whose type depends on u). The text reads as if p had given i.
- `by-constructor <;> by-rintro[ << << m >> >> | k ] <;> m by-exact`, one step for two goals, where the name stands in one alternative only: the value of one goal has a part m, that of the other (a Unit, say) has none, and there the older m is taken.

What you see: the text says that the pattern gives the name, and Lean uses the older variable. A theorem still says what its statement says, and its proof is checked. The value of a definition is another one than the text reads as; `lean[ #print f ]lean` behind it shows Lean's term and so which variable it takes. To be safe give a name in a pattern that nothing else has.

```text
def halvings
  Nat explicit: n
  Nat
:= n 2 < if: _  0  n 2 / halvings 1 +  then-else
termination-by n
decreasing-by
  by-omega
end halvings
```

### Fields

A structure is a record: named fields of given types, which are filled in all at once. Lean writes that as `where` with a line for each field, or as `{ s with a := 1 }` (the
record s with another a). For `twice` stand here, in Lean, the fields `start : Nat` and `next : Nat → Nat` of a structure `Rule`.

```text
def twice
  Rule
where
  field start := 1
  field next var: n := n n +
end twice

def later
  Rule
:= struct[ twice field start := 5 ]
end later
```

| Word | Stack | Meaning |
| --- | --- | --- |
| `where` | `( T -- )` | in the place of `:=`: fields follow, up to `end NAME` |
| `field NAME x y T := v` | | a field, with the variables of its value as in a header (`var: n`, `Nat explicit: n`) and its type, if they are there; alternatives can stand in the place of `:= v`; `:= private v` is Lean's, for a value whose names no other file sees |
| `field NAME` | | alone, behind `where` as in `struct[ ]`: it takes the value of what has that name |
| `struct[ s field a := 1 field b ]` | `( -- v )` | Lean's `{ s with a := 1, b }`; without s every field is given, but one that has a default may be left out and has it, which nothing tells; `field b` alone takes the value of the variable b. `..` as the last, `struct[ field a := 1 .. ]`, is Lean's `{ a := 1, .. }`: what is not given is left open, for Lean to find |

### Structures and classes

`structure` and `class` have the header of a definition; their fields are written with `field`, each with its type.

```text
structure Rule
  Type explicit: α
where
  /-- where it begins -/
  field start α
  field next α explicit: a  α := a
end Rule

class Steady
  Type explicit: α   α Inhabited instance: _
  extends[ α Rule ]
where
  field stays  start default =
end Steady

structure Even
  Nat explicit: n
  Prop
where
  field half  var: k  k k +  n =  ∃
end Even
```

| Word | Stack | Meaning |
| --- | --- | --- |
| `structure NAME`, `class NAME` | `( "name" -- )` | begins one; `end NAME` ends it, and there is no `:=` |
| `extends[ P Q ]` | `( T -- )` or `( -- )` | behind the variables and the type: it has the fields of P and Q too |
| `where` | `( T -- )` or `( -- )` | the fields follow; one without fields may leave it out |
| `field NAME x y T`, `field NAME x y T := v` | | a field with its variables and its type, and the value it has where none is given; a proof by steps can be that value. A `/-- -/` before it documents it; `@[ simp ]`, `protected` and `private` can stand there too |
| `T explicit: x`, `T explicit:[ x y ]`, `T v default: x`; `T implicit: x`; `C instance: h` | | behind `where`, in the place of `field`: a field in Lean's `( )`, `{ }`, `[ ]`, which says how the constructor takes it. `Nat 3 default:[ a b ]` is `(a b : Nat := 3)`; a field in `[ ]` has a name in Lean too |
| `constructor NAME` | | behind `where`, before the fields: the name of what makes one, Lean's `NAME ::` |

The fields behind it can name a field, which takes nothing there: `f 0 $`. Those of P and Q are for the reader names that it does not know, and take nothing either; if the
library has a function of that name, write `' NAME`.

### Inductive types

`inductive` has the header of a definition, and then its constructors, each with its variables and its type; a constructor of the type itself needs none. `where` before the
first is as in Lean, needed or not.

```text
inductive Tree
  Type explicit: α
  Type
where
  /-- nothing in it -/
  constructor leaf  α Tree
  constructor node  α Tree explicit: l  α explicit: a  α Tree explicit: r  α Tree
end Tree

inductive Light
where
  constructor red
  constructor green
deriving[ DecidableEq Repr ]
end Light
```

| Word | Stack | Meaning |
| --- | --- | --- |
| `inductive NAME` | `( "name" -- )` | begins one; `end NAME` ends it |
| `constructor NAME x y T` | | Lean's `\| NAME (x : ..) (y : ..) : T`. A `/-- -/` before it documents it |
| `deriving[ A B ]` | | the last before `end`, behind the constructors, the fields or the value: Lean's `deriving A, B` |

Inside it the type takes the variables of its header (`α Tree`); what its type takes besides, as the number of `Vec : Nat → Type`, is given with `$`. Constructors with a mark of
their own (`private`, an attribute) and `mutual` have no words yet.

### Signs that bind a variable

Mathlib's `⨆ i, f i` and `∑ x ∈ s, f x` are `∀ i, f i` with another sign, and are written like it: a word opens the variable, and the sign closes it.

| Lean | LeanForth |
| --- | --- |
| `⨆ i, f i` | `var: i  f i $  ⨆` |
| `⨆ i : T, f i` | `T explicit: i  f i $  ⨆` |
| `∑ i ∈ s, f i` | `s ∈: i  f i $  ∑` |
| `∑ i ∈ s with p i, f i` | `s ∈: i  p i $  with  f i $  ∑` |
| `∑ (i ∈ s) (j ∈ t), f i j` | `s ∈: i  t ∈: j  together  f i $ j $  ∑` |
| `∑' i, f i` | `var: i  f i $  ∑'` |
| `∀ᶠ x in l, p x` | `l var: x  p x $  ∀ᶠin_` |
| `∫ x in s, f x ∂μ` | `s μ var: x  f x $  ∫in_∂_` |

The word is Lean's sign without the variable, the comma and what stands behind it, with `_` for each other operand; those operands stand before the variable. The signs come with
the libraries that a file imports: the reader asks Lean for them. `together` makes one of the two newest variables, for one sign; two signs, `∑ ∑`, are another term of Lean's. `with` puts the value before it, a
condition, behind the newest variable.

A few notations of Mathlib are not named by their pattern in Lean; their words are `IsOpen[_]`, `IsClosed[_]`, `IsClopen[_]`, `closure[_]`, `Continuous[_,_]`, `𝓝[≠]_` (and `≥` `≤` `>` `<`),
`_=ᶠ[_]_`, `_≤ᶠ[_]_`, `_⟦_⟧`, `_→[_]_`, `_→ₑ[_]_` (and with `+`, `*`, `+*` before the bracket), `∘ₗ`, `≪≫ₗ`: Lean's sign with `_` for an operand, as everywhere.

### Names inside a term

```text
def larger
  Nat explicit:[ a b ]
  Nat
:= a b < if: _  b  a then-else
end larger

def fourfold
  Nat explicit: a
  Nat
:= a a + let:= x  x x + in
end fourfold

theorem both
  True True ∧
:= << ' trivial True show  by by-trivial by-end True show >>
end both
```

| Word | Stack | Meaning |
| --- | --- | --- |
| `p if: h  a b  then-else` | `( p -- v )` | Lean's `if h : p then a else b`; `_` for h where the proof has no name |
| `T e let: x  body in`, `e let:= x  body in` | `( T e -- v )`, `( e -- v )` | Lean's `let x : T := e; body`, and without the type |
| the same with `have:`, `haveI:`, `letI:`, each with `:=` too | | a fact inside a term; `_` is no name; a pair `<< a b >>` can stand for the name |
| `e T show` | `( e T -- v )` | Lean's `show T from e`, or `show T by ...` when e is `by ... by-end` |
| `e dsimp%` | `( e -- v )` | Mathlib's `dsimp% e` |
| `T inferInstanceAs` | `( T -- v )` | Lean's `inferInstanceAs <\| T` |
| `f $h $ x $  congr(_)` | `( v -- v )` | Mathlib's `congr(f $h x)`: `$h`, one token, is the proof h that is taken in; `h .symm $(_)` is `$(h.symm)` |
| `e :)` | `( e -- v )` | Lean's `(e :)`: e by its own type, not by what is expected at its place |
| `f MDiff_`, `n f CMDiff__` | `( v1 .. vk -- v )` | a notation of Lean that looks as a name does, with a `_` for each value: `MDiff f`, `CMDiff n f` |
| `x \|_\|`, `h mod_cast`, `l 0 _[_]!` | | notations by their pattern, as [above](#the-words): `\|x\|`, `mod_cast h`, `l[0]!` |
| `e \|>.f`, `e \|>.f[ a b ]` | `( e -- v )` | Lean's pipe: e is all that stands before it in the Lean text |

### Signs of your own

`notation`, `infixl`, `infixr`, `infix`, `prefix`, `postfix` and Mathlib's `notation3` make a new sign, as `:` makes a new word in Forth.

```text
section _
local notation "⟪" x ", " y "⟫" := x y + 2 * end notation
theorem doubled
  1 2 ⟪_,_⟫ 6 =
:= rfl
end doubled
local infixl :65 " ⊹ " := ' Nat.add end infixl
theorem joined
  1 2 ⊹ 3 =
:= rfl
end joined
end _
```

- **Between the command's name and `:=` stands the picture of the finished line, in Lean's order**: the signs in quotes, with their blanks, a name for each operand, and behind a
  `:` how tightly it binds. It is Lean's pattern token for token. A term in it, as Mathlib's
  `r:60:(scoped f => average volume f)` has one, is Lean text: such a command counts as mixed ([where the line is](#from-lean-to-leanforth)).
- **Behind `:=` stand Forth words** with those names as variables, then `end` and the command's name.
- The new word is the picture without the names, `_` for each operand: `⟪_,_⟫`. A sign between two operands is the sign alone: `⊹`.
- `local` and `scoped` stand before the command, and so does `scoped[ NAMESPACE ]`, Mathlib's `scoped[NAMESPACE]`, which can also stand before `attribute[`.
- A sign that looks as a name does, `notation "const" := ...`, is no name any more in the lines behind it, as in Lean, until its section ends.
- `syntax` has [words for programs](LF_PROGRAMS.md#commands). `macro`, `macro_rules` and `elab`, whose values are programs that make Lean text, have none: they stand between `lean[` and `]lean`.

### Other commands

| Word | Meaning |
| --- | --- |
| `C in D` | the command C for the next command D alone: `open Nat in theorem ...` |
| `alias a := ' b end a`, `alias[ a _ ] := ' b end alias` | another name; two names for the directions of an `↔`, `_` for none (`alias` comes with Mathlib's libraries) |
| `attribute[ simp ] a b end attribute` | gives a and b the attribute; `-simp` takes it away |
| `open[ A ] only[ b c ]`, `open[ A ] hiding[ b c ]`, `open-scoped[ A B ]` | Lean's `open A (b c)`, `open A hiding b c` and `open scoped A B` |
| `export[ A ] only[ b c ]` | Lean's `export A (b c)` |
| `initialize_simps_projections A`, `initialize_simps_projections[[ A (toFun → apply, -inv) ]]` | Mathlib's; between `[[` and `]]` in Lean's order |
| `recommended_spelling[[ "le" for "≤" in [LE.le] ]]`, `to_dual_name_hint[[ Top Bot ]]`, `extend_docs[[ A before "text" ]]`, `deprecated_module[[ (since := "2026-05-28") ]]` | Lean's and Mathlib's, between `[[` and `]]` in Lean's order: names and texts only |
| `grind_pattern[[ h => p, q ]]` | Lean's; p and q are terms in Lean text, so the command counts as mixed |
| `to_dual_insert_cast f := v end to_dual_insert_cast`, `to_dual_for f := v end to_dual_for` | Mathlib's `to_dual_insert_cast f := v` and `to_dual_for f := v`; v in Forth words |
| `#adaptation_note /-- text -/` | Mathlib's |
| `omit  α Foo instance: _  end omit`, `omit[ h k ]` | Lean's `omit [Foo α]` and `omit h k`; with `in` behind it for one command |
| `priority: 100 instance NAME ...` | Lean's `instance (priority := 100) NAME`; also `low`, `high` |
| `/-- text -/ add_decl_doc a` | Lean's: the comment documents a |
| `scoped`, `local` | before `instance`, as Lean has them (and before `priority:`) |
| `set_option a.b true`, `assert_not_exists[ A B ]`, `assert_not_imported[ A B ]` | Lean's |

An attribute with arguments has them in `[[ ... ]]`: `@[ simp[[ high ]] ]`, `to_additive[[ ( attr := simp ) ]]`, `stacks[[ 09G3 "first part" ]]`. One `[[ ... ]]` holds the arguments of one attribute: a comma that begins another one there is an error at its place. **What stands between `[[` and `]]` is Lean's own order of signs**, with the blanks that Lean's
text has, not a Forth order. Names, numbers and flags there are arguments of the word; a term or a step there is Lean text, and the command counts as mixed
([where the line is](#from-lean-to-leanforth)). A comment can stand there too: `to_additive[[ /-- the sum -/ ]]`.

**The signs of a namespace that is open for one command.** Behind `open A in` and `open-scoped[ A ] in` a sign of A binds as A says: with `scoped infixl :70 " ⊹ "` in A and `infixl :50 " ⊹ "` outside,
`1 2 + 3 ⊹` is (1 + 2) ⊹ 3 there too, and where the types allow both meanings Lean reports "Ambiguous term". Behind `open[ A ] only[ b ] in` and `open[ A ] hiding[ b ] in` the signs of A are not open, as in Lean; and no other command
that stands before an `in` (`namespace`, `variable`, `set_option`, `local infixl`, `attribute[ ]`, `export[ ]`, `universe`) changes how the words behind it are read.

**What a command says is what its words say**, whatever notations are open. Lean reads the text that your words make, and a notation of the file or of an import can take a sign, a `,` or a name in it for itself. So
LeanForth writes Lean's reading of the command back in words, as `convert` does, and compares: the same signs, names and numbers with the same values. If they differ, or if Lean cannot read the text, the command is
read once more with parentheses around each value of a sign. If that does not help, it is refused and you see both:

```
a.lf:12:9: error: Lean does not read this command as its words say it. The text:
  example 1 2 3 ⊹ + := ... end example
  Lean's reading, in words:
  example 1 2 + 3 ⊹ := ... end example
```

You can meet that

- with a sign that has another meaning in front of one value or as a value by itself, as `#` in `𝒜 r #` of Mathlib: Lean's `𝒜 # r` is the slice of 𝒜, or 𝒜 applied to the size `#r`. Lean
  keeps both readings and takes the one whose types fit, which need not be that of your words. Write `𝒜 r Finset.slice`. `convert` leaves such a command as Lean text; a text of before
  2026-12-31 that has the sign must be converted again;
- with a notation of your own that has a sign or keyword of Lean's in it, as `a:70 " with " b` or `a " , " b`, or the name of something: behind it Lean would read `∑ x ∈ s with p, f x`
  or `f foo x` in another way than your words say. Beside `local notation "E" := Nat` no variable can be called `E`. Open the notation only where you use it;
- with `→` or `×` behind a variable, when Lean reads no variable there: `_ explicit: a  p →` would be `(a) → p`, and `(a)` is a value for Lean. Give the variable its type;
- with `· 2 + 3 ⊹ parens`, when the guess was wrong: a pair of parentheses would end the function of `·`. Write it with `var: x` and `fun`.

Among what is not compared ([the whole list](../design/LEANFORTH_TEXT.md)) are these four. Where one of them stands in a statement, read the line `proved:` of the report: it shows what was accepted.

- Which variable or constant a name is, where Lean text, a form of the file or a `variable` command gives the name: behind `by-lean[ obtain ⟨f, h⟩ := h ]lean` the word `5 f` can be Lean's variable f and read like a function f of the library. The report names each such text, and under a declaration each name that `variable` added; write `f 5 $` there. `convert` itself writes `5 f` for such a name of `variable` (plan 9.4.10o): look for it in a file that it made.
- `lean[ ... ]lean`: Lean's grouping of what you wrote; only that it is one whole term is checked.
- What a sign means: `+` is what is open under `+`, as in Lean. If the file gives `=` a meaning of its own, `a b =` has that one; and a name for which a notation is open (`notation "foo" => 2`) is that notation.
- `macro_rules` and `elab_rules`: they can make something else of a sign after Lean has read it.

Behind `open Nat in` the names of `Nat` take their values as elsewhere: `n succ`. (Until 2026-12-30 they took none there. Convert a file again whose text has `open A in` and was made before. Mostly a value is then missing and the word is named; but in a list the old text can be read otherwise without a message: with `f` of A, which takes one value, `[ ' h f ]` was the list of h and f and is now the list of `f h`.) Behind `open[ Nat ] only[ succ ] in` and `open[ Nat ] hiding[ add ] in` they do not, since Lean reads that command only when it runs it: write `n Nat.succ`, or `' succ n $`.
A name of `variable` does not hide one of the library in the commands behind it: write `' NAME` when both exist.

## When something is wrong

Messages have the line and column of your text, and reading goes on behind the `end NAME` of the command, so one run shows several mistakes.

- *a value is missing: '+' takes 2, and 1 stand before it*; *this value is left over*: count the values of the names before that place. A name that is only to be
  named, as in a list of `by-simp[ ]`, wants a tick: `' Nat.add_zero`; the message says so too. A name that two
  opened namespaces have, with other counts, must be written in full.
- An error of Lean's (a type mismatch, an unknown name) is shown as Lean gives it, at the word it is about. When Lean's *parser* refuses the text that
  the words made, that text is shown below the message.

## From Lean to LeanForth

```text
$ bin/leanforth convert small.lean -o small.lf
...
accepted: 2 declarations and 1 more the elaborator made for them; refused: 0
imported constants: 1457 reached and checked in this run; the other 64515 were not reached and not checked
LeanForth file written, translated in full: small.lf
small.lf: 2 commands: 2 translated, 0 with a picture, 0 mixed, 0 still Lean; and 1 comments on the module
$ cat small.lf
import Init.Data.Nat.Basic
/-! Twice a number. -/

/-- Twice a number. -/
def double
  Nat explicit: n
  Nat
:= n n +
end double

\ used below
theorem double_pos
  Nat explicit: n
  0 n < explicit: h
  0 n double <
:= by
  by-unfold[ double ]
  by-omega
end double_pos
\ Made by bin/leanforth convert; SHA-256 of all before this line: SUM
```

**What has no words yet stays Lean's own text** between `lean[` and `]lean`: the smallest term or step that has no word, or the whole command. Such text is not translated,
and the last lines of the report say how much there is, with four names:

- **translated**: every part of the command stands in Forth words, with nothing between `lean[` and `]lean` and no term or step of Lean's in the two places below;
- **with a picture**: the command stands in Forth words, but a quotation in it, a piece of syntax that is data for a program, stands in Lean's order: `` `[[ tactic| abel ! ]] `` ([LF_PROGRAMS.md](LF_PROGRAMS.md#quotations));
- **mixed**: the command stands in Forth words with a Lean part inside;
- **still Lean**: the whole command stands as Lean text.

If `convert` itself fails at a command, that command too stays Lean text or gets a picture, and the other commands are written as ever. A line on the error output names the place:
`leanforth convert: 12:0: an internal fault (THROW -9) while the words of this command were written; it may stand as Lean text`. The text is right all the same, for what was written
was read back and compared; please report such a line. The report of a single file says how many there were; with `--json` the error output alone does, and with `--all` the line stands in what the file printed. (Without enough memory the run still ends with no text.)

A file is *translated in full* only when all its commands are translated; else the first line says *not fully translated*. (The header, `import` and `module`, is Lean's to read and
is no command.)

**Where the line is.** Two places take signs in Lean's own order: the arguments of an attribute, between `[[` and `]]`, and the pattern of a notation, before `:=`. What stands there
is an argument of the word, and the command is translated, when it is only names (also with a dot before them, `.default`, or `_` for none), numbers, texts in quotes, a comment, flags (`+simpRhs`) and
the attribute's or the notation's own signs and words: `simp[[ high ]]`, `to_additive[[ (attr := simp) foo ]]`, `simps[[ (rhsMd := .default) fst ]]`, `aesop[[ unsafe 20% apply ]]`.
It is Lean text, and the command is mixed, as soon as Lean's tree of it has a term or a step of any other kind, however small: `aesop[[ safe apply (pattern := (0 : Nat) < x + 1) ]]`,
`positivity[[ _ + _ ]]`, `fun_prop[[ (disch := assumption) ]]`. Lean's grammar decides: a term or a step is what its categories `term` and `tactic` list.

In a sample of 202 files from all of Mathlib
(28 December 2026) 8,697 of the 8,800 commands (98.8%) are translated, 62 (0.7%) are mixed and 41 (0.5%) are still Lean; 158 of the 202 files are translated in full.

Comments stay: `--` becomes `\`, and one inside a command goes on a line of its own, above the line that it stood in or behind, or before `end`.

`convert` is `elab` with the LeanForth file written beside: the options, the report on the Lean file and the exit status are [`elab`](ELAB.md)'s, and `elab -o FILE.lf FILE.lean` is the
same command. (With `--syntax`, `--env`, `--snapshot`, `--elab-data` or `--decl` it is the [older `convert`](CONVERT.md), whose text is another one.)

- **Each command is read back at once.** The text's reader and Lean's parser must make of it the tree that Lean has of the file's own command (Lean's
  `Syntax.structEq` for the tokens and names, and the same kinds of parts), with every pair of parentheses: the text has `parens` where the Lean file has a pair that Lean
  does not need. Six differences that mean the same are let through, and the report counts the commands that have one (`otherSigns`): the arrow of `fun`
  (`=>` or `↦`), the parentheses of variables of one type that stand alone behind `fun`, `∀` or `∃`, or of the only variable of a sign as `⨆`, a `<|` behind `inferInstanceAs`, `show T from by ...` for `show T by ...`, `;` or a new line between steps (`,` or a new line between fields, and a `,` behind the last), and parentheses in the patterns of `by-rcases[` and its like.
  None of them is let through where Lean keeps the text as data: in the default steps of a field or a variable, and in a `notation` or its like. Words that do not come back so are replaced by Lean's text of the whole
  command; where that fails too there is no text at all, and the line names the place. This says that the text holds the same commands, not
  that they mean the same: run it, and compare its constants with Lean's: `elab --compare FILE.olean FILE.lf`.
  In the proof of `f.eq_def` of a function by `termination_by` Lean notes the place of each recursive call in the file as a number, and the text has another place. The comparison counts a
  theorem that differs in nothing else as `equal but for a position note`, apart from the equal ones, and names the first five; the status stays 0 ([ELAB.md](ELAB.md)).
  Names that Lean makes up for variables without one hold numbers that depend on the characters of the text; the comparison counts constants that differ in nothing else as Lean's,
  and says how many they are.
- **No text is written** when Lean's parser reports an error, when the file holds a character that a text may not have (see above), or when the run stops early. The line says
  why; the status is 1 for an error of the parser and else 2 at least. A string literal that holds `]lean` cannot stand between `lean[` and `]lean`: when its command has no
  words, the whole file has no text. Declarations that the kernel refuses, or errors in a proof, do not prevent a text.
- What `#exit` cuts off in Lean is left out; a comment in the text and the report (`cutAtExit` with `--json`) say so.
- A file that the Lean file reads itself by a relative name (`include_str "x.txt"`) is looked for beside the text: put the text beside the Lean file, or the other file beside the text.
- Lean code that asks for its own place gets the place in the LeanForth text: `assert!` and `panic!` hold another line number, and with a macro that makes a number of its line
  a theorem can say another thing. The comparison above does not see that; `--compare` does.
- The message of `assert!` holds the text of its condition with the blanks of the file. A Lean part keeps those behind each token; a condition written otherwise than in the Lean file gives another message, and `--compare` says `different` of such a constant.
- The text of `FOLDER/A/B.lean` must be run as `FOLDER/A/B.lf`, from the same folder below it: a file with a `module` header has its module's name in its private names.
- **Your own texts are kept.** The last line of a text that `convert` wrote is a comment with the SHA-256 of all before it. An existing `FILE.lf` is written over only when that line
  is there and still right. Any other, one that you wrote or one that you changed, is kept: status 4 before anything runs (status 2, and no text, if it changed during the run). To
  write over it all the same give `--write-over`. To take a text over as yours there is nothing to do: the first change does it, and the line can go.
- **A text is written whole or not at all**, beside its place first and then renamed into it: a full disk or a stop leaves the old text as it was. A link that has the text's name is
  refused, also with `--write-over`: `convert` never writes through a link, which can lead to the Lean file itself, and never replaces one. Only what is no file but a
  stream is written to as it is, whatever its name: `convert FILE.lean -o /dev/stdout`, `/dev/null`, a pipe, or a link that leads to one.
- `-o FILE.lf` does not go with `--final`, and with `--kept` only for a list: `convert --kept --all LIST -o FOLDER` keeps the proofs of the imports for the next run.
- Lean's printer must be able to show every statement of the file, as `elab` prints them. If it cannot (a number written as 30,000 nested `Nat.succ`), `convert` says for which one and ends with status 5, as `elab` would, and writes no text.

Many files: `bin/leanforth convert --all LIST -o FOLDER` writes `FOLDER/A/B.lf` for each `A/B.lean` of the [list](ELAB.md#many-files-in-one-run), and makes the folders that are not
there, once every name of the list was found good; the report ends with these lines for each file, how many files are translated in full, and the sums. The files must be named below the current folder. A `.lf` file in the list is run and has no text written.

With `--json` a line has the field `text`: `file`, `written`, and `translatedInFull` (true or false), `commands`, `translated`, `withPicture`, `mixed`, `stillLean`, `comments`, `otherSigns` and, where `#exit` ends the file, `cutAtExit`; or the `reason`. The last line of a list has the sums and `filesTranslatedInFull`.

## Changes that an older text must be checked for

A text carries no version. What a word means has changed once in a way that can give an older text another meaning without an error; the report's line `proved:` shows the new one.

- 2026-12-31: a name whose argument with a default is left out, `def g (x : Nat) (k : Nat := 5) (y : Nat)`, takes only the values before that argument by itself; what stands behind it is given with `$`. In a list both readings are whole:
  `tuple[ 3 1 2 g ]` was Lean's `(3, g 1 2)`, where g took all that it must have, and is `(3, 1, g 2)` now. The same holds between `[ ]`, `![ ]` and `<< >>`, and for a value that Lean uses as a function by a coercion, `1 f 2 $`.
  Elsewhere a value is left over, and the text is refused. Write such calls with `$`, or convert the Lean file again.

## Not yet

Limits: Lean's own limit of nesting holds (a statement of 500 arrows is read, one of 2,000 is an error of Lean's: maximum recursion depth). A value of some
60,000 nested signs ends with status 5, and nothing of the file counts (plan 9.4.10g). Numbers nested deep in signs are slow in Lean itself.

Steps of other shapes than those above, functions behind `where` in a definition, `mutual`, `open A renaming b → c`, `macro`, `elab`, `do` blocks and commands that hold a program are written between `lean[` and `]lean` until they have words. As with `elab`, a file can hold Lean programs that run while it is read: do not run a stranger's file.
