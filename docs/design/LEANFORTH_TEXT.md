# Readable LeanForth text: a Lean file as Forth words, and back (design, 2026-12-22; brought up to date 2026-12-27)

Status: designed, reviewed once ([review and answers](../development/design-reviews/2026-12-22-leanforth-text.md)) and corrected; brought up to date on
2026-12-27 (sections 1 to 5 and 8 to 11), which nobody has reviewed yet; slice T1a is built on branch `tr-text`, not yet reviewed or merged (plan 9.4.10a). It details slice S3 of
[TRANSLATION_ROUTE.md](TRANSLATION_ROUTE.md) and replaces its part P5.
**Order (owner, 2026-12-27):** the conversion comes next, before LeanForth's own compile, and Mathlib is not run again by itself: section by section, each
file runs once as Lean's text and once as LeanForth text ([section 9](#9-mathlib-by-sections-as-lean-files-and-as-leanforth-files)).
**Look first at [three real files translated by hand](leanforth-text-examples.md).** Numbers are marked M (measured, appendix A), R (read), E
(estimated).

## 1. For the owner

**How far are we from "take a Lean program, translate it to LeanForth, prove it"?** The last third works: `bin/leanforth elab FILE.lean` runs Lean's
own elaborator as Forth words and our kernel checks the result ([ELAB.md](../user/ELAB.md)). Missing is the text in the middle: a writer (Lean to
LeanForth) and a reader (LeanForth back to what the elaborator takes). No tactic and no rule of Lean is written again; the first step, a small reader,
is about 350 lines (E).

**What you would see.** Lean, `double.lean`:

```lean
/-- Twice a number. -/
def double (n : Nat) : Nat := n + n

notation:65 a " ⊞ " b:66 => double a + b

theorem box_eq (a b : Nat) : a ⊞ b = 2 * a + b := by
  rw [double, Nat.two_mul]

theorem box_pos (a b : Nat) (h : 0 < b) : 0 < a ⊞ b :=
  Nat.lt_of_lt_of_le h (Nat.le_add_left b (double a))
```

LeanForth, `double.lf`, as `bin/leanforth convert double.lean -o double.lf` would write it:

```text
/-- Twice a number. -/
def double
  Nat explicit: n   Nat
:=  n n +
end double

notation:65  a s"  ⊞ " b:66  =>  a double b +  end notation

theorem box_eq
  Nat explicit:[ a b ]
  a b ⊞   2 a * b +   =
:= by
  by-rw[ ' double ' Nat.two_mul ]
end box_eq

theorem box_pos
  Nat explicit:[ a b ]   0 b <  explicit: h
  0  a b ⊞  <
:=  h   b a double Nat.le_add_left   Nat.lt_of_lt_of_le
end box_pos
```

`bin/leanforth elab double.lf` would report each verdict and, always, the statement that was proved, as the kernel holds it:

```text
box_pos: accepted; axioms: none
  proved: ∀ (a b : Nat), 0 < b → 0 < double a + b
```

The notation is gone there: Lean puts `double a + b` in its place while it reads the file, and that is what the kernel holds (pinned Lean prints the
same, M 2026-12-27). A notation for a single name with arguments (`a ⊞ b => double a b`) does come back as the sign when Lean prints; slice T1b
then adds what it stands for.

You edit the text and run it again: with `3 a *` in `box_eq` the rewriting fails (in Lean too, M), and the message names the line and column of
`Nat.two_mul` in *your* text.

**How to read it.** Values first, then the word that takes them. A library name takes as many values as it has explicit arguments (`double` one,
`Nat.lt_of_lt_of_le` two). `'` is Forth's tick: the name itself, not applied. The line `notation` makes the new word `⊞`, usable from the next line
on.

**Does this need another Forth interpreter?** The rule is Forth's own: take the next word between blanks; if it is in the word list, run it; if it is a
number, put it on the stack; else it is a name. Two things differ. The last case is no error: the name is looked up in Lean's libraries, and a library
name takes its values from the stack, as many as it has explicit arguments. And the loop around that rule is ours, a few lines, not Gforth's `INTERPRET`:
Lean asks for one command at a time, and Gforth would need a word made for each library name. The word list, the words and the data stack are plain Forth.

What does not look like reverse Polish is a *parsing word*: it takes the next words of the text itself, as Forth's `:`, `'`, `CONSTANT` and `(` do.

| Kind | Words | As in Forth |
| --- | --- | --- |
| take values from the stack, nothing from the text | library names, `+` `=` `<` `⊞` `→`, `$`, `fun` `∀` `∃` `∑`, `by-exact`, `:=` (the statement below it, if there is one) | `+`, `!` |
| take the next name from the text, no value | `theorem NAME`, `def NAME`, `' NAME`, `var: x`, `by-fact NAME`, `namespace NAME` | `:`, `'`, `VARIABLE` |
| take a value *and* the next name | `T explicit: x`, `T implicit: x`, `s ∈: x`, `T e by-have: h`, and `v end NAME`, which takes the proof or value | `5 CONSTANT x` |
| take the text up to a closing word | `explicit:[ a b ]` its names; `lean[ ... ]lean` Lean text, unread; `\` and `/- -/` comments | `(`, `s"` |
| two brackets that run what is between them | `[ 1 2 3 ]` collects the values put on the stack since `[`; `by ... by-end` the steps | `<# ... #>` |

So `Nat explicit: n` is `( T "n" -- )`, and `0 b <  explicit: h` puts a statement on the stack and names it `h`. The only lines that Forth words do not
read are the `import` lines at the top, which Lean reads itself.

**What do the words leave behind when they have run?** While a command is read, the stack holds *pieces of Lean text*, each with its place in your file: `n n +`
leaves one piece, `n + n`. `end double` takes the last one, and the stack is empty again. The whole command goes to Lean's parser and elaborator (Forth
words too, made from Lean's source), and LeanForth's kernel checks what they make of it. What stays is an entry in the *run's* library: a name, its type
and its value or proof. The next command can use it, as a Forth word can use the one defined before it. But it is no word of the Forth dictionary: you
cannot type `3 double` at a Forth prompt. (Lean's own `#eval` in the same file can compute with it, and what it needs for that is gone with the run too.)
Making a Forth word that stays from a definition is LeanForth's own compile, a later step. When the run ends the entries are gone and you keep the report
and your text. Lean text in `lean[ ... ]lean` leaves the same as words do.

**Three promises.**
1. *Nothing is guessed.* The writer reads each command back at once and compares it with Lean's own tree. What does not come back the same is written
   in Lean between `lean[` and `]lean`, and counted.
2. *Every file goes through* once the writer exists (T1b); what grows is the part in Forth words.
3. *Nothing here is trusted.* A mistake in the translation can make a proof fail or prove another statement, which the printed statement shows; it
   cannot make a false theorem accepted.

**What "accepted" does not protect against.** A file *written to deceive*: a Lean file can hold programs that run while it is read (`#eval`), and so
can `lean[ ... ]lean`. They run in the kernel's process and could change it ([ELAB.md](../user/ELAB.md) says the same of `elab`). For a stranger's
file, check the module file it leaves, in a run of its own. And no checker sees that a true statement is not the one you *meant*: read the line
`proved:`.

**What it does not give.** Lean metaprograms (macros, `do`; about 3% of the sampled commands, M) stay in Lean text at first. It is as slow as `elab`.

## 2. What is decided, and what contradicts

Kept as decided ([OWNER_DECISIONS.md](../project/OWNER_DECISIONS.md)): words run by Forth's interpreter with only LeanForth's word lists ([ADR
0017](../adr/0017-leanforth-syntax.md)); postfix terms, `:=`, `by-` (2026-11-12); a library name takes the explicit arguments its type shows
(2026-12-12); lists between bracket words, `{ }`, `<;>`, `by-end` (2026-11-22); proof steps are parsing words with closers (2026-11-25); Lean's own
code does the work (2026-12-18). Decisions that contradict each other or this page:

| | One says | The other says | Taken here |
| --- | --- | --- | --- |
| D1 | 2026-12-18, item 2: Lean's own parser reading the source is "not wanted" | 2026-12-23: Lean's parser, running as Forth words, reads both | settled: Lean's parser |
| D2 | 2026-12-18: "line by line", shown as one long line | ADR 0017: `end NAME`; 2026-11-22: "a more vertical structure is better" | one LeanForth *command* for each Lean command, closed, on as many lines as it needs |
| D3 | 2026-11-02: "words, not strings that are parsed" | here you write words, but each command becomes a string of Lean on the way and is parsed; `lean[ ... ]lean` is such a string in the text itself | allowed and counted (question 3, yes on 2026-12-27) |
| D4 | ADR 0017, answer 2: a proof file defines no words | 2026-12-18: a notation line adds a word | only Lean's notations and declarations make words; Forth's `:` stays out of reach |
| D5 | [FE2_TERMS.md](FE2_TERMS.md) rule 3: arguments counted after unfolding | 2026-12-12: as `#check` shows them | 2026-12-12 |
| D6 | `convert` writes `a == b` as `a b BEq.beq`, the macro's result | TRANSLATION_ROUTE 2b: the notation itself, `a b ==` | the notation: Lean's macros must see it |
| D7 | 2026-12-12: a variable takes its arguments too, `0 f` | here a local name takes none, `f 0 $` | `f 0 $` (question 2, yes on 2026-12-27) |
| D8 | 2026-11-22: `(` is Forth's comment everywhere | an earlier form of this page wrote `open[ A ( x y ) ]` | `open[ A ] only[ x y ]`; `(` stays a comment |
| D10 | ADR 0017, section 2: the text goes to Forth's own interpreter, a line at a time (`EVALUATE`) | Lean asks for one command at a time and must get the place back where it ended; and `EVALUATE` would need a Forth word made for every name of Mathlib that a text uses | the same rule in a loop of our own over the same tokens: a word of LeanForth's list is run, a number is a number, anything else is a name |
| D9 | 2026-11-22: LeanForth stops at the first error | Lean goes on and reports several | Lean's way; a change to today's `check` |

## 3. The words as a Forth programmer sees them

In the rows "built 2026-12-28" the owner's yes is to a page of pairs and the rules they follow; some spellings in these rows were not on that page and only follow its rules (listed in [OWNER_DECISIONS.md](../project/OWNER_DECISIONS.md), 2026-12-28).

| Word | Stack effect | What it does |
| --- | --- | --- |
| a library name | `( v1 ... vk -- v )` | applies it to its k explicit arguments |
| a local name, a number, `_`, `' NAME` | `( -- v )` | the value itself |
| `$` | `( f a -- v )` | one more argument |
| an infix sign `+ = ⊞ →` | `( a b -- v )` | |
| `.NAME` | `( v -- v )` | a field or a function of the value's type: `w List α : .length` |
| `:` | `( e T -- v )` | e, read at type T |
| `explicit: x`, `implicit: x`, `instance: x` | `( T "x" -- )` | opens a variable x of type T; with `[ x y ]` a group |
| `var: x` | `( "x" -- )` | opens x without a type, as `fun x =>` does; `var:[ x y ]` a group. (`_ explicit: x` is `fun (x) =>`, another tree) |
| `∈: x`, `<: x` | `( s "x" -- )` | opens x in s, x below s |
| `fun` `∀` `∃` `∑` | `( body -- v )` | closes the newest open variable or group; closers side by side make one sign of Lean's |
| `→` `×`, one value behind an open variable | `( body -- v )` | closes it too: `A explicit: a  a B $  →` is `(a : A) → B a` |
| `{_\|_}` `{_//_}` | `( body -- v )` | closes it as `{x \| p}`, `{x // p}` |
| `named: x` | `( v "x" -- v )` | an argument by its name, taken by the `$` behind it |
| `:=` | `( statement -- )` | all variables still open are the declaration's own |
| `[ ... ]` `<< ... >>` `set[ ... ]` `tuple[ ... ]` | `( -- v )` | takes every value written inside |
| `xs i _[_]`, `' .refl`, `Small.{u}` | | `xs[i]`; `.refl`, whose first part Lean finds; a name at its universes, one token (chosen in T1b, by the counts of `Mathlib/Logic`) |
| `by ... by-end` | `( -- v )` | a proof by steps |
| `t by-exact`, `T e by-have: h` | `( t -- )`, `( T e "h" -- )` | a step |
| `by-fact NAME T := e end NAME` | `( "name" -- )` | a step over several lines, written as a theorem is; `by-have:` stays for one line |
| <code>&#124; p q => v</code>, `fun[ ... ]`, `match[ x ... ]` | | alternatives: of a definition or fact in the place of `:=`, of a function, of values |
| `where`, `field NAME x := v`, `struct[ s field a := 1 ]` | | the fields of an instance or structure; `{ s with a := 1 }` |
| `structure NAME`, `class NAME`, `extends[ P Q ]`, `field NAME x T := v` | | structures: the header of a definition, then the fields with their types (built 2026-12-28; the owner's yes of that day: no new idea, `field` is the word of `where`, and `extends[ ]` takes values as every bracket does) |
| `var: i  f i $  ⨆`, `s ∈: i  f i $  ∑`, `l var: x  p x $  ∀ᶠin_`, `s μ var: x  f x $  ∫in_∂_` | `( body -- v )` | signs that bind a variable: Lean's sign without variable, comma and body, `_` for each other operand, which stands before the variable (built 2026-12-28; the owner's yes of that day: they read as `∀` does, and the word is found by rule, not from a list) |
| `s ∈: i  t ∈: j  together` | `( -- )` | the two newest variables stand behind one sign, `∑ (i ∈ s) (j ∈ t), f i j` (built 2026-12-28; the owner's yes of that day: a word that marks structure, needed because `∑ ∑` is another term) |
| `IsOpen[_]`, `Continuous[_,_]`, `𝓝[≠]_`, `_=ᶠ[_]_`, `_⟦_⟧`, `∘ₗ` | | notations whose name in Lean hides their pattern: a list of rows (built 2026-12-28; the owner's yes of that day: each is the sign as Lean prints it) |
| `p if: h  a b  then-else`, `T e let: x  body in`, `have:`, `e T show`, <code>e &#124;>.f</code> | `( ... -- v )` | Lean's terms of these names; `let:=` and `have:=` without a type; `_` or a pair `<< a b >>` for the name |
| `T e by-suffices: h`, `T e by-tfae-have: _`, `T e by-set: x`, `by-set:=`, `by-haveI:=`, `by-letI:=`, `T e haveI: x body in` | `( T e "h" -- )` | steps and terms that set something (built 2026-12-28; the owner's yes of that day: the rule of `by-have:`, with Lean's word in it) |
| `'_` | | in the place of a name: Lean's own `_`, where `_` alone says that there is none (built 2026-12-28; the owner's yes of that day: as `'*` is Lean's `*`; the two are different trees) |
| `with[ h ]`, `with[ <- h ]`, `h by-choose[ f hf ]`, `T h by-obtain[ p ]`, `e n by-NAME-using` | | names that a step gives; Lean's `choose`; a type before what is taken apart; a value and one behind `using` (built 2026-12-28; the owner's yes of that day: `with[ ]` is one word for all steps, as `at[ ]` is) |
| `priority: 100 instance NAME`, `scoped`, `local` | `( "n" -- )` | Lean's `instance (priority := 100) NAME` (built 2026-12-28; the owner's yes of that day: a word that reads the next one, before the command as the other marks are) |
| `T v default: x` | `( T v "x" -- )` | a variable with a value for calls that leave it out, `(x : T := v)` (built 2026-12-28; the owner's yes of that day: it stands where `explicit:` does, and says what it is for) |
| `omit  α Foo instance: _  end omit`, `omit[ h k ]`, `e by-simpa-using!` | | as `variable`, `include[ ]` and `by-simpa-using` (built 2026-12-28; the owner's yes of that day: no new idea) |
| `hy of[ y x = ]` in a pattern | | the type of a part of a pattern; the brackets end the values (built 2026-12-28; the owner's yes of that day: a pattern is read name by name, so what holds values needs brackets of its own) |
| `e equation: h` | `( e "h" -- e )` | Lean's `h : e` behind `cases`, `rcases`, `induction` (built 2026-12-28; the owner's yes of that day: a value, then a word that reads the next name) |
| `x h by-match-with`, `by-first`, then <code>&#124; ... => steps</code> and `by-end` | `( v1 .. vn -- )`, `( -- )` | Lean's `match x, h with` as a step, and `first` (built 2026-12-28; the owner's yes of that day: they are shaped as `by-cases-with` is) |
| `( p` <code>&#124;</code> `q )` in a pattern | | an "or" inside another "or" (built 2026-12-28; the owner's yes of that day: parentheses only group here, as in Lean) |
| `n T h by-lift-using`, `P by-wlog: h`, `P by-by-contra!: h`, `1 by-ext: x` | | values first, then the step and the name it gives (built 2026-12-28; the owner's yes of that day: the rules of `by-have:` and `by-NAME-using`) |
| `by-conv-rhs steps by-end`, `p by-conv-in`, `by-conv-at: h`, `1 by-arg`, `by-enter[ 1 x ]` | | Lean's `conv` (built 2026-12-28; the owner's yes of that day: `by-NAME` as for any tactic, and `by-end` closes the steps) |
| `100 setting: maxSteps`, `disch[ steps ]` | `( v "name" -- )`, `( -- )` | in a step's list, `(maxSteps := 100)` and `(disch := ...)` (built 2026-12-28; the owner's yes of that day: `setting:` is to a step what `named:` is to a function) |
| `by-clear-except[ h ]` | | `clear * - h` (built 2026-12-28; the owner's yes of that day: Lean's signs say nothing to a reader; the word says it) |
| `by-def NAME x T := v end NAME` | `( "name" -- )` | Lean's `let f (x : T) := v` as a step (built 2026-12-28; the owner's yes of that day: it is to `by-fact` what `def` is to `theorem`) |
| `h ↓` | `( v -- v )` | in a step's list, Lean's `↓h` (built 2026-12-28; the owner's yes of that day: as `h <-` is `← h`) |
| `2 by-nth-rw[ h ]` | `( n1 .. nk -- )` | numbers before a step with a list, Lean's `nth_rw 2 [h]` (built 2026-12-28; the owner's yes of that day: the rule of `2 by-exacts`: values first) |
| `inductive NAME`, `constructor NAME x T`, `deriving[ A B ]` | | inductive types: `constructor` stands where a structure has `field` (built 2026-12-28; the owner's yes of that day: Lean's bar already begins an alternative by its patterns, and `field` names something else) |
| `![ a b ]`, `K ⟮ x y ⟯` | `( -- v )`, `( K -- v )` | brackets of Mathlib (built 2026-12-28; the owner's yes of that day: the signs are Mathlib's, the values inside as in `[ ]`) |
| `T inferInstanceAs`, `$h` and `e $(_)` in `congr(_)`, <code>&#124;_&#124;</code>, `mod_cast`, `fast_instance%`, `_[_]!` | `( v -- v )` | terms of Lean and Mathlib by their own signs (built 2026-12-28; the owner's yes of that day: only `$h` is new, and it is Lean's own token) |
| `C in D`, `alias a := ' b end a`, `attribute[ simp ] a end attribute` | | commands. The arguments of an attribute, `simp[[ high ]]`, stay in Lean's own order |
| `'_ explicit: k` |  | Lean's `(k : _)`, a type that Lean finds (built 2026-12-28; the owner's yes of that day: `'_` is Lean's own `_` already behind `by-have:`; `_` alone says that no type is given) |
| `s ∈: i  p  with` | `( p -- )` | a condition behind the newest variable, `∑ i ∈ s with p` (built 2026-12-28; the owner's yes of that day: Lean's word, behind its value as every word) |
| `var: tuple[ a b ]` | `( -- )` | the parts of a pair named, `fun (a, b) =>`, as `<< a b >>` is `⟨a, b⟩` (built 2026-12-28; the owner's yes of that day: `tuple[ ]` is the word for the value already) |
| `Σ` `Σ'`, `e dsimp%` | `( v -- v )` | by Lean's own signs (built 2026-12-28; the owner's yes of that day: no new idea) |
| `with[ x hx ]  e by-using` | `( e -- )` | `filter_upwards [h] with x hx using e`: e can name x and hx (built 2026-12-28; the owner's yes of that day: a value, then the word; before `with[` the names of e would not be there yet) |
| `termination-by n`, `termination-by[ x y ] v`, `decreasing-by steps` |  | behind the value of a function that calls itself: what gets smaller, and why (built 2026-12-28; the owner's yes of that day: Lean's words, with `-` for `_` as in `by-`) |
| `theorem NAME.{u, v}`, `NAME.{u, v}` |  | universes, one word up to the `}` (built 2026-12-28; the owner's yes of that day: as Lean has it) |
| `open[ A ] hiding[ b c ]`, `export[ A ] only[ b c ]` |  | as `open[ A ] only[ b c ]` (built 2026-12-28; the owner's yes of that day: no new idea) |
| `initialize_simps_projections[[ A (toFun → apply) ]]`, `#adaptation_note /-- ... -/` |  | commands of Mathlib (built 2026-12-28; the owner's yes of that day: between `[[ ]]` stands Lean's order, as for attributes) |
| `@[ simp ] field x T`, `protected field x T` |  | what stands before a field (built 2026-12-28; the owner's yes of that day: as before a declaration) |
| `u v max Type`, `u 1 + Type`, `1 Type` | `( u -- v )` | universes (built 2026-12-28; the owner's yes of that day: the values of `Type` stand before it, as `u Type` has them already) |
| `by-aesop add[ 50% apply h simp a b ]` | | aesop's `(add 50% apply h, simp [a, b])` (built 2026-12-28; the owner's yes of that day: words that say what a rule is and names behind them, as Lean has them; what a rule is takes no value, so there is nothing to put in front) |
| `x by-induction-with f y $ by-using` | | an eliminator with arguments (built 2026-12-28; no new word: `by-using` was there) |
| `a b by-rcases[ << p q >> ]`, `by-replace h ... end h`, `\| a x => ?_` | | several values taken apart, `replace` with variables, a case left open (built 2026-12-28; the owner's yes of that day: forms that were there, for one thing more) |
| `2 by-on-goal ... by-end`, `2 4 by-slice-lhs ... by-end` | | Lean's `on_goal 2 => ...`, `slice_lhs 2 4 => ...` (built 2026-12-28; the owner's yes of that day: numbers before the word, as `2 by-nth-rw[`, and steps up to `by-end`, as every block) |
| `s <;>[ t u ]` | | Mathlib's `s <;> [t; u]`, a step for each goal (built 2026-12-28; the owner's yes of that day: a list between brackets as every other; a step ends by itself, so nothing stands between two) |
| `f MDiff_`, `e :)`, `Π`, `2.5`, `1 by-congr with[ l ]`, `P by-wlog!: h`, `h by-apply at[ k ]` | | more of Lean's and Mathlib's own signs and steps (built 2026-12-28; the owner's yes of that day: no new idea; `_` in a sign's word stands for a value, as before) |
| `calc[ a  _ b = h ]` | | a chain that begins with a value (built 2026-12-28; the owner's yes of that day: the brackets hold pairs, and one value more is where the chain begins) |
| `where constructor NAME field ...` | | Lean's `NAME ::` of a structure (built 2026-12-28; the owner's yes of that day: the word of inductive types, for the same thing) |
| `parens`, `apart` | `( v -- v )` | keeps a pair of parentheses; keeps `fun x => fun y =>` from becoming `fun x y =>` |

### Asked for by `Mathlib/Order` (built 2026-12-29)

What stayed Lean text there and needed a spelling (section 9). The first count is that of the Lean parts in the section's texts, the second a text search in all of Mathlib, by lines, so only a size.
**What the owner decided** (2026-12-29): yes to the table of twelve rows. Two things are not as in that table. They were decided afterwards by the coordinating agent, are told to the owner,
were not shown to the owner one by one, and can still be changed: the row marked (a), and the two rows marked (b), which were not in it.

| Lean | LeanForth | Order | Mathlib |
| --- | --- | --- | --- |
| `grind [= f, → h]` | `by-grind[ ' f [=] ' h [→] ]`: the mark behind its name, in the brackets that Lean's messages give it, since `=` alone would take two values. `[cases eager]` and `!f` have no word | 42 | 43 and more over several lines |
| a field in brackets, `(x : A)`, `{x : A}`, `[h : C x]`, `(x : A := v)` | the words of a header: `A explicit: x`, `A implicit: x`, `C x $ instance: h`, `A v default: x`. (The table had `[C x]` without a name, `instance: _`; Lean's grammar has no such field, so that there is always a name.) | 25 | not counted |
| `@fun a b => e` | `var:[ a b ] e @fun` | 21 | 166 |
| `to_dual_insert_cast f := v`, `to_dual_for f := v` | `to_dual_insert_cast f := v end to_dual_insert_cast` | 30 | 70 |
| `recommended_spelling "le" for "≤" in [LE.le]`, `to_dual_name_hint A B`, `extend_docs A before "..."` | the command's words in Lean's order, `recommended_spelling[[ ... ]]`, as `initialize_simps_projections[[ ]]` | 27 | 66 |
| `grind_pattern h => p, q` | `grind_pattern[[ h => p, q ]]`, mixed, for its terms are Lean text | 13 | 74 |
| `if h : c then s else t` as a step | `c by-if: h { s } else { t }` | 7 | not counted |
| `aesop (add simp [a, b])` | `add[ simp [ a b ] ]`: `by-aesop[ add[ simp a simp b ] ]` is another tree | 6 | 112 |
| the patterns `@⟨a, b⟩` | `@<< a b >>` | 6 | 39 |
| (a) `{(a, b) : T \| p}` | `T explicit: tuple[ a b ] p {_\|_}`, as `T explicit: x p {_\|_}`. The table that the owner approved had `T var: tuple[ a b ] p {_\|_}`: it could not be built, because `var:` takes no value, so a value to its left would belong to something else | 10 | 21 |
| a field alone behind `where`, `le_total`, which takes the value of that name | `field le_total`, as in `struct[ ]` | 3 | not counted |
| `{ x := a, .. }` | `struct[ field x := a .. ]` | 4 | 82 |
| (b) `if c then s else t` as a step | `c by-if { s } else { t }`, without a name | | not counted |
| (b) `deprecated_module (since := "2026-05-28")` | `deprecated_module[[ (since := "2026-05-28") ]]`, as `recommended_spelling[[ ]]`. In `Mathlib/Data` whole folders hold nothing else (`Data/Real`: 11 files) | | 166 files |

A `,` behind the last field of `{ a := 1, }` means nothing in Lean; the comparison of the trees lets it differ (`src/text/same.fs`).

### Commands that define a sign

(Written 2026-12-28, before they were built; built the same day as it stands here; the owner's yes of that day.) `notation` and its like are defining words: each makes a word that the text behind it can use.
Three of Mathlib's, and the word that each one makes:

| Lean | LeanForth | then used as |
| --- | --- | --- |
| `local notation "⟪" x ", " y "⟫" => inner 𝕜 x y` | `local notation "⟪" x ", " y "⟫" := 𝕜 x y inner end notation` | `u v ⟪_,_⟫` |
| `scoped[MvFunctor] infixr:100 " <$$> " => MvFunctor.map` | `scoped[ MvFunctor ] infixr :100 " <$$> " := ' MvFunctor.map end infixr` | `f x <$$>` |
| `notation3 "⨍⁻ " (...) ", " r:60:(scoped f => f) " ∂" μ:70 => laverage μ r` | `notation3 "⨍⁻ " (...) ", " r:60:(scoped f => f) " ∂" μ:70 := μ r laverage end notation3` | `μ var: x  f x $  ⨍⁻∂_` |

- **Between the name of the command and `:=` stands Lean's own pattern, token for token.** It is a picture of what Lean's parser is to accept: the signs with their blanks
  in quotes, a name for each operand, and behind a `:` how tightly it binds. It has an order of its own, that of the finished line, and no value is computed in it, so there
  is nothing to turn round. As with an attribute's arguments in `[[ ]]`, a pattern of signs, names and numbers does not make the command mixed, a term in it does (section 9), and the pages say that it is in Lean's order.
- **Behind `:=` everything is Forth words as anywhere else**, with the pattern's operands as variables; `end` repeats the command's name, as `end alias` does.
- `scoped[ NAMESPACE ]` stands before such a command, or before `attribute[`, as `local` and `scoped` do.
- The word that the text uses then is not written in the definition: it follows from the pattern by the rule of section 4, the signs with `_` for each operand. Lean's
  grammar is asked for it after the command has run, so a wrong pattern is refused where the word is used, or by Lean at its place.

Recommendation: yes. The other way, a pattern in Forth words (`"⟪" operand: x ", " operand: y "⟫"`), is longer, says the same, and would have to follow Lean's grammar of
patterns sign by sign.

A sign that looks as a name does (`notation "const" := ...`, `σ`) is a sign for Lean from then on, whatever library name is spelled so. The reader notes such signs as it reads their
commands (`rd-own-signs` in `src/text/read.fs`) and asks Lean's grammar at each use whether the notation is still open.

**`syntax`, `macro`, `macro_rules`, `elab` stay Lean text.** Their pattern is in Lean's language for grammars (`(ppSpace colGt term)?`), and what stands behind it is a
program whose values are pieces of Lean text, `` `(tactic| simp [$h]) ``: Forth words for these pieces would describe Lean's order, not a Forth programmer's. In the 201
files these are 12 commands (`syntax` 5, `macro_rules` 3, `elab` 3, `macro` 1), in all of Mathlib about 780 lines begin so (`elab` 273, `syntax` 265, `macro` 152,
`macro_rules` 89; a text count), most of them in `Mathlib/Tactic`.

`_` has four uses: a hole in a term, "no type given" before a binder word, an operand's place in a sign's name, and the unnamed `section _`. `Type`
takes a value only when that value is a level, `u Type` (today's rule); `Type 1` is written `lean[ Type 1 ]lean`. `;` only records Lean's `;`: who
writes by hand never needs it.

## 4. The rules of the text

**The argument rule**, the same in every example:

1. *A library name*, or one declared earlier in the file, takes as many values as its type shows explicit arguments, `variable`s included. Arguments
   with a default (`x := 3`) do not count, nor do those behind one, which Lean would give to it (2026-12-31); give them with `' NAME  v named: x $`.
2. *The name being declared* takes the explicit arguments of its own header as written, without the file's `variable`s, which Lean does not pass
   inside the body: in `inductive List`, `α List`; in a recursive theorem its own three numbers. In `mutual` all headers are read before the bodies.
3. *Everything else takes nothing:* a variable, a hypothesis, a name Lean will add by itself, and any name with a field after it (`h.symm`,
   `norm_pos_iff.mpr`). `$` applies it.
4. Too few arguments in the Lean text: `' NAME a $`. Too many: `a NAME b $`. The writer puts `'` before a library name exactly when it would otherwise
   take something.
5. The reader follows the names that binders, patterns, `have`, `intro`, `obtain`, `induction` and case lines make. A local name hides a library name.
   A name that two opened namespaces give, with different counts, is an error that asks for the full name.

**Commands** say where they end:

| Lean | LeanForth |
| --- | --- |
| `theorem` `lemma` `def` `abbrev` `opaque` `axiom` `instance` `inductive` `structure` `class`, with a name | `theorem NAME` binders, type, `:=` value (or `:= by` steps, `where` fields, or `\| patterns => value` lines), `end NAME` |
| a field of a class, structure or instance | `field NAME` binders, type, `:=` value, up to the next `field` or `end` |
| no name; `example`, `notation`, `infixl`, `variable`, `mutual` | the same, closed by its own word: `end instance`, `end example`, `end notation`, `end variable`, `end mutual` |
| `namespace N`, `section N`, `end N`, `open N`, `universe u` | the same; the unnamed `section` and `end` are `section _` and `end _` |
| `open A B`, `open A (x y)`, `attribute [simp] a b` | `open[ A B ]`, `open[ A ] only[ x y ]`, `attribute[ simp ] a b end attribute` |
| `@[simp, gcongr]`, `protected`, `deriving A, B` | `@[ simp gcongr ]`, the same words before the declaration, `deriving[ A B ]` |
| `theorem t.{u v}`; `#check t`; `set_option o v`, `... in` | `theorem t  universe u universe v`; `t #check`; the same tokens in Lean's order |
| the header: `module`, `prelude`, `import` lines | Lean's own, unchanged. Before the first command only `/- -/` comments: Lean reads the header itself and does not know `\`; a `\` there is refused with a message that says so |
| `macro`, `syntax`, `macro_rules`, `elab`, `simproc`, `do` blocks | `lean[ ... ]lean` until slice T7 |

**Terms and steps**

- **What stands open** (settled in T1b): a binder word leaves the stack below it out of reach until its closer; so do `[`, `set[`, `tuple[` and `<<`. A sign that
  finds one value there and an open variable below it is a dependent arrow; with two values it is the ordinary one.
- **Signs.** A sign between or after its operands is its own word: `a b +`, `x ⁻¹`, `n !`. Every other notation is named by its pattern, `_` for each
  operand: `x -_`, `b !_`, `x ‖_‖`, `a b n _≡_[MOD_]`, `xs i _[_]`; `¬` stays as today. The pattern form always works; it is used when a sign has two
  readings in the file, or is a word of LeanForth's text (`\ $ | ' : ;`): `s t _\_`. All come from the grammar, not from a list we keep.
- **Binders:** section 3. `var: x` where Lean gives no type (`_ implicit: x` in braces); `C instance: _` for `[C]`; `var: n   p n $   {_|_}` is `{n | p n}`. ASCII
  forms stay words of their own: `->`, `<=`.
- **Steps.** Every spelling of [LANGUAGE_REFERENCE.md](../user/LANGUAGE_REFERENCE.md) part D stays. `{ ... }` is Lean's bullet `·`; Lean's own braces
  stay Lean text. Chains are `calc[ relation proof ... ]` and `by-calc[ ]`. A tactic without a word gets one from the grammar by its shape: alone
  (`by-positivity`), one term (`t by-use`), one list (`by-nlinarith[ ... ]`), each with `at[ ... ]`; anything else in Lean's order between double
  brackets, `by-gcongr[[ with x ]]`, a form that is always read.
- **`lean[ ... ]lean`** stands for one command, one step or one term, and holds exactly one; two commands in it are an error. It ends at the first
  word `]lean`. The writer takes the smallest piece that will do. So stay, until T2: `conv`, `fun` with patterns, `|>.`. (`(· + ·)` is `· · + parens` since T1b.) The report counts
  commands that hold Lean text *and* the share of tokens in it.
- **Names** are Lean's bytes (UTF-8), case distinct; `«a b»` is read to its `»`. Characters that only look blank are refused. A name that mixes
  alphabets (a Cyrillic `а` in a Latin word) gets a warning.
- **Comments:** `--` becomes `\`; `/- -/`, `/-- -/` and `/-! -/` stay, as words that read to their end. Doc comments are part of Lean's tree and come
  back exactly; of the others only the text is kept. Layout means nothing otherwise.
- **Layout, as `convert` writes it** (review M4). A term stays in its line when it fits and does not end with more than two closing words in a row, or is at
  most 40 characters long. Else each part has a line: inside words that open and close two columns further in, the closing word below its opener, a sign behind its last
  operand or, if that took several lines, below it; a name before its arguments, each with its `$`. So a long term reads from top to bottom.

## 5. The way back: words that make Lean's text

The design of 2026-12-18 had each word build a node of Lean's tree. Here **each word makes a piece of Lean's text, and Lean's own parser builds the
tree.** A word must then know the order of its tokens and where no blank may stand, not the exact shape of its node (459 kinds in 11 files, M); signs
with two readings come right by themselves; a user's mistake gets Lean's own "expected term"; and the text that comes out can be given to pinned Lean
as an independent test. (Since 2026-12-30 Lean's reading is also written back in words and compared: "What Lean read, back in words" below.) The price is that blanks, layout and parentheses must be right. That was measured first (appendix A): the tokens of 3,138
commands, laid out again by one simple rule, gave the same tree in 3,115 cases (99.3%, M). **Some differences are silent**: `xs [i]` for `xs[i]` is
another tree and no error. So the rows say where no blank may stand, and the writer always compares.

**A value** on the stack is a piece: its tokens, each with its place in the LeanForth text; how tightly it binds; whether its right end is open, as in
`fun x => x`. **Parentheses** are put in by one word, `needs-parens?`, by Lean's own two rules (`PrettyPrinter/Parenthesizer.lean`:35-55). Raw Lean text gets none.
A pair that Lean would not need, as in `(x / y) % z`, is written `parens` in the text and compared as everything else (since the review of 2026-12-27; before it such pairs were dropped, and `(f) x`,
which gives f its default and implicit arguments first, came out as `f x`, another term). [What the comparison does not see](#what-the-comparison-does-not-see) lists the rest.

**The hook.** Lean's loop asks for one command at a time: `Lean.Parser.parseCommand`, called in `Lean/Language/Lean.lean`:601 with the environment,
namespace and options of that moment. In the seed it is a function of its own, never merged into its callers (R, by the review). Ours is put
into its record when the seeds are loaded, before the program is sealed (`load-bind`), and keeps Lean's beside it. It looks at the ending of the file's name, which Lean hands it with
each call: for `.lf` ours reads one command, any other file goes straight to Lean's. So one run can hold files of both kinds, and `elab --all LIST` needs
nothing new. For `convert` ours runs after Lean's. The loop, the kernel and `--json` stay as they are.
**Tried on 2026-12-27 (M):** each line of a small `.lf` file was handed to Lean's parser as a text of its own, and the place in the file given back: a definition, a
notation and a theorem that uses the notation were all accepted. The hook holds; the second way (risk 3) is not needed. Four duties:

1. *All of it is used.* After the call Lean's parser must stand at the end of the text, with one command made; else an error at the first token left.
2. *Places.* Lean takes a node's range from its first and last token. In postfix these are out of order: `h (g x)` is `x g h`, and the range would end
   before it begins. So each node is given its own span, from its leftmost to its rightmost token in the `.lf` text, which Lean reads before its
   children's (`getHeadInfo?`, `Init/Prelude.lean`:5410).
3. *Parse errors* carry a line and column of the made text and no tree: the table of places turns them back. When the message speaks of a sign you
   never wrote, it adds "in the Lean text made from this line:" and shows that line.
4. *After an error* the reader goes on behind the command's closer.

**If a library changes** a name's number of arguments: outside brackets an old text ends with a value too many or too few, an error at that
declaration. *Inside a bracket list it can change the meaning without an error:* `[ 1 2 f ]` is `[1, f 2]` or `[f 1 2]`, and Lean accepts both (M). In
a proof the kernel makes that harmless; in a statement only the printed statement shows it.

**The printed statement** is therefore not an option. For every `.lf` file each verdict is followed by the statement as the kernel holds it, in Lean's
notation, with every variable. It begins with `proved:` for a theorem that rests on allowed axioms only, `states:` for one that is NOT PROVED or taken on trust, `type:`
for a definition. A variable that the header does not declare is named, since Lean takes an undeclared letter as a new variable unless told otherwise (M).

*How it is printed* (`src/cli/statement.fs`; corrected 2026-12-27 after the [review of T1a](../development/forth-reviews/2026-12-27-leanforth-text-t1a.md)). Lean's own printer
runs in an Environment that LeanForth puts together of two parts: the kernel Environment as it was before the file's first command, with the *constants* of the
finished file in place of its own (`Lean.Environment.ofKernelEnv`). A file's notations, macros, unexpanders, delaborators and scoped options are entries of the
Environment's extensions, not constants; none of the file's are in there, so none acts on the line. The type itself is that of the constant which the report judges.
Printed over the file's own Environment, as T1a first did, `2 3 +` under a notation that reads `+` as a product showed as `2 + 3 = 6`, and `1 1 =` under an unexpander
for `=` as Fermat's theorem (both M); they show as `Nat.mul 2 3 = 6` and `1 = 1`. The options are the command line's, and after them those that leave nothing out (`pp.deepTerms`, `pp.proofs`,
`pp.maxSteps`, `pp.coercions.types`); options that code of the file left in the term itself are taken out. What Lean's custom hides (implicit arguments, instances) is told by name when the file made it: the constants of the file that the type uses.

*What Lean hides and nobody made* (`src/cli/hidden.fs`; added 2026-12-27 after the review's second look, where `2 2 +  5 =` printed `2 + 2 = 5` for an addition put together in a notation). Lean leaves out instances and implicit
arguments because its elaborator would find the same again; a notation can put in others. Three questions are asked of each type: does it use a constant that gives a type class and is no
declared instance of the imports; does it fail Lean's own check of a term (`Lean.Meta.check`) at the level at which the elaborator compares implicit arguments; has it a number that is no `Nat`. The first
two are answered with `pp.explicit`, the third with `pp.numericTypes`. The second was not in the review: the order of the dual of `Nat`, a declared instance, on two numbers of `Nat` passes the first. Not asked: which of two declared instances of one class and type it is.

*Nothing is passed over.* Each word of the text must be a token of Lean's tree and each `lean[ ... ]lean` one node of it (so no comment or bracket of a Lean text
reaches past its end); a command that ends Lean's reading is refused; and each `theorem` and `def` that was read must be a constant at the end, since a macro of the file
may have made another command of it. Where one of these fails the file is refused, at its place.

*What can change the meaning of the words behind it is named* (added 2026-12-28 after the second look at the converter, where an attribute, `@[ macro[[ ... ]] ]`, made `+` a product in words
alone, and the count of Lean texts was 0). The reader notes each word that can: a Lean text; `open`, `open[`, `open-scoped[`, `namespace`; `set_option`; each attribute that does not stand in a
short list of those that change no word (`quiet` in `src/text/rows.fs`), and one that another attribute gives behind `attr`. An unknown attribute counts. The report has one line with each such word, its number and the first place; `--json` has every place.
Two things are asked of the tree that Lean's parser made (`src/text/met.fs`, after the third look): each attribute in it must begin where the reader read one, else the text is refused at that place (`simp[[ , macro x ]]` is two); and each token of Lean's that runs a program of the file
(`program` in `src/text/rows.fs`: `run_tac`, `by_elab`, `eval%`, `autoParam` and such) is named, whatever way of writing led to it. A list of words has gaps, so Lean's own tables are asked too (`src/cli/lean-tables.fs`):
the Environment before each command is at hand in the hook, and a table that something else holds is never changed in place, so a changed table is another object. The hook holds nine of them (macros; term, command and tactic elaborators; delaborators, unexpanders;
the parser's; aliases; default instances) and compares addresses, which costs nothing to speak of and finds `local` changes too. Only a command without a named word is told; an `end` brings older tables back and is passed over.
Not in it: what the file declares (an instance, a name that hides another), which the lines below a statement tell. A new word of the text that can change syntax, notations, elaborators or options must call `act+` in the reader.

### What "round trip" means, and its test

| Level | Claim | Test |
| --- | --- | --- |
| A, a command | reading what was written gives Lean's tree: the same kinds, tokens and names (`src/text/same.fs`; `Syntax.structEq` for each token and name), up to the seven differences [below](#what-the-comparison-does-not-see); places and plain comments are not compared | in every `convert` run, for every command |
| B, a library | A for every command of every file, with the share that is translated | Init (about 38,000 commands) and Mathlib (about 425,000; both a text count, M): each file parsed over its own finished module, no proofs run; a few CPU hours, E |
| C, a file's constants | the constants made from the text are Lean's, by name, type and value | `elab FILE.lf --compare FILE.olean`; for many files `elab --all LIST --compare-all` |
| D, a library's constants | C for all of Mathlib | section by section with `elab --all` ([section 9](#9-mathlib-by-sections-as-lean-files-and-as-leanforth-files)); `convert FILE.lf -o FILE.lean`, built by pinned Lean, is then a second, independent look at a sample |

#### What the comparison does not see

The rule: what the writer leaves out or makes regular either gives the same tree, or is let through by name and counted in the report, or is compared at level C.

| Left out or changed | Why the meaning stays | What shows it if not |
| --- | --- | --- |
| parentheses | not let through: exact, since the review's H1 | level A |
| `=>` or `↦` behind `fun` | one parser alternative, dropped by Lean's elaborator; a macro that matches on it could tell | counted, `otherSigns`; C |
| `∀ x y : A, p` or `∀ (x y : A), p`, where the group stands alone behind `fun`, `∀`, `Π`, `∃` | Lean's elaborator makes one binder list of both | counted; C |
| `;` or a new line between steps or between actions, and the empty separator that Lean reads behind the last step when `⟩` stands on the next line at its column; `,` or a new line between the fields of `{ s with ... }` | they are the separators of one list | counted; C |
| `inferInstanceAs <\| T` or `inferInstanceAs (T)` | Lean's elaborator takes the last part of either (`BuiltinTerm.lean`, `elabInferInstanceAs`) | counted; C |
| `show T by ...` or `show T from by ...` | Lean's macro makes the second of the first (`BuiltinNotation.lean`, `expandShow`) | counted; C |
| parentheses in a pattern of `rcases`, `obtain`, `rintro` | they only group alternatives; the reader puts in those that are needed | counted; C |
| `{ a }` or `{ a := a }` | Lean's macro makes the second of the first; in an alternative the text says `field a := a`, for a may be a constructor's name | counted; C |
| places, blanks, plain comments | they are no part of the tree | C, for what reads them (next lines); a macro that asks for its place can make another theorem |
| `panic!`, `unreachable!`, `assert!`, `get!`, which hold a line and column; ranges of declarations | the message differs, a proof does not | C: "different", when a constant holds it |
| the place of a recursive call, which Lean notes in the proof of `f.eq_def` for a function by `termination_by` (`_recAppPos`) | a note on a term, which no check reads; the statement is equal | C: a class of its own, "equal but for a position note", counted, only when nothing else in the theorem differs; a text's status stays 0. Not seen where the constants are kept as lines (`--final`, `--kept`, `--all`), which hold no notes. 72 files of Mathlib have `termination_by` or `decreasing_by` |
| numbers in made-up names (`x._@...hyg.K`) | made from the command's characters | C: a class of its own, counted |
| `include_str "x"`, and other programs of the file that read a file or their own text | a relative name is looked for beside the text | an error, or C |
| `private` names, which hold the module's name | the same when the text is run as the same module | C |

*None of these signs is let through where Lean keeps the text as data* (2026-12-28): the steps of a field or a variable that has them when none are given (`h : p := by a; b`), and the right side of a
`notation`, an `infix` or a `notation3`. There the `;` and the arrow are in the constant that Lean makes, so the comparison takes them exactly. It was found when `Mathlib/Logic` ran both ways again:
`Equiv.left_inv._autoParam` and its twin were "different", since a new line stood for the `;`. LeanForth's words have no `;`, so such steps are a Lean part, `:= by by-lean[ a; b ]lean`;
a text search finds about 70 of them among the 2,270 such defaults of Mathlib.

Not in the list, since not left out: `$` and the type of `(x : A)` are nodes of the tree and stay (`<|` and `$ ` are signs of their own), names are written
as the file has them and never shortened, and a Lean text, whole or inside a command, is compared to the last token.

*B is not quite what `convert` does:* in a finished module every name of the file exists already. Rule 2 above makes the counts agree; on T1b's ten
files B's text and `convert`'s are compared byte for byte. `convert` as described costs what `elab` costs; over a finished module it needs no proofs
and is much cheaper, so that is its default where one exists.

*What `elab` does today, for a file of either kind* ([ELAB.md](../user/ELAB.md)): it reads the imports as Lean takes them; a file with a `module` header is checked twice,
and only the second check, over what the imports really hold, gives a verdict ([ADR 0024](../adr/0024-two-checks-of-a-module-file.md)); `--all LIST` reads every module once and
checks each library constant once in the run ([ADR 0025](../adr/0025-library-checked-once.md)); `--trust-imports` leaves the second check out, says so in every line and is never
compared, so it is for writing a proof and never for a claim about Mathlib. `--kept` keeps the proofs of the imports
that were checked from one run to the next (on `main` since 2026-12-28, [ADR 0029](../adr/0029-kept-results.md)); nothing here depends on it, and the runs of section 9 were made without it.

*Names that Lean makes up.* The variable of `fun _`, and those of a macro, get a name `x._@.M.N._hygCtx._hyg.K`: `N` is a hash of the command's
characters (`Lean/Elab/Command.lean`:889), `K` counts the macros opened so far, and a pair of parentheses is one. A text in words has other characters and
often other parentheses, so its constants differ from Lean's in these numbers and in nothing else. `--compare` has a class for exactly that ("equal but
for numbers in names that Lean makes up": `like-name?` of `src/bridge/level.fs`), counts it as Lean's for a `.lf` file only, and prints its number. Two
things are not covered yet, since those commands stay whole in `lean[ ]lean` and so keep their characters: helpers that are themselves *constants* with
such a number in their name (`notation`, `initialize`), and `panic!`, `unreachable!` and `assert!`, which hold a line and column (155 uses in Init and
Mathlib, M). Such constants are reported as different.

### What Lean read, back in words

(2026-12-30.) The words are put together by what the reader knows; Lean then reads the text made of them by every notation that is open, and a file can give a sign, a name or a `,` a second
meaning. Six reviews in a row each found one more way in which a text said one thing and the statement proved was another, as long as Lean's tree was compared kind by kind (signs, then
places, forms, names, fields). So now everything is compared at once, with code that `convert` has run on thousands of files:

1. Lean's tree of the command, as the parser gave it, is written in words by `convert`'s writer (`command-words`).
2. These words are read by the reader, as those of the text were.
3. The two must have one **shape** (`src/text/shape.fs`): the same tokens in the same groups. Then the command is accepted. If not, the text is read once more with parentheses around each value of a
   sign; if that does not help, it is refused, with both forms in words.

Why this is enough: what a text says is what the reader makes of its words, and the second text says what Lean read. A row of the writer that left a part of Lean's tree out would lose tokens, and the shapes
would differ; what it has no words for comes back as Lean text, which has another shape than any word. What must hold besides is that **the writer uses a word only for what the reader takes the word
for**. That is asked where a file can break it, by one word for all tables, `own-form?` (`src/text/own-kinds.fs`): the whole name of the kind must stand in a table of the forms that the writer knows, and the module that declares it
must be Lean's or a library's. A library is known by the folder that Lean reads it from (Mathlib's has `Mathlib/Init.olean`), so a module `Mathlib.Mine` of your own is none of Mathlib's. As a second fence every node of any other form is counted
(`src/text/strange.fs`): each word that writes one says so, and if Lean's tree has one that no word told of, the text is refused.
The sign belongs to the form too: a parser made by hand can give the node of Lean's `-` to the sign `+`. So a sign between two terms, and the name of a step, must be one that the form's own descriptor has (`form-sign?` in
`src/text/ask.fs`); a form of Lean's own source without a descriptor has its name as its sign (`intro`), or is `→` or `▸`.

Asked besides, of Lean's tree itself: parentheses that make a function of a `·` must have been written by a word of the text (`parens`, `:`), never put in by the reader; and a sign may not stand where the text has the name of a variable in scope.

**What it proves:** for each command written in words, that Lean's parser read the tokens the words stand for, in the groups the words make, and each with the kind of meaning that the reader gave it (a name, a sign of Lean's own
that a word stands for, the sign of a notation, Lean text). It is a check of the reading, no part of the kernel's check: a fault in it can let a text say something else than the theorem that was proved, never prove a false one.

**What it cannot see:**

- A module that you add to a copy of Mathlib's own folder: it is taken for Mathlib's.
- Lean text: a whole command in it, what stands between `lean[` and `]lean`, and the arguments between `[[` and `]]`, which are Lean's own order of tokens.
- **Which notation or constant a sign or a name means.** `+` is what is open under `+`, as in Lean's own text: a file that gives `=` another meaning changes `a b =`. A name alone for which a notation without values is open (`π`, or a file's
  `notation "foo" => 2` beside its constant `foo`) means that notation; the report names such a word (`Can change what the words after it mean: E (1)`) if the notation is the file's or an import's of yours. The report's line `proved:` shows Lean's term.
- **Whether a name is a variable or a library's**, for the tokens are the same: `5 f` and `f 5 $`. So the reader and the writer keep account of the names that are given (`rd-locals`), and a variable takes no values: `5 f` is refused where f is one. A pattern
  gives each name in it that is no constructor and not `@[match_pattern]` (`pattern-variable?` asks Lean's environment), `do-lean[ ]lean` with `let`, `have`, `mut`, `rec` or `erased` in it each of its names by the
  same rule, and the first name behind one of these whatever it is. What `by-lean[ obtain .. ]lean`, a form of the file or a `variable` command gives is not known: behind it `5 f` can be Lean's variable f and read like the library's.
  The report names each such text (`Can change what the words after it mean`), and under a declaration each name that `variable` added (plan 9.4.10o).
- What Lean does after parsing: `macro_rules`, `elab_rules`, implicit arguments, coercions, `open`. (With them an import can also give a number a node of Lean's around it, `doExpr`, which says nothing by itself, and a macro for that node.)
- Which of two readings Lean takes, when both have the same tokens in the same groups and none is a form of the file beside one of Lean's own.

**When it cannot decide** it refuses: a part that the writer has no words for, words that cannot be read again, two readings with other groups, a kind of node whose origin is not known. `convert` asks the same of each text that it
writes (`tree-kept?` in `src/cli/text-out.fs`) and leaves the command as Lean text if the answer is no, so it writes nothing that `elab` would refuse for this.

What had to be settled:

- **One reading, several spellings.** Blanks, comments, layout, `explicit: a` beside `explicit:[ a ]`, `f x $ y $` beside a name that takes both: the reader makes the same tokens of them, and only these are
  compared. Parentheses around a value say nothing that the groups do not say, so the shape leaves them out (but for a `·`, above). Four differences cannot be seen in the tokens, and have a sort of
  their own: the sign of a notation beside a name with its letters (`x foo_` and `x foo`) and beside a sign of Lean's own, as `(` and `[`, which a file can use for a notation too; `→` behind a variable (`_ explicit: a a →` is no `(a) → a`), Lean text beside words with its tokens, and Lean text that is a value (`lean[`) beside one that is a step or an action (`by-lean[`, `do-lean[`): `do return n` leaves the inner block as a value, and the function as an action.
- **`lean[ ... ]lean` in the text.** It is written again as it stood when one node of Lean's tree is exactly that text (`lean-again` in `words.fs`); else its words come back and differ. A whole command in Lean text
  is not compared: it says what it says.
- **Macros.** The tree is the parser's, before Lean's elaborator has expanded anything. What `macro_rules` make of a sign afterwards is out of reach, as it is for a reader of Lean's own text.
- **What the writer cannot write.** For words that can be read, the writer must have a row, or a right text would be refused. One was missing (`sorry`). `make test-text` reads and writes every word
  (`tests/text/every-word.fs`), and the written examples in `tests/elab/text/` go through it.
- **A kind of node with a known name that is another one.** The writer's rows go by the last part of a kind, `fun` for `Lean.Parser.Term.fun`. A file can call a notation `Mine.fun`. `own-form?` compares the whole name and asks where the kind was made: Lean
  and the libraries, or this file; for the file's own there is no row. `convert` leaves such a term as Lean text.
- **Several readings.** Where Lean keeps two readings of a text until it has the types, one of them is written, and each of the others must have its tokens in its groups; beside a form of Lean's own no form of
  the file is let through (`?readings-alike`).
- **A left-out argument.** With `k` in `f (x) (k := 5)`, `1 f 2 $` gave 2 to k, and tokens and groups of both texts were the same. Now a name behind its values is whole: the reader writes `(f 1) 2`, and `convert` writes `' f 1 $ 2 $` for `f 1 2`.
- **Cost.** One writing and two readings of the command, and a copy of the text before it (a notation there can have made a name a sign). Measured by the Forth review of 2026-12-31 on one machine, `elab` in user seconds without and with it: 1,200 short theorems 6.6 and 8.9, 2,400 of them 11.9 and 16.0, so 1.7 to 1.9 ms for each.

## 6. Each step explained in English

Plan 8.6.12 asks that every printed proof line says how it follows. With `convert --explain` (or `elab --explain -o FILE.lf`):

```text
  n by-induction-with            \: by induction on n: two cases
  | zero =>  by-rfl              \: 0 + 0 = 0: both sides compute to the same value
  | succ k ih =>                 \: given ih : 0 + k = k, show 0 + (k + 1) = k + 1
    by-rw[ ' Nat.add_succ        \: by Nat.add_succ, n + succ m = succ (n + m): left to show succ (0 + k) = k + 1
           ih ]                  \: by the induction hypothesis: both sides are now the same
  by-end
```

- `\:` is a comment to the reader and belongs to the tool: a new run replaces these lines and leaves your `\` comments alone.
- **Source:** Lean's elaborator records the goals before and after each step (`TacticInfo`, `Elab/InfoTree/Types.lean`:151, on by default, R). We
  print those and work out nothing again. The step log of [FE1G_TACTICS.md](FE1G_TACTICS.md) section 6 stays the JSON form.
- **English** is a fixed sentence for each tactic. A tactic without one gets a sentence that is always true, "by `gcongr`; left to show: ...", so
  every step has a line from the first day. No sentence claims a reason that Lean did not record.
- **Term proofs** get a line for each library theorem applied: its statement at these arguments (`TermInfo`). Formulas are in mathematical notation,
  as the goals are. The lines are untrusted, and written only for a declaration the kernel accepted.

## 7. What stays, changes and goes

| Part today | Fate | When |
| --- | --- | --- |
| Spellings of the language reference (terms, binders, tactics, blocks) | kept, but for D7 | T1a, T1b |
| `convert FILE.lean --syntax ... --env ...` (`src/convert`, 1,791 lines, M), 2,049 of Init's 9,089 theorems | replaced by `convert FILE.lean`, which takes `elab`'s options | T2: when those 2,049 are accepted by the new way |
| `check FILE.lf` on natural text (`src/front`, about 40,000 lines, M); `parse` and `src/syntax` (1,718 lines, M) | `check` runs the new way; `parse` and both folders retire, their texts become tests | T6, on its conditions |
| the kernel form (`kernel-form`, its labels and `note"`), `print --lf`, `lf[ ... ]lf` | unchanged; no Lean code in them | - |

**What a user loses at T6, and its conditions.** Today `check FILE.lf` needs Gforth and this repository, and runs none of the file's own programs. The
new way needs the three seeds (208 MB), Lean's module files, which today only an installed Lean makes, and about 10 s and 1 GB for a small file. So T6
waits until (a) `elab` accepts at least the 2,049 theorems; (b) seeds and module files can be had without Lean; (c) the explained steps come from the
new way (T5); (d) `check FILE.lf` is again safe on a stranger's file: it checks the result in a second process that runs no Lean code, or refuses text
that holds programs.

**What a user of today's text must change:** the library is named in the text, `import Init` or nothing for Init, no longer by `--env`; a local
function takes its arguments by `$` (a script changes old texts, and counts them); errors are Lean's where Lean finds them, and there may be several.
Otherwise the 702 natural texts under `tests/front` (M) must pass as they are, and each that does not is listed.

## 8. Slices

Each needs its design confirmed, a Forth review and a done check. Lines are E, tests not counted, in the order of work. The basis is thin
(`src/convert` took 1,791 lines for 2,049 theorems). T1a took 719 lines without comments and blank lines, 976 with the repairs its review asked for (M), twice its estimate: read the
lines of the other slices as up to twice as many.

| Slice, lines | What you can run | In it | Done when | Decides |
| --- | --- | --- | --- | --- |
| **T0** the look, 0 | read [the three files](leanforth-text-examples.md) | - | you have judged it: yes on 2026-12-27 | - |
| **T1a** a small reader, 350; 719 taken, 976 after its review (M) | `elab FILE.lf`, for text you write by hand, over Init | the hook, header, places, parse errors, the printed statement; `theorem` and `def` with explicit variables, names, `$`, `'`, numbers, infix signs; `lean[ ... ]lean` | `box_pos` with its notation in `lean[ ]lean` is accepted and its statement printed; its wrong twin is refused at the right line and column | whether the hook holds: it does (M) |
| **T1b** there and back, 1,200 | `convert FILE.lean -o FILE.lf` | the writer; all binders; following local names; the common steps, bullets, `calc[ ]`; `notation`; `--compare` without the text's number | section 1 runs as shown; the first of the three hand files comes out as written there; ten files of `tests/elab/corpus.txt` have equal constants | the later sizes |
| **T5** explanations, 550 | `convert --explain` | sentences for the 37 tactics that are 90% of Mathlib's uses ([TACTIC_INVENTORY.md](../development/TACTIC_INVENTORY.md)), the general one for the rest | every step of T1b's ten files has a true line | - |
| **T2** all of Init, 1,000 | `convert --check-only DIR`: level B | words made from the grammar; `structure class instance inductive match where mutual`; `conv`; sections, attributes | every command of Init's 652 files passes level A, at least 85% (a target) without Lean text | which kinds earn a row: 150 kinds cover 62% of the sample, 300 cover 92% (M) |
| **T3** Mathlib's files, 350 | `elab FILE.lf --compare` on Mathlib files, with fewer commands in Lean text | `to_additive` and its like, `variable`, scoped notations | the first section (section 9), run again, has at least 60% of its tokens in words (a target) and equal constants | whether the next sections are worth their time now |
| **T4** all of Mathlib, 200 | `convert FILE.lf -o FILE.lean` | all other sections, one after the other | level B holds and level D is run for every section, once | the statement we may make |
| **T6** one way, 200 | `check FILE.lf` the new way | `src/syntax` and `src/front` retire (about 42,000 lines) | section 7's four conditions; the 702 texts pass or are listed | - |
| **T7** metaprograms, 500 | the same commands | quotations, `macro`, `do` as words | only if asked | - |

| New module | Main words | T1a | T1b |
| --- | --- | --- | --- |
| `src/text/piece.fs` | `token` `whole` `part+` `placed ( p least after -- p' )` `made-text ( p -- c-addr u )`, layout, the table of places | 130 (M) | 166 (M) |
| `src/text/rows.fs` | the one table of spellings (`lib/name-table.fs`) that the reader runs; the writer has its own three, by the kind of a node, in `words.fs` | 63 (M) | 141 (M) |
| `src/text/read.fs` | the words the text runs; `command-read ( c-addr u from -- n )`; local names; recovery after a refusal | 262 (M) | 280 (M) |
| `src/text/scopes.fs`, `scope-tree.fs` | the names that `variable` leaves in scope for the commands behind it, up to the end of its section; taken from Lean's tree of each command | 71 (M) | 60 (M) |
| `src/text/open.fs` | what stands open: variables and the words that close them, brackets, braces, `:`, `named:` | - | 139 (M) |
| `src/text/command.fs` | the commands: modifiers, attributes, declarations, those of one line | - | 55 (M) |
| `src/text/notation.fs` | any notation by its pattern, `_` for each operand, asked of the grammar | - | 55 (M) |
| `src/text/binding.fs`, `src/text/bound-words.fs` | signs that bind a variable, read and written: `in-lean-order`, `binding-word`; `bound-out` | - | 90 (M) |
| `src/text/structure.fs`, `src/text/structure-words.fs` | structures, classes and inductive types, read and written: `parents-begun`, `inductive-named`, `derived`; `structure-out`, `inductive-out` | - | 170 (M) |
| `src/text/blocks.fs`, `src/text/block-words.fs` | the steps match, first, conv, lift, wlog, ext with a depth, and settings with a value, read and written: `match-begun`, `conv-begun`, `setting-given`; `matched-out`, `conv-out` | - | 240 (M) |
| `src/text/same.fs` | `same-tree? ( stx1 stx2 -- flag )`, level A | - | 66 (M) |
| `src/text/words.fs` | `command-words ( stx c-addr u -- flag )`: a command's tree as words, whole or with its smallest wordless terms in Lean | - | 359 (M), before `by` blocks |
| `src/text/ask.fs` | what is asked of Lean's environment: `takes-of ( c-addr u -- n )`, `sign-of`, `levels-of` | 91 (M) | 131 (M) |
| `src/text/tree.fs` | the places of the text in Lean's tree and messages: `tree-placed`, `error-placed`; the leaves of a tree | 132 (M) | 153 (M) |
| `src/text/own-kinds.fs` | `own-form? ( kind -- flag )`: whether a kind of node is a form that the writer knows, by its whole name; `library-kind? ( kind -- flag )`: whether a library made it. The names are asked of pinned Lean by `tests/text/kinds_known.py --lean` | - | 209 (M) |
| `src/text/strange.fs` | `strange-each`, `node-said`, `all-said`: the nodes of other forms in a tree, and how many of them the words told of | - | 52 (M) |
| `src/text/shape.fs` | `shape-of ( shape -- )`, `first-apart ( shape1 shape2 -- place \| -1 )`: which tokens a command has, in which groups | - | 70 (M) |
| `src/text/round.fs` | `comes-round ( stx -- place \| -1 )`: Lean's reading of a command back in words, and held against the text | - | 50 (M) |
| `src/text/met.fs` | the tree against what the reader read: `strange-attribute`, `all-read?`, `programs-noted` | - | 34 (M) |
| `src/cli/lean-tables.fs` | `tables-of ( env -- tables )`, `table-changed`: Lean's tables that decide what words mean | - | 35 (M) |
| `src/text/write.fs` | the text written: `between-out` `in-lean` `fresh-line` `word-out`, the last line with its hash | - | 94 (M) |
| `src/cli/text.fs`, `src/bridge/compare.fs` | the parser's word wrapped, what is kept of each declaration; in T1b options, counts | 143 (M) | 120 |
| `src/cli/text-out.fs` | `-o`: each command written, read back, compared; what is told; the texts of a list | - | 164 (M) |
| `src/cli/statement.fs` | the statement, the Environment that prints it, the variables that Lean added | 135 (M) | - |

Used as they are: positions and tokens (`src/author/source.fs`); not the line runner and its groups (`runner.fs`, `groups.fs`), which keep an author's
terms and make a Forth word of each name; line breaking and quoting of names
(`lf-pf-` words of `src/present/print-forth.fs`, moved to a module both load); `lib/slab.fs`, `lib/name-table.fs`, `lib/cons.fs`, `lib/find.fs`; calls
of Lean functions (`import:`, `src/bridge/words.fs`); `src/cli/elab.fs`. `src/present/notation-table.fs` decides parentheses too, for kernel terms and
a fixed table of notations; ours takes its numbers from the grammar and needs the open right end, so the row format is shared and the rule is not. The
spellings of `src/convert/forms.fs` become rows. State is one context record.

| Class | Tests |
| --- | --- |
| pass and fail, every outcome | section 1, the three hand files and their wrong twins: accepted, refused by Lean, refused by the kernel, not supported, out of memory |
| names | one used in its own body, in `mutual`, under `variable`; a local that hides a library name; two opened namespaces; a name with a default argument |
| the statement | `[ 1 2 f ]` in a statement; an undeclared letter; a Cyrillic `а`; a notation that gives `+` a new meaning |
| malformed input | each closer missing or doubled, a value too few, one left over, not UTF-8, two commands in one `lean[`, `\` before `import`, a file cut at every token |
| interfaces, workflows | `--json` places are the text's; statuses as `elab`'s; `-o` that cannot be written; convert, edit, elab; `.lf` to `.lean` to pinned Lean |
| resources, state | a refusal at each allocation; a term 10,000 deep; two files in one process; a failed command leaves no word; a notation ends with its section |
| regressions | the 702 texts of `tests/front`; the 2,049 theorems of the old `convert` |
| planted faults | parentheses dropped (a text written by hand has no comparison, so this word gets the most tests); a blank in `xs[i]`; a row's operands swapped; the comparison answering true; a count one off; the ends of a span swapped; `lean[` not counted |

## 9. Mathlib by sections, as Lean files and as LeanForth files

The owner's wish of 2026-12-27: not another run of all of Mathlib as it is, when the conversion runs it again anyway. So each file of Mathlib runs **as a pair**: the
Lean file once and its LeanForth text once, side by side, both compared with the constants of Lean's module file. A fault of `elab` shows in both, a fault of the
conversion in the text alone, and both are repaired where they are found.

**A section** is a whole folder of Mathlib. The 32 folders right below `Mathlib/` are the sections; the four largest (`Analysis`, `RingTheory`, `Algebra`,
`CategoryTheory`) go by their subfolders. Sections run in the order in which the library builds on itself, as far as folders have one, so that what much else
rests on is seen first. That order is for us, not for the verdicts: every file reads the module files that pinned Lean built, never the result of an earlier section.

**Three names, for commands and for files** (owner, 2026-12-28: Lean text inside a file must not be called converted, it misleads). A command is **translated** when every
part of it stands in Forth words, with nothing between `lean[` and `]lean`; **mixed** when it stands in Forth words with a Lean part inside; **still Lean** when the whole
command stands as Lean text. A file is **translated in full** only when all its commands are. Reports give the translated share first, for commands and for files.

*Where the line is* (after the review of 2026-12-28). Two places take signs in Lean's own order: the `[[ ]]` of an attribute and the pattern of a notation. Names (with a dot before them too, or `_`),
numbers, texts, comments, flags and the attribute's own signs there are arguments of the word: `simp[[ high ]]`. A term or a step there is Lean text and makes the command mixed:
`positivity[[ _ + _ ]]`, `aesop[[ safe apply (pattern := (0 : Nat) < x + 1) ]]`, `r:60:(scoped f => average volume f)`. The converter asks Lean's grammar, as it is at that command: what the categories `term` and
`tactic` list. In all of Mathlib some 250 commands are of this kind, by a text search: `positivity` 118, `norm_num` 85, `notation3` 41, the settings of `simps` and others a handful.
*No word for them is planned:* the 203 are Mathlib's own extensions of two tactics, whose bodies are programs over quoted terms (`q( )`), and the three that were looked at were mixed for that already; for the 41 the value inside would need a reader within a pattern.

**What runs for one file:**

| | Step | Compared |
| --- | --- | --- |
| 1 | `FILE.lean` through `elab`. After each command that Lean's parser read, the writer writes it as LeanForth text and reads that back at once | level A, for every command: the same tree, or the command stays in Lean between `lean[` and `]lean` and is counted. At the end the file's constants with Lean's |
| 2 | `FILE.lf`, the text that step 1 wrote, through `elab` | the file's constants with Lean's; differences that come only from the number Lean makes from a command's characters are counted apart (section 5) |

A pair passes when both have status 0 and equal constants. Three results are told apart: both fail (a fault of `elab`, or a file that Lean's published build
has differently), only the text fails (a fault of the conversion that level A did not see), only the Lean file fails (never expected; looked at first).

**What the pair shares.** Both files are lines of one list for `elab --all LIST --compare-all`. Today that already reads each module file once and checks each library
constant once for the whole list, so the second file of a pair costs neither. Both must stand under the same path below the working folder, as Lean puts the
module's name into private names: a working copy of the sources, with `Order/Basic.lf` beside `Order/Basic.lean`, never the downloaded folder. Not shared: each of
the two still builds its environment from the imports, about 3 to 16 s a file (M, ELAB.md, before the speed steps of 27 December). Copying the process *after* the
import, at the first call of the hook, would save one of the two; the two copies then disagree about which text the loop's messages point into, so it is a trial for
later, not part of the plan.

**What is written down for each file** (one JSON record, as `scripts/mathlib-survey.py` keeps today): the hash of both texts, the options, the version of the code;
status, constants compared and processor time of both runs; for the text the number of commands and tokens in all and inside `lean[ ]lean`, *the list of rows (words) it uses*, and the
kinds of syntax that stayed in Lean. After a repair only these run again: a changed row, the files that use it; a new row, the files that kept its kind in Lean; a fault of
the kernel, the bridge or the runtime, the files with that cause, and a fixed sample of 100 for safety. A file whose text did not change is not run again as Lean's text. The report says
of each file with which version it passed; "all of Mathlib with one version" would need a last run of everything, and that is a separate decision.

**Time.** Measured on 24 and 25 December, eight files at once, all 8,625 files once: 126 processor hours (116.5 for the files, 9.5 for the library), 22.6 hours by the
clock. The speed steps of 27 December took a third off on 20 files (1,403 s in place of 2,093 s), so one pass is E 85 processor hours now. A pair runs the files' part
twice and the library's part once, and the writer reads each command back:

| | Files | Processor time, one pass, M (December 25) | Pair, today's speed, E | By the clock with six threads, E |
| --- | --- | --- | --- | --- |
| `Mathlib/Logic` | 47 | 0.14 h and the library's | 0.3 h | 5 to 10 minutes |
| `Mathlib/Data` | 661 | 2.7 h | 4 h | 1 h |
| `Mathlib/Order` | 335 | 1.7 h | 2.5 h | 35 minutes |
| `Mathlib/Algebra` | 1,380 | 13.9 h | 20 h | 4 to 5 h |
| `Mathlib/Analysis`, the dearest | 812 | 18.9 h | 27 h | 6 h |
| all of Mathlib | 8,625 | 126 h | **170 h (140 to 220)** | **37 h (30 to 48)**: two days of nothing else, or five to six nights of seven hours |

(Six at once keep E 4.6 processors at work: eight kept 5.6.) Repairs and second runs are not in it. The sum by sections is a little higher, as each section checks its own library
part: with 30 to 60 sections E 10 to 30 hours more, unless kept results (`--kept`, on `main` since 2026-12-28, not measured here) take that away. *Memory:* 13 to 20 GB at most in the two runs of December.

**Measured, the first section (M, 2026-12-27, branch `tr-convert`, plan 9.4.10f, steps 1 and 2 of T1b).** All 47 files of `Mathlib/Logic`, first as Lean files with the text written beside,
then as those texts, each run with `--all --compare-all`, one copy at a time, in four parts of a dozen: 47 of 47 with status 0 both ways, and all constants Lean's both ways (3,847 equal, none
different). 505 s and 511 s by the clock, 579 s and 588 s of the processor: 0.32 h for the pair, as estimated. 2,723 commands, all still Lean, and 53 comments on
the module. So the run says that the carriage is right (reader, places, headers, sections, notations, hygiene), and nothing yet of words. It found one fault, in the printing of statements (it needs the
task manager), repaired.

**The same section, step 3 (M, 2026-12-27, step 3 of T1b: headers with all binders, application, signs, `fun`, pairs).** Again all 47 files both ways, one copy at a time, in four
parts: 47 of 47 with status 0 both ways; as texts 3,625 constants equal, 222 equal but for numbers in names that Lean makes up, none otherwise different; the axioms the same.
660 s by the clock (733 s of the processor) for the Lean files with the writing, 633 s (708 s) for the texts. (Four of the texts were run a second time, after the comparison had learnt names made up from
made-up ones.) Of 2,723 commands 1,622 (60%) are translated, 738 (27%) mixed, 363 (13%) still Lean. What has no word yet, by number:

| Lean parts inside mixed commands: 925 | | Still Lean: 363 commands | |
| --- | --- | --- | --- |
| `by` | 495 | `... where` (definitions, instances, theorems) | 193 |
| functions made by `·`, about | 80 | definitions and theorems by equations (<code>&#124;</code>) | 41 |
| the attributes `grind =`, `simps ...`, `simp high`, about | 110 | `alias` | 41 |
| `fun` with patterns | 39 | `attribute` | 14 |
| `Σ` `Π` `⋃` `⋂` `⨆`, about | 40 | `variable ... in`, `open ... in`, `set_option ... in` | 28 |
| `let`, `have`, `show` | 30 | `assert_not_exists` | 8 |
| `calc`; `if` | 12; 12 | `class`, `structure`, `inductive` | 13 |

So `by` alone, with `where` and equations, holds most of what is left: they come next.

**The same section with steps, cases and fields (M, 2026-12-27, branch `tr-convert-2`, commit `ac6d07c87`).** All 47 files both ways, one copy at a time, in four parts, compared with
Lean's module files: 47 of 47 with status 0 both ways. As Lean files all 3,847 constants are equal; as texts 3,773 are equal and 74 equal but for numbers in names that
Lean makes up, none otherwise different; the axioms are the same. 1,098 s by the clock (761 s of the processor) for the Lean files with the writing, 1,056 s (751 s) for the texts, on a
machine that others kept busy; the same run at `29f6b70ee` took 609 s and 644 s. Of 2,723 commands 2,519 (93%) are translated, 150 (6%) mixed, 54 (2%) still Lean; 349 of the translated and mixed ones have
other signs of the same meaning, and 186 lines hold attribute arguments, which are words in Lean's own order (`simps[[ apply ]]`). Still without words: `structure`, `class`, `inductive`,
`notation` and its like, `instance (priority := 100)`, variables with a default value, `private` instances, declarations with universes of their own, `⋃` `⋂` `⨆`, `![a, b]`, `match h : x`.

**Twenty-five files from many folders, with structures, inductive types and the later steps (M, 2026-12-28, branch `tr-convert-3`).** Fifteen small ones and ten chosen because they use
the new words most, so no random sample. Both ways, imports checked, compared with Lean's module files. As Lean files: 25 with status 0, all 1,613 constants equal. As texts: 24 with
status 0, 1,562 constants equal, 50 equal but for numbers in names that Lean makes up, 1 different (the macro of the notation of `Order/Zorn`, status 7). Of their 842 commands 800 are
translated, 20 mixed, 22 still Lean. The run of the texts took 1,293 s by the clock, most of it for the check of 54,590 imported constants.

**Fifty-seven files from all folders of the sample, both ways (M, the same day, `adc5f4052`).** Imports checked, compared with Lean's module files, in two processes side by side. As Lean
files: 57 with status 0, all 3,034 constants equal. As texts: 56 with status 0, 2,911 constants equal, 122 equal but for numbers in names that Lean makes up, 1 different (`Order/Zorn` again). Of
their 1,880 commands 1,855 are translated, 17 mixed, 8 still Lean; 48 files are translated in full. The texts took as long as the Lean files (6,571 s and 6,521 s, the times of the files added up).

**`Mathlib/Logic` once more, both ways (M, the same day, `adc5f4052`).** Of its 2,723 commands 2,699 (99.1%) are translated, 19 (0.7%) mixed, 5 (0.2%) still Lean; 34 of the 47 files are translated in
full. Imports checked, compared with Lean's module files: as Lean files all 3,847 constants equal; as texts 3,752 equal and 95 equal but for made-up numbers, none different. At first two were
different, the default steps of two fields of `Equiv`, which Lean keeps as data with their `;`; the comparison takes the signs exactly there since `0635d2ec5`. After that repair the
files with such steps or with signs of their own ran again: 7 of `Mathlib/Logic` and 8 of the 57 both ways, and 31 of the sample, whose figures stayed as they were.

**`Mathlib/Order`, the first section by the script (M, 2026-12-29, branch `tr-sections`).** All 335 files three ways, with `scripts/mathlib-sections.py`
([TESTING_STRATEGY.md](../development/TESTING_STRATEGY.md), "Mathlib by sections"), proofs of imports kept (`--kept`). A first pass with the code of `5b14c87ef`, repairs, and a second with `b91dbb6b1`.

| | |
| --- | --- |
| as the Lean file | 335 of 335 with status 0; all 34,936 constants equal |
| as LeanForth text | 330 with status 0, 5 with status 7; 34,209 constants equal, 719 equal but for numbers in names that Lean makes up, 8 but for such a number in a quoted name, none otherwise different |
| module file by `-o` | 335 of 335 byte for byte Mathlib's own |
| commands | 21,265 of 21,534 (98.8%) translated, 149 (0.7%) mixed, 120 (0.6%) still Lean; 225 files (67%) translated in full. Before the repairs 21,243, 160 and 131; 220 files |
| time, first pass | 1.99 processor hours (1.75 the files' own, 0.24 the library's), 0.75 h by the clock with three files at once beside the process of the library; at most 20 GB for all processes together, counted by process |

All five files with status 7 have one cause: a `local infix ... => r`, `r` a variable of the file, for which Lean's helper holds the made-up name of `r` as data. `--compare` has a class of its own for these
helpers now, and for nothing else; it counts as Lean's for a text since 2026-12-29 (the owner's answer), still named in the report. No fault of `elab`, of the checker or of `-o` turned up.

*Repaired*, each found because a whole theorem had stayed Lean text: a step with settings and a value (`push +distrib Not`); `(by simpa) b` behind a `let`; `(n + 1)!` before a step's dot; `⟩` at the column of the last
step; `intro (x, y)`; default steps with `↦`, now a Lean part in a mixed command. Also in words now: the rules of `apply_rules` and `solve_by_elim`, the step `order`, `∃! x ∈ s, p`.

*What stays Lean there* was given spellings on 2026-12-29: the table "Asked for by `Mathlib/Order`" in section 3. Tried the same evening on the 110 files of `Mathlib/Order` that had a Lean part (all accepted, as Lean files and as texts, with Lean's constants): of their 10,216 commands
10,097 are translated where it was 9,947, 94 mixed (149) and 25 still Lean (120); 56 of the files are translated in full now, none before.

*From this, all of Mathlib.* File by file the Lean run took 0.52 of its time in December, 0.50 to 0.56 for cheap and dear files alike, and the text as long as the Lean file. December's 116.5 hours of the files become
E 60 for the Lean files and E 60 for the texts, and with the library's part **E 130 processor hours (120 to 160) for all 8,625 files three ways**, in place of the 170 above: about 50 hours by the clock with four
processes as here (2.65 processors kept busy), about 28 with six threads. Files above 100 s, nearly half of December's time, are not in this section, so for them the factor is a guess. Repairs are not in it.

**A sample of all of Mathlib, written and read back only (M, 2026-12-28, branch `tr-convert-3`).** The 100 files that `elab --all` is measured with and 101 more from all folders, 8,753
commands (one more in the last row). Each was read by Lean's parser, written in words, read back and compared with Lean's tree; imports were taken on trust and no constants were compared.

| the files | commands translated | mixed | still Lean | files translated in full |
| --- | --- | --- | --- | --- |
| before `tr-convert-3` (`4dbf11901`) | 6,929 (79.2%) | 1,240 (14.2%) | 584 (6.7%) | 29 of 201 |
| `e2beb338b`, the same day; 38 of the files with code from just before it | 8,312 (95.0%) | 218 (2.5%) | 223 (2.5%) | 92 of 201 |
| the same files and one more, 8,800 commands, after the last words of `tr-convert-3` | 8,697 (98.8%) | 62 (0.7%) | 41 (0.5%) | 158 of 202 |

In the rows before the last, a term in the `[[ ]]` of an attribute or in a notation's pattern did not count; in the last it does. The 82 files of the sample and the 19 of `Mathlib/Logic` whose texts have a `[[ ]]`
were converted again for that, and the one file with such a pattern. Four commands are mixed by it alone, all `notation3 ... (scoped f => average volume f)` in `MeasureTheory/Integral/Average`; none by an attribute. In `Mathlib/Logic` and in the 57 files no count changed.

The last row is made of two runs: all 202 files with code from a little before the end (`ea420b91f`: 8,694 translated, 154 files in full), and the 48 files that were not in full
once more with `adc5f4052`; the other 154 were not run again with that. What is left is mostly not mathematics: code that makes or reads syntax and proofs (`do`, quotations), in the files of
`Mathlib/Tactic`; commands that define grammar (`syntax`, `macro`, `macro_rules`, `elab`, `elab_rules`: 13 of the 41); `grind_pattern` (5); structures with fields in brackets (4); `to_dual_for` (3).
Five of the files end with status 2, before and after: LeanForth does not check some of their declarations with imports on trust (plan 9.4.9zzu). Their texts are written.

**When the first section can run: with slice T1b**, the writer. T1a reads but writes nothing. After T1b every command either has words or stays whole in `lean[ ]lean`,
so any file goes through; how much is translated then grows with T2 and T3. A `module` header is Lean's own text and needs nothing new. T3 repeats the first section
to show the gain.

**Which first? `Mathlib/Logic`, not a section of Init.** Its 47 files (12,456 lines) all gave Lean's constants in December, at 11 s a file, so what fails now is
the conversion's. Init's own files never went through `elab`: they begin with `prelude`, where inductive types have refusals of their own ([ELAB.md](../user/ELAB.md)), and
they define the very notations that the text is written in, so faults of three kinds would come at once. Init stays the measure of level A (T2), where nothing is elaborated.

## 10. Risks

1. **Silent differences** (`xs [i]`; a list whose element changed its count). Text that `convert` wrote is compared; text written by hand has only the printed
   statement.
2. **The long tail.** Text can be exact and still ugly. Of nine ugly places in the three files, seven have a better second way; long arguments before
   the theorem that takes them stay hard to read.
3. **The hook** was tried on 2026-12-27 and holds. (The second way, a loop in Forth over `Lean.Elab.Frontend.processCommand`, stays unwritten.)
4. **Speed.** Asking Lean for a name's arguments takes 0.12 ms, for a sign's levels 0.78 ms, over Init (M, 2026-12-27, gforth-fast): a file of 101
   commands took 12.05 processor seconds as LeanForth text and 11.62 as Lean text. A sign's question walks all syntax kinds, so it grows with Mathlib's
   grammar; T1b keeps the answers in a table by sign.

## 11. Questions for the owner

Answered: *question 1*, Lean's own parser, running as Forth words, reads both kinds of file (2026-12-23); *question 5*, the conversion comes next, before
LeanForth's own compile, and runs beside Mathlib by sections (2026-12-27). On 2026-12-27 the owner also said yes to the three spellings that this page
recommended, which stand in one table (`src/text/rows.fs`):

2. *A local function takes its arguments by `$`*: with `f : Nat → Nat`, `f 0 $`, not `0 f` (the owner's of 2026-12-12). The type of a local is often
   known only after Lean has worked on the proof (`by-intro: f`), so the reader cannot count.
3. *What has no words yet stays in Lean, counted*: `lean[ conv => rhs; rw [h] ]lean`. Without it no section of Mathlib could run before T2 and T3 are
   done.
4. *Two shorter spellings*: `var: i  v i $ ‖_‖  fun`, and for a step over more than one line `by-fact h_le  T := e  end h_le`; `by-have:` stays for one
   line. The [three hand files](leanforth-text-examples.md) are written so.

No question is open.

## Appendix A. Measurements of 2026-12-22

1. *Layout.* A throwaway Lean program run by pinned Lean 4.35.0 over eleven chosen basic files (14,854 lines), not a random sample: of Init `Core`,
   `Data/Nat/Basic`, `Data/List/Lemmas`, `Data/Array/Basic`; of Mathlib `Order/Basic`, `Order/Lattice`, `Order/Nat`, `Data/Nat/Factorial/Basic`,
   `Algebra/Group/Basic`, `Data/Set/Basic`, `Topology/Basic`. It parsed each command (3 did not parse, cause not looked into), wrote its tokens again
   and compared: 3,070 equal, and 3,115 with a line break before the body of `have`, `let`, `suffices`. 459 syntax kinds; 89 commands hold a macro, a
   quotation or a `do` block.
2. *The three hand files* were read by a throwaway script and accepted by pinned Lean ([how](leanforth-text-examples.md)).
3. Command counts, `fun` and `panic!` are text searches over all files, good to a few percent.
