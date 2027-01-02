# LeanForth language reference: theorems, proofs and tactics

> **IMPORTANT: keep this page current.** The implementation is changing
> fast. Whoever changes, adds, renames or retires a LeanForth word updates
> this page **in the same branch** (owner, 2026-11-15; `AGENTS.md`).
>
> **Status date: 2026-11-25**, written against `main` at the commit that
> added it, and rewritten the same day from the words' definitions. It
> lists what the definitions in `src/author/` and `src/front/` do and what
> the checked files under `tests/front/` and `tests/author/` show. Where a
> point could not be settled from the code, the entry says "(unclear from
> the code)".

**Who this is for.** You know mathematics, or Forth, or both. You do not
need to know Lean. Every technical word is explained in the
[glossary of concepts](#glossary-of-concepts) the first time it matters, and
each explanation ends with the matching Lean spelling, for readers who
want to compare.

**A second form of text is being built.** A file whose name ends in `.lf`, read by `bin/leanforth elab FILE.lf`, has its own small list of
words, on a page of its own: [LF_TEXT.md](LF_TEXT.md). It goes through Lean's own elaborator. `bin/leanforth convert` writes
a Lean file this way; its report calls a command *translated*, *with a picture*, *mixed* or *still Lean* ([the four names](LF_TEXT.md#from-lean-to-leanforth)). This page is about the first form, which
`bin/leanforth check` reads.

The newest words of that second form (2026-12-29), each explained on its page: in [The words](LF_TEXT.md#the-words) `@fun` and
`T explicit: tuple[ a b ] p {_|_}`; in [Steps](LF_TEXT.md#steps) `c by-if: h { s } else { t }`, `c by-if { s } else { t }`, the marks of `by-grind[ ]`
(`' f [=]`, `' h [→]`), `add[ simp [ a b ] ]` and the pattern `@<< a b >>`; in [Fields](LF_TEXT.md#fields) `field NAME` alone and `struct[ ... .. ]`; in
[Structures and classes](LF_TEXT.md#structures-and-classes) the fields `T explicit: x`, `T implicit: x`, `C instance: h` and `T v default: x`; in
[Other commands](LF_TEXT.md#other-commands) `recommended_spelling[[ ]]`, `to_dual_name_hint[[ ]]`, `extend_docs[[ ]]`, `deprecated_module[[ ]]`, `grind_pattern[[ ]]`,
`to_dual_insert_cast` and `to_dual_for`.

The words of 2026-12-30, for the data of programs and for commands that define grammar, are on a page of their own, [Words for programs](LF_PROGRAMS.md): `"a b"`, `'c'`, `` `a.b ``,
`#[ ]`, `nat_lit`, `_@_`, `StateRefT`, `delta%_`, `beta%_`, `decl_name%`, `unreachable!`, `Q( )`, `q( )`, `~q( )`, `matches[ ]`, the quotations `` `( ) ``, `` `(tactic| ) `` and `` `[[ ]] ``, `$x:term`, `$xs*`, `$xs,*`; `syntax ... end syntax`, `macro ... end macro`, `elab ... end elab`, `macro_rules ... end macro_rules`, `elab_rules ... end elab_rules`, `simproc_decl`, `dsimproc_decl`, `simproc`, `dsimproc`, `initialize`, `builtin_initialize`, `where-def`, `opaque`, `register_option` and `COMMAND[[ ... ]]`;
a type behind a name that is bound, `x of[ T ]` (behind `do-let←`, `do-mut←`, `for:` and in a pattern; once each),
the actions `do[ ]do`, `do-run`, `do-return`, `do-let:=`, `do-let:`, `do-let←`, `do-let←:`, `do-mut:=`, `do-mut:`, `do-mut←`, `do-mut←:`, `do-to:=`, `do-to←`, `do-have:`, `do-have:=`, `do-haveI':`, `do-haveI':=`, `do-letI':`, `do-letI':=`, `do-def`, `do-block`, `do-result←`, `do-let[ | ]`, `do-let←[ | ]`, `←_`, `return_`, `do-NAME`, `do-lean[ ]lean`;
`if`, `else`, `else-if`, `do-if:`, `else-if:`, `if-let[ ]`, `if-let←[ ]`, `else-if-let[ ]`, `else-if-let←[ ]`, `unless`, `then`, `for:`, `for:[ ]`, `membership:`, `begin`, `while`, `repeat`, `again`, `break`, `continue`, `try`, `catch:`, `finally`, `match-with`; and texts with values: `s!".."`, `m!".."`, `f!".."`, `throwError`, `throwError_`, `throwErrorAt`, `throwErrorAt_`, `panic!`, `panic!_`, `do-trace[ ]`, `do-trace_[ ]`, `do-dbg_trace`, `do-dbg_trace_`; the values `if:[ ] .. then-else`, `try[ .. catch: .. ]try`, `unsafe_`; `match-dependent`; and `termination-by-structural`, `termination-by-structural[ ]`.

**What LeanForth is.** LeanForth lets you write a theorem and its proof as
ordinary Forth text, and then has a small checking program (the *kernel*)
confirm that the proof is correct. The theorem prover and its language come
from Lean, a system for checking mathematical proofs; LeanForth reads the
same mathematics in a postfix (Forth-style) spelling.

**Notation.** A word is **implemented** when its definition exists on
`main`; it carries no mark. A word marked **`**`** is *designed but not yet
implemented* (or implemented only in part, as the entry says), and the entry
cites its design document. A `**` word is never shown as running input
except in a block marked "(design, not run)". Sample blocks cite the
checked file they come from; a block I wrote that no test checks is marked
"(illustration, not run)". Stack comments are explained in
[Reading this reference](#reading-this-reference).

**Trust.** The words build mathematical expressions and tactic steps. They
decide nothing. Only the kernel's check of the finished proof accepts a
theorem (`bin/leanforth check`, [the checker](COMMAND_LINE.md)). LeanForth
today re-checks proofs written in LeanForth text and proofs that Lean
exported; it does not claim that "LeanForth proved" anything by itself.

**Other pages.** The same words are also described in
[LEANFORTH_SYNTAX.md](LEANFORTH_SYNTAX.md) (user view, kernel-form examples),
[LEANFORTH_WORDS.md](../programming/LEANFORTH_WORDS.md) (programming
reference, every error code) and [ELABORATION.md](ELABORATION.md) (what the
elaborator fills in). Where they differ from this page, the code and this
page's dated status decide; report the difference.

**Two forms.** A file is **natural LeanForth** by default (the form of this
page: `0 n + n =`; Lean's elaborator fills in the hidden arguments). A file
that starts with `kernel-form` is in the **kernel form**, in which every
hidden argument and universe level is written out (`tests/author/*.lf`).
See [natural form and kernel form](#natural-form-and-kernel-form). Natural
files need the library's elaboration data (`--elab-data`); without it the
elaborator stops with error 139. Most words below work in both forms; the
"Kind" and "Function" cells say where a word is of one form only.

| Part | Contents |
| --- | --- |
| [Two annotated examples](#two-annotated-examples) | a one-line theorem and a three-theorem file, every line labelled |
| [Reading this reference](#reading-this-reference) | how a file is read, postfix order, symbols and how to say them, placeholders, stack letters, what the words change |
| [Glossary of concepts](#glossary-of-concepts) | declaration, binder, statement, tactic, goal, level and the other ideas the words work on |
| [Errors](#errors) | what an error message shows |
| [A. Theorems](#a-theorems) | declarations, binders, statements, `#check` |
| [B. Proof outlines](#b-proof-outlines) | the outline of a checked proof; labels and notes |
| [C. Proofs](#c-proofs) | proof terms |
| [D. Tactics](#d-tactics) | `:= by ... end`, every `by-` word |
| [E. Vocabulary tools](#e-vocabulary-tools) | finding words and names |
| [F. File input](#f-file-input) | `bin/leanforth check --old-text FILE.lf` |
| [G. Pretty printing](#g-pretty-printing) | `print`, outlines, `--latex`, notation |

---

## Two annotated examples

Both files are checked by the test suite and accepted by the kernel. In
the tables, "part" says what each line is. The words used are defined
below; the examples are here first so that you can see the shape of a
file. Lines that start with `\` are comments and are left out.

### A theorem of one line: `0 + 0 = 0`

File: `tests/front/s1-rfl.lf`.

| Line | Text | Part | What it does |
| --- | --- | --- | --- |
| 1 | `theorem t` | start of the declaration, with its **name** `t` | begins a theorem called `t` |
| 2 | `  0 0 + 0 =` | **statement** | in postfix: push `0`, push `0`, `+` adds them, push `0`, `=` builds the claim "(0 + 0) equals 0" |
| 3 | `:= by` | `:=` then `by` | `:=` ends the statement ("is proved by"); `by` says the proof is a list of tactics |
| 4 | `  by-rfl` | **tactic** | closes the goal "0 + 0 = 0": both sides are the same number once `0 + 0` is computed |
| 5 | `end t` | **end** | finishes the declaration; repeats the name `t` |

There is no binder, because the statement mentions no variable.

- Mathematics: 0 + 0 = 0.
- LeanForth: `theorem t  0 0 + 0 =  := by  by-rfl  end t`
- Lean: `theorem t : 0 + 0 = 0 := by rfl`

### Three theorems, one using the others: addition commutes

File: `tests/front/ps-add-comm.lf` (the owner's proof set; Lean twin in
`tests/front/s2-proofs.lean`). Lines are the file's own line numbers.

| Line | Text | Part |
| --- | --- | --- |
| 8 | `theorem ps_zero_add` | start, **name** |
| 9 | `  Nat explicit: n` | **binder**: a parameter `n`, a natural number |
| 10 | `  0 n + n =` | **statement**: `0 + n = n` |
| 11 | `:= by` | `:=`, `by` |
| 12 | `  n by-induction-with` | **tactic**: induction on `n`; it opens a block of alternatives |
| 13 | `  \| zero =>       by-rfl` | **case alternative** for `n = 0`, with its tactic |
| 14 | `  \| succ k ih =>  by-rw[ ' Nat.add_succ ih ]` | **case alternative** for `n = k + 1`; `k` and the hypothesis `ih` are named here; the tactic rewrites with two rules |
| 15 | `  by-end` | closes the block of alternatives |
| 16 | `end ps_zero_add` | **end** |
| 17 | `theorem ps_succ_add` | start, **name** |
| 18 | `  Nat explicit: n  Nat explicit: m` | two **binders** |
| 19 | `  n Nat.succ m + n m + Nat.succ =` | **statement**: `succ n + m = succ (n + m)` |
| 20 | `:= by` | `:=`, `by` |
| 21 | `  m by-induction-with` | **tactic**: induction on `m` |
| 22 | `  \| zero =>       by-rfl` | **case alternative** (zero) |
| 23 | `  \| succ k ih =>  by-rw[ ' Nat.add_succ ih ' Nat.add_succ ]` | **case alternative** (successor) |
| 24 | `  by-end` | closes the alternatives |
| 25 | `end ps_succ_add` | **end** |
| 26 | `theorem ps_add_comm` | start, **name** |
| 27 | `  Nat explicit: n  Nat explicit: m` | two **binders** |
| 28 | `  n m + m n + =` | **statement**: `n + m = m + n` |
| 29 | `:= by` | `:=`, `by` |
| 30 | `  m by-induction-with` | **tactic**: induction on `m` |
| 31 | `  \| zero =>       by-rw[ ' ps_zero_add ] by-rfl` | **case alternative**; `ps_zero_add` is the theorem of lines 8-16, **used as a rewrite rule**; the second tactic, `by-rfl`, closes what is left |
| 32 | `  \| succ k ih =>  by-rw[ ' Nat.add_succ ih ' ps_succ_add ]` | **case alternative**; uses `ps_succ_add`, lines 17-25 |
| 33 | `  by-end` | closes the alternatives |
| 34 | `end ps_add_comm` | **end** |

Each statement in three forms:

| Theorem | Mathematics | LeanForth statement | Lean |
| --- | --- | --- | --- |
| `ps_zero_add` | for every natural n: 0 + n = n | `0 n + n =` | `theorem ps_zero_add (n : Nat) : 0 + n = n` |
| `ps_succ_add` | for all n, m: (n + 1) + m = (n + m) + 1 | `n Nat.succ m + n m + Nat.succ =` | `theorem ps_succ_add (n m : Nat) : Nat.succ n + m = Nat.succ (n + m)` |
| `ps_add_comm` | for all n, m: n + m = m + n | `n m + m n + =` | `theorem ps_add_comm (n m : Nat) : n + m = m + n` |

The Lean proof of `ps_add_comm`, for comparison:

```lean
theorem ps_add_comm (n m : Nat) : n + m = m + n := by
  induction m with
  | zero => rw [ps_zero_add]; rfl
  | succ k ih => rw [Nat.add_succ, ih, ps_succ_add]
```

(`Nat.succ n` is "the successor of n", that is n + 1. The tick `'` before
a theorem's name, as in `' Nat.add_succ`, means "the theorem itself, as
a rewrite rule"; see [D.5](#d5-by-rw--by-rewrite-).)

---

### Writing a statement: the forms a first proof needs

Every form below was written by an independent checker from this reference and accepted by
`bin/leanforth check` (the done checks of 2026-11-21 to 2026-11-25 under
`docs/development/done-checks/`). A theorem is `theorem NAME`, then its variables and hypotheses, then the
statement, then `:= by`, the tactics, and `end NAME`. Everything is postfix: the parts first, the symbol after.

| To say | Write | Lean |
| --- | --- | --- |
| a variable a of type Nat | `Nat explicit: a` | `(a : Nat)` |
| a hypothesis h that a = b | `a b = explicit: h` | `(h : a = b)` |
| the statement a = b (the last formula, with no `explicit:`) | `a b =` | `: a = b` |
| a function applied: succ a | `' Nat.succ a $` (function second, value on top) | `Nat.succ a` |
| succ a = succ b | `' Nat.succ a $ ' Nat.succ b $ =` | `Nat.succ a = Nat.succ b` |
| P and Q | `a b = b a = ∧` | `a = b ∧ b = a` |
| A and (B and C), Lean's `A ∧ B ∧ C` | `A B C ∧ ∧` | `A ∧ B ∧ C` |
| (A and B) and C | `A B ∧ C ∧` | `(A ∧ B) ∧ C` |
| P or Q | `a b = b a = ∨` | `a = b ∨ b = a` |
| not P; a is not b | `a b = ¬` | `¬ a = b`; `a ≠ b` |
| P if and only if Q | `a b = b a = ↔` | `a = b ↔ b = a` |
| there is an x equal to a | `' Eq a $ Exists` | `∃ x, a = x` |
| there is an x with x + x = 4 | `Nat explicit: x  x x + 4 =  ∃` | `∃ x : Nat, x + x = 4` |
| for every n, n + 0 = n | `Nat explicit: n  n 0 + n =  ∀` (or `forall`) | `∀ n : Nat, n + 0 = n` |
| if a = b then b = a | `a b =  b a =  →` (or `->`) | `a = b → b = a` |
| a function f from Nat to Nat, and f 0 | `Nat Nat → explicit: f`, then `0 f` | `(f : Nat → Nat)`, `f 0` |
| the function x ↦ x + 1 | `Nat explicit: x  x 1 +  fun` (or `λ`) | `fun x : Nat => x + 1` |
| a is at most b, as a hypothesis and as the statement | `a b ≤ explicit: h`, `a b ≤` | `(h : a ≤ b)`, `: a ≤ b` |
| the statement True | `True` on the statement's line | `: True` |
| a hypothesis of an empty or trivial type | `False explicit: h`, `True explicit: h`, `Empty explicit: x` | `(h : False)` |
| an "and" hypothesis | `a b = b a = ∧ explicit: h` | `(h : a = b ∧ b = a)` |

**Why the proof layer is not all reverse Polish** (owner, 2026-11-25;
[OWNER_DECISIONS.md](../project/OWNER_DECISIONS.md), "The proof layer's syntax stays"). Terms and
propositions are postfix (`a b ≤`, `a 1 + b 1 + =`), and so is a tactic with one argument (`' h by-exact`).
Lists and blocks are parsing words that read ahead to their closer: `by-rw[ ' r1 ' r2 ]`,
`by-simp-only[ ' h ]`, `at[ h1 h2 ]`, `by-try ... by-end`, `{ ... }`. The alternatives, a list built first
(`[ ' r1 ' r2 ] by-rw`) and a block as a quotation before its word (`[: by-rfl ;] by-try`), were considered
and not taken: a proof then reads line for line beside its Lean text (`rw [r1, r2]`), parsing words are
ordinary Forth (`:`, `s"`, `if ... then`), the opener is known when a list starts so a forgotten closer is
reported there, and the reader builds a tree of steps that runs later, so a quotation adds nothing.

Three things that trip a first attempt. A tactic needs `:= by`; a bare `:=` before a tactic is error 81. A
binder word inside the statement belongs to the next `∀`, `fun` or `∃`; one that none closes before `:=` is a
parameter of the theorem ([Binders inside terms](#binders-inside-terms)). When
the goal is a negation `¬ p` or `a ≠ b`, `' k by-exact` with a `k` of that type is accepted, given the
elaboration data (format 4.3, whose list of merged binders says the library's `Not` keeps its own binder
kind); without that data it is not supported yet (133). From a `k` that contradicts the goal use
`' k by-absurd`, or `by-contra[ h ]` and go on from `h`. The line that gives your theorem's verdict is `NAME: accepted`; the lines
before it are the library's declarations, and a file stops at its first error.

## Reading this reference

### How a file is read

**A file is Forth text; LeanForth words are the only words Forth sees.**
The file is read by Forth's own text interpreter, one line at a time
(`lfa-eval-line`, `src/author/runner.fs:185`: the line goes to Forth's
`EVALUATE`). Before each line, the runner sets Forth's *search order*
(the list of wordlists in which Forth looks a token up) to exactly three
wordlists, searched in this order (`lfa-order!`, `src/author/groups.fs:52`):

1. `lf-words`: the fixed LeanForth words (`theorem`, `explicit:`, `by-rfl`,
   `+`, `=`, `:=`, `end`, ...);
2. `lf-locals`: the names the current declaration has introduced
   (its variables, universe parameters and hypotheses);
3. `lf-consts`: the names of constants (the declarations made so far in
   the file and, with `--env`, the library's).

The three are ordinary Forth wordlists, but they are *private*: the caller's
own search order is saved before the run and restored after it
(`lfa-save`, `lfa-restore`, `runner.fs:93-99`). **Ordinary Forth words are
not reachable.** `dup`, `+` (as Forth's addition), `:`, `.` and the like are
not in the search order, so a `.lf` file cannot call them or define a Forth
word; the `+` you write is LeanForth's `+`, which builds an addition, not
Forth's. A token that no one of the three lists has and that is not a plain
decimal number is an error (codes 1 and 35).

**When a word runs.** The interpreter is in *interpret state* (Forth's
default, as opposed to compiling a `:` definition). In that state the
interpreter takes each token, finds its word and runs it at once, left to
right. So a LeanForth word runs at the moment the interpreter reaches it
in the text. The words do not make a program and run it later; most of them
only record something (a value on the stack, a binder, a tactic step).
Natural form adds one delay: the words before `end NAME` only record, and the
real work (turning the record into mathematics and running the tactics)
happens when `end NAME` is read ([below](#when-things-happen)).

**"Immediate".** In Forth an *immediate* word is one that runs even while
Forth is compiling a definition. LeanForth words are not immediate and do
not need to be: the file is never read in compile state. A run started
while Forth is compiling is refused (error 45, `runner.fs:133,184`), and
every line must end with Forth still interpreting. This page does not use
"compile time" in any other sense.

**Other facts about the reading.** A token that is a plain decimal number of at
most nine digits is a number; any other token that is no word is an error
(codes 1, 35). Names are case-sensitive even though Forth is not
(`groups.fs:12-20`). A line must have fewer than 1024 characters (error 39).

### When things happen

The file runs from the top to the bottom. Between declarations the words
are `namespace`, `open`, `end` (of a namespace), `kernel-form`, comments,
and an expression followed by `#check`; a file that stops inside a
declaration or with values left is error 33. `theorem NAME` (or `def`,
`axiom`) opens a declaration; binders, statement, `:=` and proof follow;
`end NAME` closes it.

1. *While the lines are read*, each word acts at once: it takes values off
   the stack and leaves new ones, and adds binders and tactic steps.
2. *At `end NAME`*, in natural form, the elaborator turns the recorded
   syntax into complete mathematical expressions, the tactics run, and the
   result is handed over as a finished declaration (`lfn-end-declaration`,
   `reader.fs:192`; `lft-end-proof`, `tactic-syntax.fs:312`).
3. *After the whole file has run*, `bin/leanforth check` hands every
   finished declaration to the kernel (`src/cli/check-lf.fs:196`).

The first error ends the run; later text is not read.

### Natural form and kernel form

In **natural form** you write `0 n + n =` and the elaborator (see
[elaboration](#elaboration)) supplies what Lean would infer: which type
each number has, which `+` is meant, hidden arguments. In the **kernel
form** nothing is inferred: every hidden argument and universe level is
written out, and a few words (`^` as a level, `level+`, `var#`) exist only
there; `fun`, `forall` and `->` exist in both, in kernel form around
finished kernel terms. The kernel form is what the checker finally works with.

### Postfix order, and what the symbols mean

**Postfix order.** An argument is written before the word that uses it.
`0 n + n =` means: push `0`; push `n`; `+` takes those two and builds the
sum `0 + n`; push `n`; `=` takes the sum and `n` and builds the claim
"`0 + n` equals `n`". In Lean it is `0 + n = n`. A name takes as many values
from the stack as the thing it names has explicit arguments, so
`xs List.length` is Lean's `xs.length`.

**`=` is never assignment.** In LeanForth, `=` builds the *proposition*
"a equals b": a statement that may be true or false and is to be proved. It
stores nothing and compares nothing at run time. `0 1 =` is a perfectly good
statement (a false one, which no proof can establish).

| Symbol | Say it as | What it is |
| --- | --- | --- |
| `=` | "equals" | builds the proposition "a equals b" from two values; never assignment |
| `:=` | "is proved by" (after a theorem's statement), "is defined as" (in a definition) | ends the statement and starts the proof (or, for `def`, the value) |
| `=>` | "gives" or "then" | ends the header of a case: `\| zero =>` reads "in the case zero: ..." |
| `\|` | "case" (from "bar") | starts one case alternative of an induction |
| `'` | "tick" | `' NAME` means "the theorem or function NAME itself, not applied to anything"; used for rewrite rules |
| `#check` | "check" | prints the type of the value before it; asserts nothing |
| `rfl` (here `by-rfl`) | "reflexivity" | the tactic that closes `a = a`, also when the two sides only become the same after computing |
| `by` | "by" | says the proof that follows is a list of tactics |
| `⊢` | "proves" or "turnstile" | in a printed goal, separates the hypotheses (left) from what is still to prove (right) |
| `$` | "apply" | gives a function one more argument |
| `≤` | "is at most" | builds the proposition "a is at most b" |
| `<` `>` `≥` | "is less than", "is greater than", "is at least" | build the proposition comparing a and b |
| `≠` | "is not equal to" | builds the proposition "a is not b" (Lean's `Ne`) |
| `-` `/` `%` | "minus", "divided by (rounding down)", "remainder" | arithmetic of two values; on `Nat`, `10 20 -` is 0 |
| `^` | "to the power" | `2 10 ^` is 2¹⁰; the exponent does not help choose the number type |
| `¬` `∧` `∨` `↔` | "not", "and", "or", "if and only if" | build propositions from propositions |
| `divides` | "divides" | `3 12 divides` is "3 divides 12": 12 is a whole multiple of 3. A proposition, true or false; not the division `/`, which gives a number. Lean's `Dvd.dvd`, which Lean writes `3 ∣ 12` |

**Divides and the case bar.** Write divisibility with the word `divides`. Lean
writes it with a sign of its own, and that sign looks the same as the bar that
starts a case of an induction; they are two different characters that the eye
cannot tell apart, so do not try to: tell them by where they stand.

- A bar **between two values in a goal**, as in `⊢ 3 ∣ 12`, is always "divides".
  LeanForth prints goals in Lean's notation, so you will see it there.
- A bar **at the start of a line of a proof**, as in `| zero => by-rfl`, always
  starts a case. That one you type, with the bar key.
- For "divides" you never type a bar. `divides` is LeanForth's own word (Lean
  has none); `Dvd.dvd`, Lean's name, means the same; Lean's sign is read too,
  so text copied from Lean works. The bar key where "divides" was meant
  (`3 12 |`) is refused (error 81), never read as divisibility.

**How to type each symbol.** Every symbol word that is not ASCII has a
spelling a plain keyboard types. Where pinned Lean 4.35.0 has an ASCII
notation (`<=` `>=` `/\` `\/` `<->`), it is the same notation as the
symbol, so it means the same thing and builds the same term node for node
(checked: `tests/front/tactics/decide/dc-ascii.lf` against
`dc-symbols.lf`, and `sy-vars.lf` against pinned Lean). Elsewhere the
spelling is the constant's name, which LeanForth already reads as a name.
That is an ordinary use of the name, not the notation, and it differs in
two cases, as in Lean:

- `Ne` is a plain function, while `≠` compares like `=`: when the two sides
  have different number types, Lean converts one for `n ≠ i` (`@Ne Int ↑n i`)
  but refuses `Ne n i`. LeanForth does the same (batch 13): `n i ≠` is
  `@Ne Int ↑n i`, and `n i Ne` Lean's application type mismatch (222).
- A typed `Not` (or `Dvd.dvd`) is looked up like any name, so inside a
  namespace that has its own `Not` it means that one; `¬` always means the
  root `Not`.

Otherwise `Not` and `Dvd.dvd` build exactly what `¬` and `∣` stand for, and
`Ne` what `≠` builds when both sides have one type:

| Symbol | Type it as | Lean's definition (Lean 4.35.0 `src/lean/Init/`) |
| --- | --- | --- |
| `≤` | `<=` | `infix:50 unicode(" ≤ ", " <= ") => LE.le` (Notation.lean:375) |
| `≥` | `>=` | `infix:50 unicode(" ≥ ", " >= ") => GE.ge` (Notation.lean:377) |
| `∧` | `/\` | `infixr:35 unicode(" ∧ ", " /\\ ") => And` (Notation.lean:404) |
| `∨` | `\/` | `infixr:30 unicode(" ∨ ", " \\/ ") => Or` (Notation.lean:405) |
| `↔` | `<->` | `infix:20 " <-> " => Iff` beside `infix:20 " ↔ " => Iff` (Core.lean:196-197) |
| `≠` | `Ne` (`3 4 Ne`) | `infix:50 " ≠ " => Ne` (Core.lean:880); Lean has no ASCII form (`!=` is Bool's `bne`) |
| `¬` | `Not` (`p Not`) | `notation:max "¬" p:40 => Not p` (Notation.lean:406); no ASCII form |
| "divides" (Lean's sign `∣`) | `divides` (`3 12 divides`), or Lean's name `Dvd.dvd` | `infix:50 " ∣ " => Dvd.dvd` (Notation.lean:280); Lean has no ASCII form, and `divides` is LeanForth's own word for the same constant (owner, 2026-11-20) |

`< > - / % ^ + * =` are ASCII already. The words are LeanForth's only
while a text runs (the runner searches only LeanForth's word lists), so
they never change Forth's own `-`, `/` or `<=`, and `\/` is a word of its
own, never the comment word `\`.

### Stack comments, parsed text and placeholders

The *stack* column shows only the data stack, in Forth notation
`( before -- after )`: what the word takes from the stack and what it
leaves, the top of the stack rightmost. Text that a word reads *itself*
from the rest of the line (it is *parsed*, in Forth's term) is never on
the stack. It is written in capitals in the *word* column, after the word,
as you type it. Text a parsing word reads is not run as words: in
`theorem foo` the token `foo` is a name for the word to use, not a word to
run. A parsing word that finds no token left on its line stops the run with
error 2.

**Placeholders** (the capitals in the word column), each defined once:

| Placeholder | What you write there |
| --- | --- |
| `NAME` | one name token: the name of a declaration, a universe parameter, a namespace, a label, or a constant (see [name](#name)) |
| `VAR-NAME` | one name token that becomes a new variable (the parameter a binder adds) |
| `HYP-NAME` | one name token that becomes a new hypothesis or a case's variable, for example `k` and `ih` in `\| succ k ih =>`; or `_` for one you will not use |
| `CASE-TAG` | the name of one case of an induction, as the type defines it: `zero` or `succ` for `Nat`; `nil` or `cons` for `List` |
| `KIND` | one of the words `theorem`, `def`, `axiom`, `import-stub` |
| `TEXT` | free characters, up to the closer the entry names (the end of the line, a `)`, or a `"`) |
| `...` | zero or more further tokens of the same sort, up to the terminator the entry names (for example `=>`) |

Examples of how the entries use them:

| Written | Meaning |
| --- | --- |
| `universe NAME` with stack `( -- )` | the word parses the next token on its line (one name) and leaves nothing on the stack |
| `by-case: CASE-TAG HYP-NAME ... =>` | it parses the case tag, then any number of hypothesis names, up to and including the terminator `=>` |
| `note" TEXT"` | it parses the characters up to the next `"` on the same line |
| `explicit: VAR-NAME` with stack `( v -- )` | it takes a value from the stack (the variable's type) and also parses a name |
| `+` with stack `( t1 t2 -- t3 )` | an ordinary word: two values in, one out |

### The stack letters: what a value is

In stack comments `t` is a *term* (a mathematical expression: see
[term](#term)), `s` a *statement* (a term that is a proposition), `v` any
LeanForth value, `c` a constant waiting for universe levels, `l` a universe
level or a plain number, and `n` a plain number. Several others are one-off:
`f` a function, `a` and `b` operands, `r` a rewrite rule.

**What such a letter is in memory.** Every one of them, `t`, `s`, `v`, `c`
and a level, is *one Forth cell* on the data stack. For all but plain
numbers the cell is a **negative number** `-(k+1)`: `k` is an index into
LeanForth's item store, a table of records, one per value made in the
current declaration, a heap store that grows as values are made (`lfa-items`, `src/author/values.fs`).
The record says what the value is (kind: term, level, name, constant,
or in natural form a syntax node) and holds the index of the expression
node in the term store (`src/core/terms.fs`). A plain number `n` is an
ordinary non-negative cell; a level written as a number is read as that
level. Natural form works in two steps: the cell first stands for a syntax
node; the elaborator makes the real expression at `end NAME`.

**What you can do with a value:** pass it to a word that takes one
(`+`, `=`, `$`, `explicit:`, `by-exact`, ...). A value can be used **once**:
the word that takes it marks it used, and a second use is error 34. A value
can be used only in the declaration and binder that made it. There is nothing
to inspect: Forth's `@` and `.` are not even in reach.

**Why it is not a Forth address.** An address could be copied and used again,
and could point at memory that has since been reused; the cell is an
index that is checked every time (a number, a used or stale value stops the
run, error 34), so a copy of a value can never stand for an expression
twice or after its binder has closed. The checker never trusts the cell
itself anyway; it checks the finished expression.

**The value stack.** The values LeanForth builds live on Forth's data stack
(called "the stack" in the tables). A word that needs `n` values checks that
they are above the *frame*: the stack depth where the innermost open binder
or the declaration began (`lfa-args`, `src/author/scopes.fs:83`); too few
is error 3. So the stack of one declaration is empty when it starts (error
15) and holds exactly one value, the statement, when `:=` comes.

### What the words change

The tables' "What it changes" column names the following parts of the
author's working state. Each is defined here once and in plain words.

| Name in the tables | What it is |
| --- | --- |
| the declaration | the record of the declaration being built: its kind, name, universe parameters, statement, proof, protected flag (`lfa-current` and `lfa-decls`; `src/author/declarations.fs:54-60`, `constants.fs:22-29`). It exists from `theorem NAME` to `end NAME`. See [declaration](#declaration) |
| the binder list | the parameters opened so far, innermost last: for each its name, kind, type and where it began (`lfa-binders`, `src/author/scopes.fs:20-28`). See [binder](#binder) |
| the locals | the names in the wordlist `lf-locals`: one word for each variable, universe parameter and hypothesis, made as the name is introduced and removed when its binder or block ends (`groups.fs`; `declarations.fs:111,119`). See [locals](#locals) |
| the value stack | Forth's data stack, as above |
| the syntax record | in natural form, the recorded syntax of the statement and proof, kept until `end NAME` (`lfn-decl`, `src/front/reader.fs:46-51`) |
| the tactic steps | the list with one entry per tactic word read, in order (`tac-steps`, `tac-args`; `src/front/tactic-syntax.fs:96-124`) |
| the goal list | while tactics run (at `end NAME`), the goals still to prove (`src/front/goals.fs`, `lf-goals`) |
| the namespaces | the namespaces entered and opened (`lfa-spaces`, `src/author/namespaces.fs:104-113`) |

---

## Glossary of concepts

Each concept: one line in plain words, then a few sentences, an example,
and "Lean:" for the Lean spelling. They are in the order a beginner needs
them. For the sense of "term" see [term](#term).

### name

**Meaning:** the label of a declaration, variable, universe parameter or
namespace.

A name is a *token*, that is, text between blanks (space, TAB, line ends).
It may hold any characters a line may hold (letters of any language, digits,
`_`, `'`, `!`, `?`, ...), except control and formatting characters (error 46).
A dot separates the *parts* of a name: `Nat.add_succ` has the parts `Nat`
(a namespace) and `add_succ`. A name has no empty part (`.a`, `a.`, `a..b`
are error 30). For the name of a declaration, universe, namespace or
hypothesis, a first character that is a digit, or one of `+ - # $ % & '`
with more text after it, is refused (error 30; error 35 for such a token
that is no name at all). A binder's name may look like a number: it then
gets no word, and `n var#` refers to the binder. A binder's name is never a
reserved word, one of LeanForth's own words (`fun`, `Prop`, `:=`, `at[`, `?_`,
`by-exact` and every other tactic word: `src/present/print-forth.fs`'s
list and the tactic files' words), whose word its variable would hide
(error 78); `_` is the exception, a name as Lean's own `_` binders are (a
match's `Unit` argument, written so by `bin/leanforth print --lf`). A part that is only digits
is a number part (no leading zero; at most 18 digits on a 64-bit host, 9 on
a 32-bit one); `«123»` (with the guillemets) is the string `123`. Names are
case-sensitive: `n` and `N` differ. A declaration's full name may be 256
characters (error 62). `[anonymous]` is the name of a binder that has none.
*Hygienic names* are Lean's invisible names made by macros (`HAdd.hAdd✝`);
you never write them. LeanForth uses them for its operator words: `+` means
the global constant `HAdd.hAdd`, whatever local variable or namespace is
around (`src/front/syntax.fs:19-21`). Example: `Nat.add_succ`. Lean:
identifiers (`Nat.add_succ`, `n`, `zero_add''`).

### declaration

**Meaning:** a named item added to the library: a theorem, definition or
axiom.

A declaration has a name, a type, and sometimes a value. A **theorem** has
a statement (its type, a proposition) and a proof (its value): once proved it
is a fact you can use by name. An **axiom** has a statement and no proof: it
is assumed, and every theorem that uses it reports it (`axioms: none` is the
good case). A **def** (definition) has a type and a value that is data or a
function. `import-stub` stands for a constant that a library would provide;
the checker refuses it. Example: `theorem ps_zero_add ... end ps_zero_add`.
Lean: `theorem`, `axiom`, `def double (n : Nat) : Nat := n + n`.

### binder

**Meaning:** a parameter: a variable, with its type, that the declaration
is stated for.

Before `:=`, the binders are the *parameters* of the declaration; a user of
the theorem supplies a value for each explicit one. In LeanForth a binder is
written as its type, a binder word and its name: `Nat explicit: n` adds the
parameter `n`, of type `Nat`, to the theorem being written. It is not a
definition of `Nat`. Example: `Nat explicit: n` in `ps_zero_add`. Lean:
`(n : Nat)`.

**Binder kinds.** *Explicit* (`explicit:`), Lean's `(x : T)`: the user of the
theorem supplies it. *Implicit* (`implicit:`), `{x : T}`: Lean infers it from
other arguments. *Strict implicit* (`strict-implicit:`), `⦃x : T⦄`: like
implicit, but filled in only once a later explicit argument is given.
*Instance* (`instance:`), `[x : T]`: Lean finds it by *instance search*
(looking up a registered fact such as "Nat can be added"). The kind decides
how many arguments a name takes from the stack: only the explicit ones
(`src/present/binder-table.fs:36-39`).

### locals

**Meaning:** the names that are valid only inside the declaration being
written.

When a binder is opened, a word with the binder's name is added to the
wordlist `lf-locals`, so that writing `n` in the statement or proof refers to
the parameter. The same happens for universe parameters and for the
hypotheses a tactic names. These words are removed when their binder or block
ends, or at `end NAME`; nothing outside the declaration sees them. A name
spelt like a number gets no word. Lean: the local context (`n : Nat` above
the turnstile).

### statement, statement tree

**Meaning:** the proposition a theorem asserts; the *statement tree* is
that proposition as the syntax recorded so far.

The statement is the one value left on the stack when `:=` is read: for
`0 n + n =` it is "0 + n = n". It is a *type*: the proof is a value of that
type. In natural form the statement is first kept as a *syntax tree* (a tree
of the words you wrote: the `=` with the `+` below it, and so on) in the
syntax record, until `end NAME` turns it into a full expression.
Example: line 10 of `ps-add-comm.lf`. Lean: the text between `:` and
`:=` in `theorem t : statement := ...`.

### term

**Meaning:** a mathematical expression the kernel can check, of any
kind.

*Term* in this page always has the mathematical (Lean) meaning: a number,
a variable, a function, an application `f a`, a proposition such as
`0 + n = n`, or a proof. Every term has a *type*: `n` has type `Nat`; a
proof has as its type the proposition it proves. A *proof term* is a term
whose type is a theorem's statement; the kernel checks proof terms. (The
words "value" and "cell" are used for what lies on the Forth stack, which
stands for a term; see [the stack letters](#the-stack-letters-what-a-value-is).)
Example: `0 + n = n` is a term of type `Prop`; `Nat.zero_add n` is a term
whose type is that proposition. Lean: terms, types, proof terms.

### natural form and kernel form

**Meaning:** the two spellings of LeanForth text.

Natural form is how people write: you give what Lean would write and
leave the hidden parts out. Kernel form is the complete version, in which
every hidden argument is spelt out; it is what the kernel finally checks.
Elaboration (below) turns the first into the second. The checker accepts
both file kinds; a file starts in natural form unless its first
declaration-level word is `kernel-form`. Example: natural
`theorem t  0 0 + 0 =  := by  by-rfl  end t` (`tests/front/s1-rfl.lf`);
kernel form `tests/author/01-identity.lf` (below, section A.2). Lean: the
source text versus the fully elaborated expression.

### goal, hypothesis

**Meaning:** a goal is something still to be proved; a hypothesis is
something assumed while proving it.

While tactics run, a *goal* is a statement still to be proved, together with
what may be assumed. A *hypothesis* is one of those assumptions: a variable
`n : Nat`, or an assumption `ih : 0 + k = k`. A tactic step changes the goal
list: it closes a goal, or replaces it by simpler ones. Lean prints a goal as
`n : Nat ⊢ 0 + n = n` (read: from the hypothesis `n : Nat`, it proves
`0 + n = n`).

### tactic, tactic step, alternative

**Meaning:** a tactic is a command that changes the goal list; a *tactic
step* is one use of a tactic in the file; an *alternative* is the part of an
induction that handles one case.

A tactic tells the system how to build the proof: `by-rfl` ("the two sides are
equal by computation"), `by-exact` ("this expression is the proof"),
`by-rw[ ... ]` ("rewrite with these equations"), `by-induction-with` ("prove
it for zero, and from `k` to `k + 1`"). Each tactic word read adds one *step*
to the step list; the steps run at `end NAME`. An *alternative* is
`| CASE-TAG HYP-NAME ... =>` followed by the tactics for that case, for
example `| succ k ih => ...`: the tag names the case, the names after it
name that case's variables and hypotheses. The tactics only build a proof
term; the kernel checks it. Lean: `rfl`, `exact`, `rw`, `induction ... with`.

### namespace

**Meaning:** a prefix that groups names.

`Nat.add_succ` lives in the namespace `Nat`; inside `namespace Nat`,
`add_succ` alone finds it. A *protected* declaration is not found by its short
name through a namespace: `protected theorem Nat.foo` can be written
`Nat.foo` even inside `namespace Nat`, but not `foo`. `private` (visible only
in its file) has no LeanForth word. A name is looked up as Lean's
`resolveGlobalName` does (`src/core/resolve-name.fs`, which the converter
shares): `_root_.N` is `N` itself; else `P.N` for the current namespace `P`
and each one around it, innermost first; else a dotted `N` itself; else `N`
and `O.N` for each namespace `O` open, which must be one constant (error 27).
A short name that reaches a library constant through a namespace or an open
stops (error 55): the library's export does not say which constants are
protected. Lean: `namespace`, `open`, `protected`, `private`.

### Sort and universe level

**Meaning:** every expression that is a type has a *sort*, a kind of "size
class", given by a number called the *universe level*.

The worked example:

| Expression | Is | Sort it belongs to |
| --- | --- | --- |
| `0 + 0 = 0` | a proposition | `Prop`, which is `Sort 0` |
| `Nat` (the natural numbers) | an ordinary type | `Type`, which is `Sort 1` (so `Nat : Type`) |
| `Type` | a collection of types | `Type 1`, which is `Sort 2` (so `Type : Type 1`) |
| `Type 1` | a bigger collection | `Type 2`, which is `Sort 3` |

So `Sort l` is the sort at level `l`; `Prop = Sort 0`; `Type l = Sort (l + 1)`.
Each is one level up from what it contains. **Why levels exist:** if `Type`
held itself (`Type : Type`), one could build "the collection of all
collections that do not contain themselves", and the system would prove
false statements (Russell's paradox, in its type-theory form). Putting every
collection one level above its members avoids it. A *universe parameter*
is a level variable, `u`, that makes a declaration generic: `identity.{u}
{A : Sort u} (a : A) : A` holds for types of every level. `universe u`
after the declaration's name introduces one. In practice you need one only
when a statement is about an arbitrary type (`A : Sort u`, "for every type
A"); a statement about `Nat` or lists of `Nat` needs none. Lean: `Sort u`,
`Type u`, `Prop`, `universe u`; LeanForth's natural form: `u Sort`, `u Type`,
`Prop`, `universe u` ([Sorts and levels](#sorts-and-levels-in-natural-form)).

### elaboration

**Meaning:** completing what you wrote into a full expression.

Lean's elaborator finds the type of each part, supplies hidden arguments,
finds instances and decides what a numeral like `0` means (here `OfNat Nat
0`, "the number 0 as a natural"). LeanForth's elaborator (`src/front/`) does
the same steps, at `end NAME` or at `#check`, as the pinned Lean does; see
[ELABORATION.md](ELABORATION.md). Lean: the elaborator.

### kernel

**Meaning:** the small program that checks proof terms.

The kernel accepts an expression only if its type is correct. Words,
elaborator and tactics are untrusted; only an accepted kernel check makes a
theorem true. After a theorem is accepted the checker lists the *axioms* its
proof depends on (`accepted; axioms: none`). A proof closed with `by-sorry`
depends on `sorryAx`: it is accepted but reported NOT PROVED. Lean: the
kernel (`Lean.Environment.addDecl`).

### motive

**Meaning:** the statement-valued function that an induction or a rewrite
works with.

Induction on `n` in `0 + n = n` uses the function `fun n => 0 + n = n`: the
zero case proves it at zero, the step case from `k` to `k + 1`. For a
rewrite with `a = b`, the motive is the goal with `a` replaced by a
variable. LeanForth builds it as Lean does and type-checks it (errors 212,
216, 217). Lean: the motive of `Nat.rec`; `Eq.mpr`.

### rewrite rule

**Meaning:** an equation `a = b` used to replace `a` by `b` in the goal.

A rule is a proof of an equation: a hypothesis written by name, or a
theorem written `' NAME`. Rewriting finds the left side of the equation in
the goal and replaces it by the right side. **Worked example.** The goal is
`0 + (k + 1) = k + 1`. The rule is `Nat.add_succ : n + succ m = succ (n + m)`
("adding a successor: n plus the successor of m is the successor of n plus
m"). The rule's left side, `n + succ m`, matches the goal's left side
`0 + succ k` (written `k + 1` above) with `n := 0` and `m := k`. Each match
is replaced by the right side, `succ (0 + k)`. The goal after the rewrite
is `succ (0 + k) = succ k`. A second rule, the hypothesis `ih : 0 + k = k`,
now matches `0 + k` and turns the goal into `succ k = succ k`, which `rfl`
closes. In LeanForth: `by-rw[ ' Nat.add_succ ih ]`. Lean: `rw [Nat.add_succ, ih]`.

---

## Errors

The first error stops the run. Every error prints:

- its **code**, a number that stays the same (`error 97`);
- the **position**, `line:col` (line and column of the place);
- the **token** where it stopped (the word or name being read);
- a **message in plain English**. For errors about the mathematics (a
  proof step that does not work), the message is Lean's own text; the goals
  are printed below it, as Lean prints them. Terms in the message name
  things as those goals do: a hypothesis that cannot be written (an
  inaccessible `n`) prints as `n✝`, a metavariable made for an unnamed
  binder as `?a✝` (`tests/front/s2w-case-under.lf`, `s2w-rw-lt.lf`).

Example, from the done-check `docs/development/done-checks/2026-11-14-s1.md`
(file `tests/front/s1-rfl-wrong.lf`, which claims `0 + 0 = 1` by `rfl`):

```text
error 97 at line:col 8:3 (token by-rfl): Tactic rfl failed:
  The left-hand side / 0 + 0 / is not definitionally equal to the right-hand side / 1 / ⊢ 0 + 0 = 1
```

(Printed on one line in the checker; wrapped here.) Read it: error 97, the
tactic `rfl` failed, at line 8, column 3, at the token `by-rfl`; the two sides
`0 + 0` and `1` are not the same once computed. The checker also exits
with a status: 2 not supported, 3 out of fuel, 4 refused ([F.2](#f2-the-commands)).
Tests pin the codes, never the wording. The catalogue of messages is
`src/author/errors.fs`; the codes with their causes are listed in
[the programming reference](../programming/LEANFORTH_WORDS.md#errors).

---

## A. Theorems

### A.1 Glossary

Errors named in the "Function" cells are codes of `src/author/errors.fs`.

| Word | Takes from the stack | How it reads the line | What it creates or changes | What it does |
| --- | --- | --- | --- | --- |
| `theorem NAME` | `( -- )` | reads one name from its line | opens a new [declaration](#declaration) of kind theorem, with no binders yet; the word NAME exists only after `end NAME` | Starts a theorem named NAME inside the current namespace; errors 458 inside a list (at the list's word), 2 no name, 14 inside a declaration, 15 values on the stack, 28 name already declared (also by the library), 30 bad name, 53 `_root_` in the name. |
| `def NAME` | `( -- )` | one name | as `theorem`, kind def | Starts a definition: the same, with a value instead of a proof. |
| `axiom NAME` | `( -- )` | one name | as `theorem`, kind axiom | Starts an axiom: binders and one statement, no `:=`; `end NAME` takes the statement. |
| `import-stub NAME` | `( -- )` | one name | as `theorem`, kind stub | Stands for a library constant; `bin/leanforth check` refuses it (error 48). |
| `protected KIND NAME` | `( -- )` | two names: first the kind word (`theorem`, `def`, `axiom` or `import-stub`), then the name | as that kind, and marks the declaration protected | Starts a declaration that short names cannot reach through a namespace; error 43 when the first token is no kind, 44 when the name has no namespace prefix. |
| `universe NAME` | `( -- )` | exactly one name; a second name is a new token to run | adds a [universe parameter](#sort-and-universe-level) called NAME to the declaration (at most 8): an entry NAME in the declaration's universe list, and a word NAME in the [locals](#locals) | Lets the declaration be generic over the sizes of types: Lean's `universe u` in `def identity.{u} {A : Sort u} (a : A) : A`. It must come right after the declaration's name, before any binder, value or `:=` (error 16), once per name (28), at most 8 (10). |
| `explicit: VAR-NAME` | `( v -- )`: the type of the new variable | one name | adds the **parameter** VAR-NAME of that type to the declaration being written: an entry in the declaration's binder list (name, kind explicit, type, position), and a word VAR-NAME in the locals that stands for the variable until the declaration ends (no word for `[anonymous]` or a number-like name). A user of the finished theorem supplies a value for it | Lean's `(name : T)`. `Nat explicit: n` reads "a parameter `n`, of type `Nat`". Errors 3 no type below, 2 no name, 65 too many binders. |
| `implicit: VAR-NAME` | `( v -- )` | one name | the same entry and word, with kind implicit | Lean's `{name : T}`: Lean infers the argument from the other ones. |
| `strict-implicit: VAR-NAME` | `( v -- )` | one name | as `implicit:`, kind strict implicit | Lean's `⦃name : T⦄`: inferred only once a later explicit argument is given. |
| `instance: VAR-NAME` | `( v -- )` | one name | as `implicit:`, kind instance | Lean's `[name : T]`: found by instance search. Inside the declaration a parameter whose type is a class, of any binder kind, is a local instance: instance search tries it before the global instances, the newest first ([D.11](#d11-by-funext-by-ext-by-infer-instance-by-rename-by-generalize-by-skip-by-done-by-iterate)). |
| `:=` | `( s -- )`: the statement | reads nothing; acts once per declaration | takes the statement off the stack and stores it in the declaration (in natural form as syntax, in kernel form as the finished type); the binders open now become the declaration's parameters | Ends the statement and starts the proof ("is proved by"; in a `def`, "is defined as"). Errors 458 a list still open (at its word), 17 not allowed here (outside a declaration, in an axiom, or a second `:=`), 18 the statement is not exactly one expression or a value sits between binders. |
| `end NAME` | `( -- )` | one name; inside a declaration it completes it, outside it leaves a namespace | completes the declaration: closes its binders around statement and proof, records its type and value, and makes the word NAME for later declarations; or leaves the namespaces | NAME must repeat the declaration's name (error 22) or name the namespaces to leave (22, 23). In natural form it runs the elaborator and the tactics (errors 19 `:=` missing, 20 proof not one expression, 21 binder still open, 82 block open, 86 value left over). |
| `namespace NAME` | `( -- )` | one name, may be dotted | enters one [namespace](#namespace) per part | Between declarations only (error 24); `namespace A.B` enters `A`, then `A.B`; more than 16 namespaces entered and opened together is error 25. |
| `open NAME` | `( -- )` | one name | marks the namespace opened (until the enclosing `end`) | Makes the names of namespace NAME findable by their short names; unknown namespace is error 26. |
| NAME of a constant or variable (a word you never define; the interpreter finds it) | `( v1 ... vk -- v )`: its k explicit arguments | none | takes its arguments, leaves one value | Applies the constant or variable to as many values as its type shows explicit arguments (k; a conclusion headed by a definition such as `≤ < ≠ ¬` is not unfolded, further arguments are given with `$`); errors 1 unknown, 27 ambiguous, 55 a short name of a library constant, 73 the count is not known (see "How many arguments a name takes"). |
| a numeral `0`, `2` | `( -- v )` | none (read by Forth, not a LeanForth word) | pushes a number and remembers where it was written | In natural form Lean's numeral, a plain decimal of at most nine digits; other number forms are error 35. |
| `' NAME` | `( -- v )` | reads the next token without consuming it; natural form only | the next name takes no arguments from the stack | The function or theorem NAME itself, applied to nothing ("tick NAME"); error 59 when no name follows on the line. |
| `$` | `( func value -- func(value) )` | none | the value is on top of the stack, the function second; both are taken and the function applied to the value is left | One more argument: `f a $` is Lean's `f a`, never `a` applied to `f`; `f a $ b $` is Lean's `f a b`. In an `elab` text a name behind its values is whole, also when it left an argument with a default out: `1 f 2 $` is `(f 1) 2` ([LF_TEXT.md](LF_TEXT.md#the-words)). |
| `+` `*` | `( a b -- v )` | none; natural form only (error 58 in kernel form) | takes two values, leaves the sum or product | Lean's `a + b` and `a * b`, as `binop%` of `HAdd.hAdd` and `HMul.hMul`. |
| `-` `/` `%` | `( a b -- v )` | none; natural form only (58 in kernel form) | takes two values, leaves the difference, quotient or remainder | Lean's `a - b`, `a / b`, `a % b`, as `binop%` of `HSub.hSub`, `HDiv.hDiv`, `HMod.hMod` (on `Nat`: `10 20 -` is 0, `17 5 /` is 3). Binary minus only; unary minus is not a word yet. |
| `^` | `( a n -- v )` | none; in natural form "to the power", in kernel form still the universe word | takes the base and the exponent, leaves the power | Lean's `a ^ n`, as `rightact%` of `HPow.hPow`: the exponent is elaborated on its own and does not help choose the number type (owner, 2026-11-20). `2 3 2 ^ ^` is `2 ^ 3 ^ 2`, that is 2⁹. |
| `=` `≤` | `( a b -- v )` | none; natural form only | takes two values, leaves the *proposition* "a equals b" or "a is at most b" | Lean's `a = b` and `a ≤ b`, as `binrel%` of `Eq` and `LE.le`. `=` is never assignment. Typed `≤`: `<=`. |
| `<` `>` `≥` `≠` | `( a b -- v )` | none; natural form only (58 in kernel form) | takes two values, leaves the proposition comparing them | Lean's `a < b`, `a > b`, `a ≥ b`, `a ≠ b`, as `binrel%` of `LT.lt`, `GT.gt`, `GE.ge`, `Ne`. Typed: `>=` for `≥`, `Ne` for `≠`. |
| `¬` `∧` `∨` `↔` `∣` `divides` | `( p -- v )` for `¬`, `( a b -- v )` the others (`divides` is LeanForth's own word for `∣`'s constant) | none; natural form only (58 in kernel form) | takes one or two values, leaves the proposition | Lean's notations `¬p`, `p ∧ q`, `p ∨ q`, `p ↔ q`, `a ∣ b`: exactly the constants `Not`, `And`, `Or`, `Iff`, `Dvd.dvd` (the root ones, as Lean's hygiene gives) applied to the values, as their names would be. Typed: `Not`, `/\`, `\/`, `<->`, `Dvd.dvd`. A library without the constant: error 38. |
| `#check` | `( v -- )` | none; natural form; outside declarations only | counts the check; prints one line `EXPRESSION : TYPE`; adds no declaration | Elaborates the expression with no expected type and prints it with its type; inside a declaration it is error 140 (141 in a tactic block); inside a list (`<< 1 2 #check`) 458 at the list's word. |
| `kernel-form` | `( -- )` | none; acts outside declarations | switches the rest of the run to the kernel form | Error 57 inside a declaration. |
| `\ TEXT` | `( -- )` | the rest of the line | nothing | A comment to the end of the line. |
| `( TEXT)` | `( -- )` | text up to `)` on the same line | nothing | A comment; without `)` on its line it is error 42. |
| `->` `→` | `( a b -- t )` | none; both forms (`→` natural form only) | takes two types, leaves the function type | `A B ->` is Lean's `A → B`; `a b = b a = →` is `a = b → b = a`. In natural form a binder named `a._@._internal._hyg.0`, Lean's, of kind default. |
| `fun` `λ` `forall` `∀` | `( v -- t )` | none; both forms (`λ`, `∀` natural form only) | closes the innermost open binder around the one value above it | A λ (function) or a Π (for all) over that binder, of the binder's kind; see [Binders inside terms](#binders-inside-terms). Errors 13 no binder open, 12 body not one expression, 521 and 522 Lean's checks of an instance binder, 523 a binder named `_` (not supported yet). |
| `∃` | `( v -- t )` | none; natural form only | closes the innermost open binder, which must be explicit (524), around the proposition above it | Lean's `∃ x : T, p`, its macro `Exists fun x : T => p`. |
| `Prop` | `( -- t )` | none; both forms | leaves the sort of propositions, `Sort 0` | Lean's `Prop`. See [Sorts and levels](#sorts-and-levels-in-natural-form). |
| `Type` `Sort` | natural: `( [l] -- t )`; kernel: see the programming reference | none | natural form: takes the value before it only when it is a level (a universe name, `_`, `L n +`, `L M max`, `L M imax`), else none; leaves `Type L` (`Sort (L+1)`) or `Sort L`, `Type` alone `Sort 1`, `Sort` alone `Sort 0` | Lean's `Type u`, `Sort (max u v)`. A bare numeral is never taken: `2 Type` is the numeral 2 and then `Type` (owner, 2026-12-02). See [Sorts and levels](#sorts-and-levels-in-natural-form). |
| `max` `imax` | natural: `( l1 l2 -- l )` | none | when one of the two values before it is a universe name or a level built on one: the level `max l1 l2` or `imax l1 l2` (Lean's mkLevelMax', mkLevelIMax'); otherwise the constant of that name, as before | Lean's `max u v`, `imax u v` in a level. In a term's place, Lean's "Unknown identifier" (455). |
| `^` `var#` `lit#` `proj#` `level+` `level-max` `level-imax` `root:` | see [programming reference](../programming/LEANFORTH_WORDS.md#the-vocabulary) | kernel form only (natural form: error 70) | build kernel expressions and levels | Levels, de Bruijn variables, literals, projections and universe arguments written out. Natural form writes `u 1 +`, `u v max` and `u v imax` instead of `level+`, `level-max`, `level-imax`. |
| `:` | `( e T -- t )` | none; natural form only (58 in kernel form) | takes a term and a type, leaves the term elaborated at that type | Lean's type ascription `(e : T)`: `0 Int :` is `(0 : Int)`; see [Type ascriptions and string literals](#type-ascriptions-and-string-literals). Error 3 with fewer than two values. |
| `s" TEXT"` | `( -- t )` | the text up to `"` on the same line | leaves the string | In natural form Lean's string literal `"TEXT"`, of type `String`: 525 no closing `"` on the line (LeanForth's rule; not supported yet), 526 a backslash (Lean's escapes, not supported yet). In kernel form a sketch's text, as before. |
| `@` NAME | `( a1 … an -- t )` | the name right after it, on the same line; natural form only (58 in kernel form) | the name takes one value for every binder of its type, implicit, strict-implicit and instance ones too (an `optParam` binder's as well: `@` fills none), in Lean's order, and leaves the application | Lean's `@NAME a1 … an`. The empty list of type ℕ, $[\,] : \mathrm{List}\ \mathbb{N}$: `Nat @ List.nil` is Lean's `@List.nil Nat`; `Nat 0 @ Eq.refl` is `@Eq.refl Nat 0`, the proof of $0 = 0$ in ℕ. `_` at an instance binder is found by instance search (`Nat Nat Nat _ 1 2 @ HAdd.hAdd` is Lean's `@HAdd.hAdd Nat Nat Nat _ 1 2`, that is `1 + 2`); a term there is taken as it is. Never elaborated as an eliminator (`@False.rec`), never given an implicit lambda. Errors 2 no name after it, 527 `@ '` (Lean's `@f` with no argument: not supported yet), 528 a syntax word or a number after it, 73 a count that is not known (as without `@`). |
| `**` natural spellings `let:`, `have:`, `show`, `.NAME`, `@ '`, `named:`, `.{ … }`, `++`, `(e :)`, `fun` with patterns and more | `( A B -- t )` etc. | designed: [FE2_TERMS.md §2.2](../design/FE2_TERMS.md) | n/a | Today error 70 in natural form; `let:`, `have`, `by` in kernel form are errors 51 and 52 (`_` is built in natural form since tactic batch 3b, `<< >>` and `⟨ ⟩` since batch 3c, [D](#d-tactics); in kernel form they are 52 and 70). |
| `**` `variable`, `section`, `set_option` | `( -- )` | designed: [FE2_TERMS.md §2.2](../design/FE2_TERMS.md) | n/a | Commands, not built. |

### A.2 The words

**Declarations.** `theorem`, `def` and `axiom` start a declaration on an
empty stack: they read one name from the line, make its record
(`lfa-declare`, `src/author/declarations.fs:90-92`: kind, full name = current
namespace plus NAME, no type, no value yet) and open its scope, in which
binders and values are counted from the current stack depth
(`lfa-open-scope`, line 83). The name becomes a word only at `end NAME`
(`lfa-register`, line 198), so a declaration cannot use itself. A theorem has
binders, then the statement (one term), then `:=`, then the proof (a term,
section C, or `by` and tactics, section D), then `end NAME`. A definition is
the same with a value; an axiom has no `:=`. Lean:
`theorem NAME (binders) : statement := proof`.

**`universe NAME`** reads exactly one token after it (`lfa-name-token`,
`src/author/namespaces.fs:34`), so `universe ALGEBRA geometry` declares one
parameter, `ALGEBRA`, and then runs `geometry` as the next word, which is an
unknown name (error 1) unless a constant is called that. A second parameter
needs its own `universe v`. The parameter is a word in the locals until the
declaration ends; in kernel form `u Sort implicit: A` uses it
(`tests/author/04-poly-identity.lf`); in natural form `Sort` and `Type`
take it as a level (`u Sort implicit: α`, [Sorts and
levels](#sorts-and-levels-in-natural-form)); universe levels of library
constants are worked out by the elaborator. A declared parameter that the
statement does not use is error 75 at `end` ("unused universe parameter").

**`protected KIND NAME`** reads two tokens, the kind and the name; it is the
only word that reads another declaration word as text
(`lfa-w-protected`, `words.fs:39-41`). It sets the declaration's protected
flag (`lfa-protect`, `declarations.fs:96`). Lean: `protected theorem N.f`.

**`import-stub`** stands for a constant an import would provide;
`leanforth check` takes the library from `--env`, so the stub is error 48.

**`namespace`, `open`, `end`.** They work as in Lean, with Lean's name
resolution (`src/author/namespaces.fs`: innermost namespace first, protected
names hidden from one-part names, two candidates are error 27). A declaration
named `A.f` has its body resolved in namespace `A`, as Lean reads
`def A.f` as `namespace A def f end A`.

```text
\ tests/front/01-zero-add-rw.lf (statement and header; proof in D)
theorem zero_add''
  Nat explicit: n
  0 n + n =
:= by
  ...
end zero_add''
```

```text
\ tests/front/s1-now.lf: a statement with a bound variable, and a term proof
theorem self_eq
  Nat explicit: n
  n n =
:=
  n Eq.refl
end self_eq
```

Lean: `theorem self_eq (n : Nat) : n = n := Eq.refl n`.

**Binders.** `T explicit: x` takes the value T from the stack, reads the name
`x` and opens a binder `(x : T)` (`lfa-binder-open`, `declarations.fs:128`:
a record in the binders list with name, kind, type, start depth; a word `x`
in the locals). `Nat List explicit: xs` is `(xs : List Nat)`: the type is the
tree built before the binder word, here `Nat List`, the constant `List`
applied to `Nat`. Every binder before `:=` becomes a parameter of the
declaration (`lfa-params-tight`, `declarations.fs:149-152`: each parameter's
frame starts where the declaration's does, so no value stands between
binders). The words `implicit:`, `strict-implicit:` and `instance:` exist in
both forms and give the binder Lean's `{x : T}`, `⦃x : T⦄` and `[x : T]`
(`tests/front/tactics/universes/un-names.lf`: `u Sort implicit: α` is
`{α : Sort u}`). The kernel form's `fun`, `forall` and
`->` close binders (`tests/author/01-identity.lf`, `02-composition.lf`); in
natural form they, `∀`, `λ`, `→` and `∃` do so inside a statement
([Binders inside terms](#binders-inside-terms)).

#### Sorts and levels in natural form

`Prop`, `Type` and `Sort` build sorts; what `Type` and `Sort` take before
them is read as a universe level, by its position, as Lean's level parser
reads what follows `Sort` (statement slice A; the owner's decision of
2026-12-02 in [OWNER_DECISIONS.md](../project/OWNER_DECISIONS.md)). The
tokenizer and `+` are unchanged: `u 1 +` is a level only because `Type` or
`Sort` takes it.

| Mathematics | LeanForth | Lean |
|---|---|---|
| the propositions, sort 0 | `Prop` | `Prop` |
| the ordinary types, sort 1 | `Type` | `Type` |
| sort 0 | `Sort` | `Sort` |
| the types of level u, sort u + 1 | `u Type` | `Type u` |
| any sort of level u | `u Sort` | `Sort u` |
| sort u + 2 | `u 1 + Type` | `Type (u + 1)` |
| sort max(u, v) | `u v max Sort` | `Sort (max u v)` |
| sort imax(u, v): 0 when v is 0, else max(u, v) | `u v imax Sort` | `Sort (imax u v)` |
| a sort of a level still to name | `_ Sort` | `Sort _` |
| sort max(1, l), l still to name | `1 _ max Sort` | `Sort (max 1 _)` |
| sort imax(l1, l2) + 2, both still to name | `_ _ imax 1 + Type` | `Type (imax _ _ + 1)` |

What `Type` or `Sort` takes: a declared universe name (`universe u`); `_`, a
new level metavariable; `L n +`, the level L plus the number n (n at most
32, else error 520, Lean's "Universe level offset `33` exceeds maximum offset
`32`"; `u v +` is error 32, a count is needed); `L M max` and `L M imax`,
built with Lean's mkLevelMax' and mkLevelIMax' (so `u 1 imax` is `max u 1`),
when one of L, M is a universe name or a level built on one, or when both
are `_`, numerals or levels built on them (`1 _ max Sort` is Lean's
`Sort (max 1 _)`, `1 2 max Sort` is `Sort 2`; the owner's decision of
2026-12-02, "full compatibility with lean"); and a numeral inside them. With
a term among the two (`q _ max`) `max` stays the name it is, which no
constant has (error 1). Anything else stays
on the stack: `Type` alone is `Sort 1`, `Sort` alone `Sort 0`, and a bare
numeral is never taken, so Lean's `Type 2` has no natural spelling (`2 Type
explicit: x` leaves two values, error 18; Init's 640 one-line simp
statements need none). A level in a term's place is Lean's "Unknown
identifier" (455), reported at `end` with the place it names: `u explicit: x`
and `u v max explicit: x` name `u`, `u v imax explicit: x` and `_ 1 imax
explicit: x` name `imax`, `_ 1 max u max explicit: x` names `u` (Lean
elaborates `max (max _ 1) u` from the left). A max of holes and numerals in a
term's place (`_ 1 max explicit: x`) is error 1 at `max`: Lean reads it as
`Max.max`, which natural text has no constant for (`export Max (max)` is not
built). When the variable is then applied (`x x =`), error 73 at `x` comes
first. A `rfl`
or `<< >>` proof term that does not typecheck (`n 1 + n =` by `rfl`) is
Lean's type mismatch (221, exit 4; 131, not supported, before batch 13);
`by-rfl` on it is refused (97).

A theorem or an axiom whose statement leaves level metavariables (from `_`,
or from a constant such as `PUnit` whose level nothing fixes) has them named
as Lean's levelMVarToParam names them: `u_1`, `u_2`, ... in the order the
statement meets them, skipping names already declared, after the declared
ones (pinned Lean: `theorem un_skip.{u_1, u_2}` for `universe u_1` and one
`_`). A `def` with one, in its statement or only in a parameter's type, is
not supported yet (139: Lean names a `def`'s after its value). Universe
names are not values: `' u` is error 59. A binder's type may be the hole
itself, `_ implicit: α`: Lean's auto-bound `{α : ?T}`, a type elaboration
fills; its universes are metavariables until the statement is elaborated,
so a `max` of two is ordered by when they were made, as Lean's
`Level.normalize` orders them (Level.lean:293), and named after, as above
(`bin/leanforth convert` writes Lean's auto-bound binders so in a theorem
of two universes or more, converter batch 1g).

A parameter whose type is an `optParam` or `outParam` keeps it in the
declaration's type, while the proof sees the parameter at the type without
it, as Lean's elabFunValues opens the header again (cleanupAnnotations):
`Nat 5 optParam explicit: x  True := True.intro` is Lean's `theorem t (x :
optParam Nat 5) : True := True.intro`, whose value is `fun (x : Nat) =>
True.intro` (`tests/front/tactics/universes/un-annotations.lf`). Such a
parameter used in the statement takes no argument (its type is headed by
the constant `optParam`): `Nat 5 optParam explicit: x  x x =  :=  x
Eq.refl` is Lean's `theorem t (x : optParam Nat 5) : x = x := Eq.refl x`,
whose statement keeps the annotation in Eq's type, as Lean's does
(`un_opt_eq` in the same file; error 73 before batch 9).

A variable named like a universe parameter hides the parameter's name from
its binder on. Lean keeps the two apart, so `(u : Nat) (α : Type u)` is valid
Lean, but in LeanForth `universe u  Nat explicit: u  u Type explicit: α` is
not supported yet: error 139 at `Type`, with the detail "a variable hides the
universe parameter of its name" (it is never read as the term `u`). The
refusal holds even when the variable is meant as a term: in
`universe u  u Sort implicit: β  Type explicit: u  u Type Prod explicit: p`,
`u Type Prod` (Lean's `Prod u Type`) is refused at `Type` too, since in
postfix `u Type` cannot be told apart from `Type u`. Name the variable
differently; a binder named `u` after the last `u Sort` or `u Type` is fine.

```text
\ tests/front/tactics/universes/un-levels.lf
theorem un_offsets
  universe u
  u 1 max 2 + Sort explicit: α  _ 1 + Sort explicit: β  α explicit: a  β explicit: b
  a a =
:= rfl
end un_offsets
```

Lean: `theorem un_offsets.{u} (α : Sort (max u 1 + 2)) (β : Sort (_ + 1)) (a : α) (b : β) : a = a := rfl`,
whose universe parameters are `u, u_1`; LeanForth's statement and proof
equal pinned Lean's node for node (`python3
tests/front/tactics/universes/check.py`).

```text
\ tests/front/ps-length-append.lf
theorem ps_length_append
  Nat List explicit: xs  Nat List explicit: ys
  xs ys HAppend.hAppend List.length  xs List.length ys List.length + =
:= by
  ...
end ps_length_append
```

```text
\ tests/author/01-identity.lf, kernel form (Lean: theorem identity {P : Prop} (proof : P) : P := proof)
kernel-form
theorem identity  Prop implicit: P  P explicit: proof  P  :=  proof  end identity
```

The second sample is a one-line reformatting of the first lines of
`tests/author/01-identity.lf` (illustration, not run; the file itself is
checked by `make test`).

**Statements in postfix form.** A statement is a term written in postfix:
`0 n + n =` is `0 + n = n`; the operator follows its two operands.
A name takes its explicit arguments from the stack, so `xs List.length` is
`xs.length` and `n Nat.succ` is `Nat.succ n`; the number of arguments comes
from the name's type (`lfn-const-arity`, `src/front/reader.fs`; for a
variable from its binder's type as written). `' NAME` pushes the function
unapplied (needed as a rewrite rule, section D) and `$` applies once more.

**How many arguments a name takes** (owner, 2026-12-12, batch 9). Lean
needs no count: its elaborator takes the arguments written and unfolds the
function's type only when one is left over. Postfix text needs the count
before the arguments are read, so LeanForth takes as many as the name's
type shows, as `#check` prints it: one per explicit binder of its
telescope. A conclusion headed by a definition is not unfolded, so a
theorem whose conclusion is `≤`, `<`, `≠` or `¬` takes the arguments of
its hypotheses and no more; a further argument is given with `$`. For
example, from $a < b$ follows $a \le b$:

| Mathematics | LeanForth | Lean |
|---|---|---|
| $h : a < b \vdash a \le b$ | `Nat explicit: a  Nat explicit: b  a b < explicit: h  a b ≤  :=  h Nat.le_of_lt` | `theorem t (a b : Nat) (h : a < b) : a ≤ b := Nat.le_of_lt h` |

(`tests/front/tactics/name-args/names.lf`, `na_le_of_lt`, its term
equal to pinned Lean's). Two hypotheses: `h k Nat.lt_of_le_of_lt` is
`Nat.lt_of_le_of_lt h k`; with `@` every binder: `a b h @ Nat.le_of_lt`.
`¬a < 0` is `a < 0 → False` once unfolded, so `Nat.not_lt_zero a h`, the
proof of $a < 0$ given to a lemma concluding $\neg a < 0$, is
`a Nat.not_lt_zero h $` (batch 11):

| Mathematics | LeanForth | Lean |
|---|---|---|
| $h : a < 0 \vdash \bot$ | `Nat explicit: a  a 0 < explicit: h  False  :=  a Nat.not_lt_zero h $` | `theorem t (a : Nat) (h : a < 0) : False := Nat.not_lt_zero a h` |

(`tests/front/simp-init-cases/not_lt_zero_app.lf`, its term equal to
pinned Lean's; with `h : a < 1` both refuse it, "Application type
mismatch", error 222). A term checked against a `¬` or `≠` type, such as
`a Nat.lt_irrefl` for `¬a < a`, is accepted the same way
(`lt_irrefl_val.lf`). Both need elaboration data of format 4.3, whose
merged-binder list lets the library's binders keep Lean's own kinds
(Init's data with its equation layer; `docs/programming/ELABORATION_DATA.md`,
"Format 4.3"); with older data they stop, not supported yet, with 136 and
133. One argument too many,
`h k Nat.le_of_lt`, leaves `h` over: error 20 at `end`. A binder's type
as written counts the same way: `(h : ¬p)`, `p ¬ explicit: h`, is a
value taking none. The count is not known, error 73, only for a constant
of the text itself (kernel form), a name the library cannot describe, a
library type whose telescope ends in a beta redex, `let`, projection or
metadata, and a binder whose type is headed by an operator (`0 0 +
explicit: h`) or another term that needs elaboration.
`+`, `*`, `=` and `≤` are Lean's `HAdd.hAdd`, `HMul.hMul`, `Eq` and
`LE.le`, in Lean's `binop%`/`binrel%` forms, so numerals and instances are
resolved as Lean does (default instances, instance search; see
[ELABORATION.md](ELABORATION.md)). Lean: `0 + n = n`.

```text
\ checked by tests/front/check_elab.py: 2 + 2 = 4, n + n = n + n, Nat.succ n = Nat.succ n
2 2 + 4 =
n n + n n + =
n Nat.succ n Nat.succ =
```

(Each line is a statement of `tests/front/s1-now.lf`: `two_add_two`,
`add_self`, `succ_eq`.) When two leaves' types differ, as Lean does,
LeanForth asks whether a coercion exists each way (Lean's `hasCoe`, a
search for `CoeT`; simp batch 7): when neither search finds one, or both
are stuck on a metavariable, the types are uncomparable and each side is
elaborated alone, so `0 List.finRange List.nil =` (`List.finRange 0 =
[]`, whose sides are `List (Fin 0)` and `List ?α`) and `' v1 List.nil +
' v1 =` with `v1 : Lean.Omega.IntList` (Init's `IntList.add_nil`)
elaborate as in Lean
(`tests/front/simp-init-cases/coe_finrange.lf`). When a search finds a
coercion, as for `i n +` with `i : Int` and `n : Nat` (Lean: `i + ↑n`),
LeanForth inserts it as Lean does (Lean's `expandCoe`, batch 13): the
instance found for `CoeT Nat n Int` is unfolded through the chain of
`@[coe_decl]` functions (`CoeT.coe`, `CoeHTCT.coe`, ...) to
`@Nat.cast Int instNatCastInt n`, the term pinned Lean builds, in an
argument (`n Int.natAbs`), in `by-have:=` and under binders alike
(`tests/front/simp-init-cases/coe_*.lf`). This needs elaboration data of
format 4.4, whose `coe_decl` tags say which functions unfold; with older
data a coercion found stops with 131 (not supported yet), and so do a
coercion to a function (`CoeFun`), to a sort (`CoeSort`), a dependent one
(`CoeDep`) where it does not follow from these steps, and a monad lift.
LeanForth never builds the term without the coercion.

| Mathematics | LeanForth | Lean |
|---|---|---|
| i + n, n ∈ ℕ seen in ℤ | `i n +` (`Int explicit: i  Nat explicit: n`) | `i + n` (elaborated `i + ↑n`) |
The other symbols of Lean's arithmetic and logic
are words too (slice S3a-ops; owner, 2026-11-20): `-` `/` `%` (`binop%`),
`<` `>` `≥` `≠` (`binrel%`), `^` (`rightact%`), and `¬` `∧` `∨` `↔` `∣`,
the constants `Not`, `And`, `Or`, `Iff`, `Dvd.dvd` applied (the last also
as LeanForth's own word `divides`); each has a
typed spelling (`<=` `>=` `/\` `\/` `<->`, or the name), in the table
"How to type each symbol" above. `tests/front/check_front.py` compares the
trees they build with pinned Lean's macro expansion. `∀`, `→`, `fun` and
`∃` are words too, in [Binders inside terms](#binders-inside-terms) below.

**`#check`.** `EXPRESSION #check` (between declarations) elaborates the expression with no
expected type and prints `EXPRESSION : TYPE` (`edc-w-check`,
`src/front/elab-decl.fs:170`). It is never part of a verdict: a file of only
`#check` lines ends "nothing checked by the kernel", exit 0. Lean:
`#check 0 + 0 = 0`, which prints `0 + 0 = 0 : Prop`.

```text
\ tests/front/s1-check.lf (output: 0 + 0 = 0 : Prop)
0 0 + 0 = #check
```

```text
\ tests/front/s1-now.lf
Nat.zero Nat.zero = #check
Nat.zero Eq.refl #check
```

A bare constant (`Nat.zero #check`, Lean prints a signature) is error 137.

**`kernel-form`.** Outside a declaration it switches the file to the
kernel form of `tests/author/*.lf`; inside a declaration, error 57. See
[LEANFORTH_SYNTAX.md](LEANFORTH_SYNTAX.md) for the kernel-form examples.

**Comments.** `\ ...` discards the rest of the line (`lfa-w-backslash`,
`words.fs:18`); `( ... )` skips to `)`, which must be on the same line.

#### Binders inside terms

A binder word (`explicit:`, `implicit:`, `strict-implicit:`, `instance:`)
opens a binder; inside a statement the next closer takes it, as Lean's
binders (statement slice B; the owner's decision of 2026-12-02: postfix,
Lean's own symbols, no separate word where position decides). `∀`
(typed `forall`) makes "for all", `fun` (typed `λ` or `fun`) a function and
`∃` "there exists", each over the innermost open binder and the one value
above it; `→` (typed `->`) takes two types and opens nothing. A binder no
closer takes before `:=` is a parameter of the theorem. Each is elaborated
as Lean's `Elab/Binders.lean` does (elabForall, elabFunBinders, elabArrow;
`∃` through Lean's macro to `Exists fun`), with the binder's name and kind
kept: the terms equal pinned Lean's node for node (`python3
tests/front/tactics/binders/check.py`, the Lean twins in
`tests/front/tactics/binders/binders.lean`).

| Mathematics | LeanForth | Lean |
|---|---|---|
| for every natural number n, n + 0 = n | `Nat explicit: n  n 0 + n =  ∀` | `∀ n : Nat, n + 0 = n` |
| for all a and b, a = b implies b = a | `Nat explicit: a  Nat explicit: b  a b =  b a =  →  ∀ ∀` | `∀ a : Nat, ∀ b : Nat, a = b → b = a` |
| for every n, n given implicitly | `Nat implicit: n  n n =  ∀` | `∀ {n : Nat}, n = n` |
| p implies (q implies p) | `p q p → →` | `p → q → p` |
| (p implies q) implies q | `p q →  q →` | `(p → q) → q` |
| for a function f from ℕ to ℕ, f(0) = f(0) | `Nat Nat → explicit: f  0 f  0 f =` | `(f : Nat → Nat) : f 0 = f 0` |
| the function x ↦ x + 1 | `Nat explicit: x  x 1 +  fun` | `fun x : Nat => x + 1` |
| there is an x in ℕ with x + x = 4 | `Nat explicit: x  x x + 4 =  ∃` | `∃ x : Nat, x + x = 4` |
| for every proposition p that can be decided, p = p | `Prop explicit: p  p Decidable instance: d  p p =  ∀ ∀` | `∀ (p : Prop) [d : Decidable p], p = p` |

The closers take the binders innermost first: in `∀ ∀` above the first `∀`
closes `b`, the second `a`. An arrow's binder is Lean's hygienic
`a._@._internal._hyg.0`, of kind default.

**A function variable takes its arguments by its type as written.** A
variable whose binder's type is written as a function type takes one value
from the stack per `→` and per explicit `∀` in that type: after `Nat Nat
Nat → → explicit: g`, `1 2 g` is `g 1 2`; an implicit `∀` there is filled
by the elaborator. A type headed by a definition that unfolds to a
function (not written as one) takes none, as for constants (more with
`$`); a relation (`a b = explicit: h`) takes none. `' f` is `f` unapplied, `f a $` one more
argument; a hypothesis `h` whose type is a `∀` takes values as well, so
`' h` names it alone (`' h ' h =`).

```text
\ tests/front/tactics/binders/bd-forall.lf and bd-arrows.lf
theorem bd_nested
  Nat explicit: a  Nat explicit: b  a b =  b a =  ->  ∀ ∀
:= by by-intro: a by-intro: b by-intro: h ' h Eq.symm by-exact
end bd_nested

theorem bd_arrows
  Prop explicit: p  Prop explicit: q
  p q ->  p q ->  ->
:= by by-intro: f by-intro: hp ' f by-apply ' hp by-exact
end bd_arrows
```

Lean: `theorem bd_nested : ∀ a : Nat, ∀ b : Nat, a = b → b = a := by intro
a; intro b; intro h; exact Eq.symm h` and `theorem bd_arrows (p q : Prop) :
(p → q) → p → q := by intro f; intro hp; apply f; exact hp`. `by-intro:`
takes a `∀` or `→` goal's binder as Lean's `intro`.

Refused as Lean refuses them, with Lean's messages: an instance binder
whose type is no class (521, "invalid binder annotation, type is not a
class instance"), an instance binder over a parameter that nothing after
it uses (522, "invalid parametric local instance, ..."). LeanForth's own
refusals: `∃` over a binder that is not explicit (524; Lean's `∃` has no
such binder), a closer with no binder open (13), `∀`, `λ`, `→` or `∃` in
kernel form (58). Not supported yet: a binder named `_` inside a term
(523); a term (other than a `fun` over an implicit or instance binder)
elaborated against an expected type that is a `∀` over an implicit or
instance binder (133: Lean's implicit lambda, not ported), or a `∀` whose
binder's kind the store cannot give (133 too: a pi with no binder entry,
or one read while the store shares nodes, where one entry may serve two
binders, or a binder of the library itself, an input node of a fed
export, a node decoded from the library in a run or a copy of either,
whose kind may be another binder's: Lean's export writes one node for
binders that differ only in kind). So a binder that only unfolding a
library definition shows, such as `¬ p`'s `p → False`, or the type of a
library constant passed through another function, has no known kind:
an application over it answers 136 (since the review's second round,
`' myid ' BK.takesImpl $ ' BK.zr $` of `tests/front/front.fs` is 136,
where pinned Lean refuses it after the implicit lambda; before, it was
accepted). An application's explicit argument whose binder the head's
declared type gives (Lean's own kinds where the elaboration data has a
`binder_kinds` record) is decided on that kind, never on the pi node's
(since the review of simp batch 7: `' BK.zr BK.takesImpl` of
`tests/front/binder-merge.lean` is 133, as Lean adds the implicit
lambda and then refuses it). A term against a `∀` or an arrow of an explicit or strict
implicit binder is elaborated as Lean does since simp batch 7 (the kind
read from the pi's own binder entry; 133 before): a `fun` with an
explicit binder (a proof `:= Nat explicit: n rfl fun` of `∀ n, n = n`), a
hypothesis of exactly that type (`:= ' h` with `h : ∀ n, n + 0 = n` for
the statement `∀ n, n + 0 = n`) and `' h by-exact` on a goal `p → q` are
accepted, their terms pinned Lean's. The way round the 133: open the
binders first with `by-intro:` (`:= by by-intro: n by-rfl`), or use
`by-apply` (`' h by-apply`), which compares the types without elaborating
against the pi. A `fun` over an implicit or instance binder is
elaborated against the pi, as Lean (its blockImplicitLambda); a `fun` or `∀` applied with `$`
(139); a numeral whose type is left to a default instance in a hypothesis
(`0 0 = explicit: h`: 139; under a `∀` of the statement, `Nat explicit: k
0 0 =  ∀`, it is Nat, as Lean's `∀ k : Nat, 0 = 0`);
an instance parameter nothing uses whose own binder is an instance one
(Lean goes on; LeanForth cannot tell the kind of a shared term: 139);
a binder named `__x` (Lean makes it an implementation detail, no local
instance: 139). `by-intro:` takes an instance binder too; its local, of a
class type, is a local instance. `fun` with patterns,
anonymous-constructor binders and auto-bound implicits are not built.

#### Type ascriptions and string literals

`e T :` is Lean's type ascription `(e : T)` and `s" text"` Lean's string
literal `"text"` (statement slice C). The ascription is elaborated as
Lean's elabTypeAscription (`Elab/BuiltinNotation.lean:428`): `T` as a type
first, its pending instances synthesized, then `e` against `T`, then
`e`'s type checked against `T`. So a numeral takes the ascribed type's
`OfNat` instance (`0 Int :` is `@OfNat.ofNat Int 0 _`), and `_` as the
type is filled from `e`. A string literal is the literal itself
(`Expr.lit (.strVal "text")`, Lean's elabStrLit), of type `String`. The
terms equal pinned Lean's node for node (`python3
tests/front/tactics/ascription/check.py`, the Lean twins in
`tests/front/tactics/ascription/ascription.lean`).

| Mathematics | LeanForth | Lean |
|---|---|---|
| zero, as an integer, equals zero | `0 Int :  0 =` | `(0 : Int) = 0` |
| n, as a natural number, equals n | `Nat explicit: n  n Nat :  n =` | `(n : Nat) : (n : Nat) = n` |
| zero at a type left to be found, equals zero | `0 _ :  0 =` | `(0 : _) = 0` |
| the string "ab" equals "ab" | `s" ab" s" ab" =` | `"ab" = "ab"` |
| the string "∀α β" equals itself | `s" ∀α β" s" ∀α β" =` | `"∀α β" = "∀α β"` |
| the string "a", as a String, equals "a" | `s" a" String :  s" a" =` | `("a" : String) = "a"` |
| for x in ℕ (its type ascribed Type), x = x | `Nat Type :  explicit: x  x x =` | `(x : (Nat : Type)) : x = x` |

```text
\ tests/front/tactics/ascription/as-ascription.lf and as-strings.lf
theorem as_int
  0 Int :  0 =
:= rfl
end as_int

theorem as_str
  s" ab" s" ab" =
:= rfl
end as_str
```

Lean: `theorem as_int : (0 : Int) = 0 := rfl` and `theorem as_str :
"ab" = "ab" := rfl`. A type ascribed to a binder's type counts as that
type: a variable whose type is `Nat Nat -> Type :` takes one argument, as
one of type `Nat Nat ->` does (`0 f`).

Refused as Lean refuses them, with Lean's messages: a numeral ascribed a
proposition (127, "numerals are data in Lean, but the expected type is a
proposition" with the type and `: Prop` below), a type that is no sort
(130). LeanForth's own: `:` with fewer than two values (3), `:` in
kernel form (58). Not supported yet: a backslash in a string (526; Lean
reads escapes such as `\n` there), a string with no closing `"` on its
line (525: LeanForth's own rule, as Lean's string may go on over several
lines), a term whose type differs from the ascribed one where the
ascribed type is a pi, or a type application that is no proposition
while the term's type is a type application too (131: Lean may coerce to
a function or lift a monad there, not ported; plan FE4). Elsewhere the coercion is Lean's (batch 13): one found is inserted
(`n Int :` with `n : Nat` is `↑n`), and with none it is Lean's type
mismatch, 221, rejected (`1 Nat : True :`, `Bool.true Nat :`, and a wrong
`rfl` proof such as `1 Nat : 2 =`; 131 before batch 13), Lean's `(e :)`
(no spelling), and a numeral at a type whose `OfNat` instance the loaded
library lacks (119).

---

## B. Proof outlines

A *proof outline* is a printed, step-by-step reading of an accepted proof.
It is untrusted presentation: its sentences are not checked reasoning, and
each line names the checker steps behind it
([PROOF_OUTLINE.md](PROOF_OUTLINE.md)). Printing is section G; this
section is the words in the text that go into it.

### B.1 Glossary

| Word | Takes from the stack | How it reads the line | What it creates or changes | What it does |
| --- | --- | --- | --- | --- |
| `label: NAME` | `( v -- v' )` | parsing: one name; kernel form only (natural form: error 70) | gives the term its own node and adds a label entry to the note table (`src/present/note-table.fs`) | Names the step that built the value on top, so the printer can refer to it; a label repeated in one declaration is error 29, a missing name is 2. |
| `note" TEXT"` | `( v -- v' )` | parsing: the text up to the next `"` on its line; kernel form only | as `label:`, entry kind person | Attaches a note by a person; no closing `"` on the line is error 37. |
| `ai-note" TEXT"` | `( v -- v' )` | parsing: as `note"`; kernel form only | as `label:`, entry kind AI | Attaches a note tagged as written by an AI. |
| `**` English line per tactic step (plan 8.6.12) | | designed in [S2_INTERFACE.md](../design/S2_INTERFACE.md), `--steps` | n/a | Not on main. |

### B.2 The words

`label:` and the two note words attach a name or a sentence to the term on
the stack: each takes the value, makes a fresh node for the same term
(`lfa-step`, `src/author/words.fs:103`), records the label or note with its
source position in the note table (`lfa-note!`, line 104) and leaves a new
value. The printer shows them again; they exist in the kernel form
(`tests/author/09a-chain-draft.lf`, `09b-chain-edit.lf`). Notes never
change the term, so editing a note does not change a verdict. Too many
labels and notes is error 67. Lean has no equivalent; the nearest is a
comment.

```text
\ tests/author/09a-chain-draft.lf, kernel form (excerpt)
h  g  f a $   label: to-B  ai-note" f turns the proof a of A into a proof of B"
      $       label: to-C  ai-note" g turns that into a proof of C"
   $          label: to-D  note" h finishes the chain: a proof of D"
```

```text
\ (illustration, not run) a note on a natural-form term proof; label: and note" are
\ kernel-form words today, so this line stops with error 70 in natural form
n Nat.zero_add note" the library theorem 0 + n = n"
```

`**` Tactic steps do not yet carry notes. A printed English line per
tactic step ("explained proofs", plan 8.6.12) and `--steps` are designed in
[S2_INTERFACE.md](../design/S2_INTERFACE.md) and are not on main.

---

## C. Proofs

A proof of a theorem is either a term after `:=` (this section) or a tactic
block after `:= by` (section D). Whatever you write, the kernel checks the
term that results.

### C.1 Glossary

| Word | Takes from the stack | How it reads the line | What it creates or changes | What it does |
| --- | --- | --- | --- | --- |
| NAME of a theorem or constructor | `( a1 ... ak -- t )` | ordinary (resolved when run) | pops k values, pushes the application | Applies it to its explicit arguments: `n Eq.refl` is Lean's `Eq.refl n`; the elaborator supplies the hidden type and level. |
| `' NAME` | `( -- t )` | looks ahead; natural form | marks a pending tick | The constant itself, unapplied. |
| `$` | `( func value -- func(value) )` | ordinary | pops two (the value on top, the function second), pushes one | One more argument. |
| `Eq.refl`, `Nat.zero_add`, `congrArg`, ... | `( a -- t )` | ordinary names | as NAME | Any constant of the library named with `--env`; the count of values is its explicit arguments. |
| `^` | `( c l -- c' )` | ordinary; kernel form only | adds a universe argument to the constant | `Eq.refl 1 ^ Nat $ n $`: explicit universe levels with `^`, every argument with `$`. |
| `**` `show`, `▸`, `calc`, `let:` and `have:` in natural form | | designed: [FE2_TERMS.md §2.2](../design/FE2_TERMS.md) | n/a | Proof-term forms, not built (`⟨ ⟩`, written `<< >>`, is built since tactic batch 3c: [D](#d-tactics); `fun` since statement slice B, [Binders inside terms](#binders-inside-terms)). |

### C.2 The words

A proof term is a term whose type is the statement. Names are applied to
their explicit arguments exactly as in statements, so `n Eq.refl` builds
`Eq.refl n : n = n` and the elaborator supplies the hidden type and level.
At `end NAME` the proof is elaborated against the statement
(`edc-value`, `src/front/elab-decl.fs:132`; a mismatch is an elaboration error
with Lean's message, codes 125-139, and a hole left over is error 74).
Lean: `Eq.refl n`.

```text
\ tests/front/s1-now.lf: theorem self_eq, proof n Eq.refl
theorem self_eq
  Nat explicit: n
  n n =
:=
  n Eq.refl
end self_eq
```

```text
\ tests/front/s1-now.lf: theorem zero_eq_term, proof Nat.zero Eq.refl
theorem zero_eq_term
  Nat.zero Nat.zero =
:=
  Nat.zero Eq.refl
end zero_eq_term
```

A library theorem is used the same way. `n Nat.zero_add` is
`Nat.zero_add n : 0 + n = n`; the checked file
`tests/front/03-zero-add-exact.lf` uses it as the argument of `by-exact`
(section D), and the kernel-form `tests/author/07-add-comm.lf` uses
`Nat.add_comm n $ m $`.

```text
\ (illustration, not run) the same proof as a term, no tactics
theorem zero_add_term  Nat explicit: n   0 n + n =   :=   n Nat.zero_add   end zero_add_term
```

Lean: `theorem zero_add_term (n : Nat) : 0 + n = n := Nat.zero_add n`.
The kernel form's proof terms (`tests/author/19-add-zero.lf`,
`20-zero-add.lf`: `Nat.rec` with a motive, `congrArg Nat.succ ih`) are
the "assembly" form; see [LEANFORTH_SYNTAX.md](LEANFORTH_SYNTAX.md).
A proof that is wrong is stopped by the elaborator or the kernel:
`tests/author/wrong/19-add-zero.lf` (`Eq.refl n` for `0 + n = n`) is
rejected, as Lean rejects it.

---

## D. Tactics

A tactic proof is `:= by`, then tactic words, then `end NAME`. Each
tactic word starts with `by-` (the exceptions are the words that structure
the proof: `by`, `|`, `=>` and `]`). The words run in order on a list of
goals, the statement's goal first, as Lean runs them; LeanForth stops at the
first error, Lean goes on to report more. A tactic never makes a theorem
accepted: the term it builds is checked by the kernel.

**Two moments.** A tactic word *reads* when the file is run: it takes its
values from the stack, checks the shape (values, blocks, names) and appends a
**step** to the tactic step list (`tac-steps`, `src/front/tactic-syntax.fs`;
the values it took are kept as syntax trees in `tac-args`). Nothing is
proved yet. At **`end NAME`** the runner (`lfr-proof-end`,
`src/front/tactic-run.fs:511`) elaborates the statement, makes one goal for it,
and runs the steps in order against the goal list; each step closes or
replaces the first (main) goal and assigns the term that proves it. At the
end no goal may remain (error 89, "unsolved goals"). The tables name both:
"read" is the step recorded, "run" is what the step does to the goals.

**Hypotheses.** A name given at `by-intro: h` or in a header
`| succ k ih =>` becomes a word, a hypothesis, until the block that gave it
ends (`lft-entry!`, `tactic-syntax.fs:247`). Written alone it takes no
values; to apply it write `$` (`ih k $`).

**Apply, assumption, constructor.** These three words are ports of
Lean's tactics of the same names: they make the same choices, in the same
order, and build the same proof term (each is compared with pinned Lean
4.35.0 by `tests/front/tactics/*/check.py`).

- A *conclusion* is what a theorem says after its arguments. `Nat.le_succ`
  takes a number `n` and concludes `n ≤ n + 1`. `t by-apply` closes the main
  goal with `t` when `t`'s conclusion is the goal. Arguments the goal does
  not fix become new goals. Lean's order is kept: first the goals that no
  other new goal mentions, then the others. When there are several new
  goals, each is named after `t`'s argument (`case left`), put after the
  goal's own name inside an `induction ... with` alternative (`case
  zero.left`; `tests/front/tactics/apply/ap-tag-trans.lf`); a single new
  goal keeps the goal's name. No fit is error 380, with Lean's message; an
  instance argument that is found but differs from the one the goal fixes
  is error 384; a term still unknown after it is elaborated, which Lean
  would go on to work out, is not supported yet (error 99).
  Examples, from checked files: `' Nat.le_succ by-apply` proves
  `n ≤ n + 1` (`tests/front/tactics/apply/ap-le-succ.lf`); in
  `tests/front/tactics/apply/ap-and.lf`, `' And.intro by-apply` leaves the
  goals `case left` and `case right`. Mathematically: from n ≤ n + 1 for
  every n, conclude it for this n. Lean: `apply Nat.le_succ`. The goals
  it leaves may be closed by `by-exact` as well: after
  `' Nat.le_trans by-apply`, `' h1 by-exact` closes `a ≤ ?m` and so fixes
  `m`, and `' h2 by-exact` closes `?m ≤ c`
  (`tests/front/tactics/apply/ap-exact.lf`); `' h1 by-exact` on the
  second goal is Lean's Type mismatch, error 96, with `b ≤ c` as the type
  expected (`w-ap-exact.lf`).
- A *hypothesis* is a fact the theorem assumes, such as `h : a ≤ b`.
  `by-assumption` closes the main goal with the newest hypothesis whose
  statement is the goal, up to unfolding (definitional equality). None is
  error 381. Examples: `by-assumption` proves `a ≤ b` from `h : a ≤ b`
  (`tests/front/tactics/assumption/as-one.lf`) and `a ≤ a + 0` from
  `h : a ≤ a` (`as-defeq.lf`, since `a + 0` unfolds to `a`). Lean:
  `assumption`.
- An *inductive type* is a type made of listed *constructors*, the ways to
  build its values or proofs: `And` has one, `And.intro`; `Or` has two,
  `Or.inl` and `Or.inr`. `by-constructor` unfolds the goal until its head
  is an inductive type, then applies the first constructor that fits, as
  `by-apply` would. A goal that is no inductive type is error 382; no
  constructor that fits is error 383. When several fit, Lean also prints a
  warning; LeanForth prints none, and chooses the same one. Examples:
  `by-constructor` turns `a ≤ b ∧ b ≤ a` into the goals `case left` and
  `case right` (`tests/front/tactics/constructor/co-and.lf`), and proves
  `n ≤ n` by `Nat.le.refl` (`co-le.lf`). Lean: `constructor`.

**Left, right, exfalso, intros, clear.** Five more ports of Lean's tactics of
the same names (tactic batch 1, plan row TB1), compared with pinned Lean in
the same way (`tests/front/tactics/*/check.py`).

- `by-left` and `by-right` are `by-constructor` for an inductive type with
  exactly two constructors, taking the first or the second instead of the
  first that fits. Mathematically: to prove "P or Q", prove P (left) or
  prove Q (right). In LeanForth, with `h : a ≤ b`, the goal
  `a ≤ b ∨ b ≤ a` (written `a b ≤ b a ≤ Or`) becomes `a ≤ b` after
  `by-left` (the constructor `Or.inl`), which `' h by-exact` closes
  (`tests/front/tactics/left/le-or.lf`). In Lean: `left` then `exact h`.
  The goal is unfolded first: `a ≤ a + 1` unfolds to `Nat.le a (a + 1)`,
  whose constructors are `Nat.le.refl` and `Nat.le.step`, so `by-right`
  leaves `Nat.le a a` and `by-left` closes it
  (`tests/front/tactics/right/ri-le.lf`). A goal that is no inductive type
  is error 385 (`by-left`) or 387 (`by-right`); a type with another number
  of constructors (`And` has one) is 386 or 388; a constructor that does
  not fit the goal is apply's error 380, whose text names it "the term", as
  Lean's does.
- `False` is the proposition that has no proof: an inductive type with no
  constructor. From a proof of `False` anything follows (Lean's
  `False.elim`). `by-exfalso` replaces the goal, whatever it states, by
  `False`, keeping its name; the proof of `False` given afterwards proves
  the old goal through `False.elim`. Mathematically: a contradiction proves
  anything. In LeanForth, with `h : False`, `by-exfalso ' h by-exact`
  proves `a = b` (`tests/front/tactics/exfalso/ex-exact.lf`); in Lean,
  `exfalso` then `exact h`. After `' And.intro by-apply`, each new `False`
  goal keeps its name, `case left` and `case right`
  (`tests/front/tactics/exfalso/ex-tag.lf`). It has no error of its own.
- A *binder* is a `∀ x,` or an `A →` at the front of a goal: the goal
  `a ≤ b → a ≤ b` has one. `by-intros` makes every binder at the front of
  the goal a hypothesis. (A statement cannot contain `→` yet, so such a
  goal arises only inside a proof, as in the example below.) Each gets an
  *inaccessible* name, shown with a
  dagger (`a✝`): the text cannot write it, but `by-assumption` finds it.
  It unfolds nothing first, so `¬ a = b` (which unfolds to
  `a = b → False`) has no binder for it, and a goal with none is left as
  it is. In LeanForth, after `' Or.elim ' h $ by-apply` leaves the goals
  `a ≤ b → a ≤ b`, `by-intros by-assumption` closes each
  (`tests/front/tactics/intros/is-or.lf`); in Lean, `intros` then
  `assumption`. On `¬ a = b`, `by-intros` then `by-assumption` is
  assumption's error 381 (`tests/front/tactics/intros/w-is-not.lf`). A
  `let` or an instance binder `[x : C]` is not supported yet (99); naming
  the hypotheses, Lean's `intros x y`, is not either.
- `' h by-clear` removes the hypothesis or variable `h` from the goal's
  context. It is refused when another hypothesis mentions `h` (error 441,
  Lean's "variable 'h2' depends on 'h'"), when the goal does (442, "target
  depends on 'h'"), or when the term is no single hypothesis (389,
  "Unexpected term ...; expected single reference to variable"). In
  LeanForth, `' h2 by-clear` then `' h1 by-exact`
  (`tests/front/tactics/clear/cl-hyp.lf`); in Lean, `clear h2` then
  `exact h1`. `' a by-clear` with `h : a ≤ a` is error 441
  (`tests/front/tactics/clear/w-cl-dep.lf`). Several: `by-clear[ h1 h2 ]`
  (batch 3b, Lean's `clear h1 h2`).

**A complete tactic proof.** The examples of the tactic batches below show
their steps alone; each sits in a theorem like this one, theorem
`sy_rw_at` of `tests/front/tactics/batch-d/change-at.lf`, whose term
`tests/front/tactics/batch-d/check.py` finds node for node equal to pinned
Lean's (batch 3a, on main; its locations written `at[ ]` since batch 3b:
a list sits between a bracket word and `]`). Mathematically: from a = b
and b ≤ c, a ≤ c.

| LeanForth | Lean | Part |
| --- | --- | --- |
| `theorem sy_rw_at` | `theorem sy_rw_at` | start, **name** |
| `  Nat explicit: a  Nat explicit: b  Nat explicit: c` | `(a b c : Nat)` | three **binders** |
| `  a b = explicit: h  b c ≤ explicit: h2` | `(h : a = b) (h2 : b ≤ c)` | two **hypotheses** |
| `  a c ≤` | `: a ≤ c` | **statement** |
| `:= by` | `:= by` | `:=`, `by` |
| `  by-symm at[ h ]` | `  symm at h` | h becomes b = a (batch 2b's `symm`, batch 3a's location) |
| `  by-rw[ ' h ] at[ h2 ]` | `  rw [h] at h2` | h2 becomes a ≤ c (batch 3a) |
| `  ' h2 by-exact` | `  exact h2` | closes the goal |
| `end sy_rw_at` | | **end** |

Put in a file `my.lf`, it is checked by `bin/leanforth check --env
tests/front/decide-slice.ndjson --elab-data
tests/front/decide-slice.elab.ndjson my.lf` (exit 0, `sy_rw_at: accepted;
axioms: none`). A statement in this form cannot hold `→` yet, so a goal for
`by-intro[ ]` is made by `by-revert[ ]` first.

A second one, with named holes (batch 3b; the done checker's own theorem,
accepted): from a = b and b = a, a = b ∧ b = a. Each `?: NAME` becomes a
goal with that tag, closed by a `by-case:` block, in any order.

| LeanForth | Lean | Part |
| --- | --- | --- |
| `theorem t5` | `theorem t5` | start, **name** |
| `  Nat explicit: a  Nat explicit: b` | `(a b : Nat)` | two **binders** |
| `  a b = explicit: h  b a = explicit: k` | `(h : a = b) (k : b = a)` | two **hypotheses** |
| `  a b = b a = ∧` | `: a = b ∧ b = a` | **statement** |
| `:= by` | `:= by` | `:=`, `by` |
| `  ' And.intro ?: left $ ?: right $ by-refine` | `  refine And.intro ?left ?right` | two goals, tagged left and right |
| `  by-case: right =>` | `  case right =>` | the second goal first |
| `    ' k by-exact` | `    exact k` | closes it |
| `  by-end` | | end of the block |
| `  by-case: left =>` | `  case left =>` | the other goal |
| `    ' h by-exact` | `    exact h` | closes it |
| `  by-end` | | end of the block |
| `end t5` | | **end** |

**Change, show, swap, specialize, revert, delta, contradiction, trivial,
absurd.** Nine more ports of Lean's tactics (plan row TB2, batch 1; `swap`
and `absurd` are Batteries' macros), each compared with
pinned Lean 4.35.0 node for node by `tests/front/tactics/batch-a/check.py`,
on decide's slice of Init (`--env tests/front/decide-slice.ndjson
--elab-data tests/front/decide-slice.elab.ndjson`). The examples are from
`tests/front/tactics/batch-a/` (`change.lf`, `goals.lf`, `close.lf`).

- *Definitional equality*: two statements that unfold to the same one.
  `a ≥ b` is defined as `b ≤ a`. `T by-change` replaces the goal by `T`
  when `T` is definitionally equal to it; the proof of `T` given afterwards
  proves the old goal (through `id`). Mathematically: to prove a ≥ b, prove
  b ≤ a. In LeanForth, with `h : b ≤ a`: `b a ≤ by-change ' h by-exact`
  proves `a b ≥`; in Lean, `change b ≤ a` then `exact h`. A pattern that is
  not definitionally equal is error 443 with Lean's text; one that is no
  proposition (`a by-show` with `a : Nat`) is 96. `T by-show` is the same
  for the first goal `T` fits, which it brings to the front: after
  `' And.intro by-apply` on `a ≤ b ∧ b ≤ a`, `b a ≤ by-show` makes
  `case right` the main goal (`sh_second`); Lean: `show b ≤ a`. No goal
  fits: 444 (one goal) or 445 (several). `by-change` takes `at[ h ]` (below,
  with `by-rwa[`).
- `by-swap` swaps the first two goals (Lean, with Batteries: `swap`).
  After `' And.intro by-apply`, `by-swap ' h2 by-exact ' h1 by-exact`
  proves `b ≤ a` first (`sw_and`). Fewer than two goals: 446.
- `' h by-revert` puts the hypothesis `h` back into the goal, with every
  hypothesis that mentions it: `h : a ≤ b ⊢ a ≤ b` becomes
  `⊢ a ≤ b → a ≤ b` (`rv_hyp`, then `by-intro: k ' k by-exact`); reverting
  the variable `a` takes `h` too, `⊢ ∀ a, a ≤ b → a ≤ b` (`rv_dep`). Lean:
  `revert h`. A term that is no hypothesis: 389. Several names:
  `by-revert[ h1 h2 ]` (batch 3b, below).
- `t by-specialize` replaces the hypothesis at the head of `t` by `t`
  itself: Lean's `specialize h x` turns `h : ∀ n, P n` into `h : P x`. In
  LeanForth `' h by-specialize ' h by-exact` (`sp_exact`); a term whose
  head is no hypothesis (`' Nat.le_refl a $`) is 447. A hypothesis
  applied to a term inside a tactic's text is not supported yet (87; a
  hypothesis `¬ p` applied to a proof of `p`, `' h ' h2 $ by-specialize`,
  is 136, `x-sp-not.lf`: the arrow is the library's `Not`, whose binder
  kind is the export's, never read as its own since the review of simp
  batch 7, M1); a
  `∀` or `→` hypothesis is used by `by-apply`. As in Lean, a name means the newest
  hypothesis of that name in the goal: after `by-specialize` the new `h`,
  and every hypothesis after it, reverted and introduced again, under its
  own name (`sp_later`).
- `' f by-delta` unfolds the definition `f` everywhere in the goal: `' GE.ge
  by-delta` turns `a ≥ b` into `b ≤ a` (`de_ge`); Lean: `delta GE.ge`.
  Nothing to unfold: 448, "did not delta reduce [f]"; a theorem's name,
  like an inductive type's, has no value to put in (Lean's `hasValue`
  without opaque values), so it is 448 too. Each unfolded value is
  visited again as Lean's `Core.transform` does: `@id (N → N) (@id N) a`
  becomes `a` (since simp family slice 2, `src/front/transform.fs`).
  `' f by-unfold` (D.14) is Lean's `unfold f`, which differs for a
  recursive definition.
- `by-contradiction` closes any goal from contradictory hypotheses:
  `h : False` (`cn_false`), `h : ¬ p` beside `h2 : p` (`cn_not`, the
  hypotheses `a b ≤ ¬` and `a b ≤`), `h : a ≠ a` (`cn_ne`), or a closed
  statement `decide` refutes, or a hypothesis of a type with no
  constructor and no index (`Empty`, slice E2b: Lean's elimEmptyInductive,
  exfalso then a case split with no case). Mathematically: from a
  contradiction anything follows, and an empty type has no element: from
  x ∈ ∅, a = a + 1. LeanForth: `Nat explicit: a Empty explicit: x a '
  Nat.succ a $ =` proved by `by-contradiction` (`em_empty`,
  tests/front/tactics/batch-h2/empty.lf; `bin/leanforth check --env
  tests/front/patterns-slice.ndjson --elab-data
  tests/front/patterns-slice.elab.ndjson empty.lf`). Lean: `theorem
  em_empty (a : Nat) (x : Empty) : a = Nat.succ a := by contradiction`.
  None found: 449 (also for a type with one constructor that only looks
  empty, `False ∧ a = a`, as Lean). Not supported yet (99, exit 2): a
  hypothesis that is an indexed family such as `a ≤ b`, met before the
  contradiction (Lean tries a case split there, which LeanForth does not
  port until slice E4: `x-cn-le.lf`), and two different constructors
  equated (`true = false`: `x-cn-ctor.lf`).
- `by-trivial` tries Lean's rules for `trivial` in Lean's order: `apply
  And.intro` with `trivial` on each part, `apply True.intro`, `by-decide`,
  `by-contradiction`, `by-rfl`, `by-assumption`. `True True ∧` (`tr_and`),
  `a a =` (`tr_rfl`), `2 2 + 4 =` (`tr_decide`); Lean: `trivial`. Every rule
  failing gives assumption's error 381; a rule not supported yet (as
  contradiction on `h : a ≤ a`) makes trivial not supported (99).
- `' h by-absurd` turns the goal into the statement that contradicts `h`:
  with `h : ¬ (a ≤ b)` the new goal is `a ≤ b` (`ab_neg`), with `h : a ≤ b`
  it is `¬ (a ≤ b)` (`ab_pos`). Lean, with Batteries: `absurd h`.

**Tactic batch 2a: have and its family** (plan row TB2, 2026-11-21;
`src/front/tactics/have.fs`, `replace.fs`; done, on main 838bb14e, compared
with pinned Lean node for node by `tests/front/tactics/batch-b/check.py`,
examples from `tests/front/tactics/batch-b/have.lf` and `let.lf`). Each
word takes its values before it, as every LeanForth word, and the new
hypothesis's name after it, on the same line; the name is then a
hypothesis word for the rest of the block. A value can name the new
hypothesis only when its name already means something (the value is read
first). Mathematically each adds a fact to what is known: having proved
k : a ≤ b, use k.

- `T e by-have: NAME` (stack: second `T`, top `e`; nothing left) adds the
  hypothesis NAME : T proved by e, e checked against T. With
  `h : a ≤ b`: `b a ≥ ' h by-have: k ' k by-exact` proves `b ≥ a`
  (`hv_type`, k of the type written); Lean: `have k : b ≥ a := h`, a
  nondependent `let` in the proof term. e not of type T: 96; T no type
  (`a ' h by-have: k`): 130; NAME `_`: 99 (not supported yet).
- `e by-have` (top `e`) adds `this : T`, T the type of e: `' h by-have
  ' this by-exact` (`hv_this`); Lean: `have := h`. An e that leaves a
  metavariable open (`' Nat.le_trans by-have`): 93.
- `e by-have:= NAME` (top `e`) adds NAME : T, T the type of e, with no
  type written (batch 9). Mathematically: from a ≤ a for every a, name
  the instance k : a ≤ a. LeanForth: `' Nat.le_refl a $ by-have:= k
  ' k by-exact` proves `a ≤ a` (`hn_lemma`); Lean: `have k :=
  Nat.le_refl a`. As `by-have`: 93 for an open metavariable; e of a type
  the next step does not take: that step's error (96). NAME `_` (batch
  10) is Lean's `have _ := e`: the hypothesis is shown as `x✝` and no
  name reaches it (`' h by-have:= _ by-assumption` proves `a ≤ b` from
  `h : a ≤ b`, `hn_hole_used`); a later `' x` is the reader's unknown name
  (error 1), as Lean's "Unknown identifier `x`".
- `T e by-let: NAME` (second `T`, top `e`) adds NAME : T := e, whose
  value later steps may unfold: `Nat a by-let: x ' Nat.le_refl x $
  by-exact` proves `a ≤ a` (`lt_use`); Lean: `let x : Nat := a`. e not of
  type T: 96 with both sorts.
- `T e by-suffices: NAME` (second `T`, top `e`) closes the goal with e,
  using NAME : T, and leaves T to prove: with `h : a ≤ b` and `h2 : b ≤ a`,
  `b a ≤ ' h by-suffices: k ' h2 by-exact` (`sf_basic`); Lean: `suffices
  k : b ≤ a from h`. e not of the goal's type: 96.
- `T by-have-goal: NAME` (top `T`) leaves two goals: first T, tagged
  NAME, then the old goal with NAME : T: `a b ≤ by-have-goal: k ' h
  by-exact ' k by-exact` (`hg_goal`); Mathlib: `have k : a ≤ b` (no
  value).
- `T e by-replace: NAME` (second `T`, top `e`) is `by-have:`, then the old
  hypothesis NAME is removed when nothing else needs it: `b a ≥ ' h
  by-replace: h ' h by-exact` (`rp_ge`: the new h is b ≥ a, the old one
  gone); Lean: `replace h : b ≥ a := h`.

**Tactic batch 2b** (plan row TB2, 2026-11-21; `src/front/tactics/rwa.fs`,
`exacts.fs`, `by-cases.fs`, `by-contra.fs`, `symm.fs`, `and-intros.fs`,
`case.fs`, `rewrite.fs`; merged on main 059d9554 and done-checked
([done check](../development/done-checks/2026-11-22-tb2-batch2b-done.md)),
compared with pinned Lean node for node by
`tests/front/tactics/batch-c/check.py`, examples from
`tests/front/tactics/batch-c/`; `by-exacts[ ]`'s Lean form is Batteries'
`exacts`, which pinned core Lean cannot run, so its comparison is against
the equivalent `exact` steps). The `at[ ]` item below is batch 3a (written
`at[ ]` since batch 3b), on main and compared with pinned Lean by
`tests/front/tactics/batch-d/check.py`. Stack positions: top is the last
value written.

- `' r <-` inside `by-rw[ ]` or `by-rewrite[ ]`: the rule r right to left.
  Mathematically, from a = b rewrite b into a. With `h : a = b`,
  `by-rw[ ' Nat.add_zero ' h <- ]` proves `b + 0 = a` (`rs_hyp`); Lean:
  `rw [Nat.add_zero, ← h]`. `<-` takes the rule just written (top) and
  leaves nothing; with no rule before it, 86; outside a bracket of rules,
  83. The pattern b not found: 215. An `Iff` rule rewrites either way too
  (through `propext`, as in Lean).
- `by-rwa[ r1 .. rn ]`: rewrite, then close the goal by `rfl` or by a
  hypothesis. With `h : a = b`, `h2 : b = c`: `by-rwa[ ' h ]` proves
  `a = c` (`ra_basic`); Lean: `rwa [h]`. Neither closes it: 381. A goal
  `by-rfl` cannot close (`a ≤ c`, `¬a ≤ c`) falls to the hypothesis, as
  in Lean (`rwa_le`, `rwa_not`, plan row TB2 batch 3a); one of the form
  `x R x` for a relation R other than `=` and `↔` is not supported yet
  (93), since its `@[refl]` lemmas are not known.
- A trailing `at[ h1 h2 ]` (Lean's location `at h1 h2`, plan row TB2
  batch 3a; until batch 3b written `at: h1 h2` to the end of the line,
  owner 2026-11-22: a list never ends at the end of a line) amends the
  tactic just before it: `by-rw[`, `by-rewrite[`, `by-rwa[`, `by-change`,
  `by-symm`, `by-delta`, `by-unfold`, `by-unfold[`. A list sits between its bracket word and `]`, on
  as many lines as it needs since batch 3c (458 at `at[` when `]` never
  comes); `|-` (or `⊢`) among the
  names is the goal; `at[ * ]` is read, and taken by `by-generalize:` and
  the simp words (elsewhere not supported yet, 99). Each
  rule rewrites each hypothesis in turn, then the goal when `|-` is named;
  the hypothesis keeps its name, so a later step names the new one. With
  `h : a = b`, `h2 : a ≤ c`: `by-rw[ ' h ] at[ h2 ] ' h2 by-exact` proves
  `b ≤ c` (`at_hyp`); Lean: `rw [h] at h2; exact h2`. `by-rwa[ ' h ] at[ h2 ]`
  proves it at once (`rwa_at`; Lean's `rwa [h] at h2`: the hypothesis,
  rewritten, must have the goal's type, else 456); with several names,
  `|-` or `*`, Lean's legacy `rw ..; assumption`. `a b = by-change at[ h ]`
  changes `h : a + 0 = b` (`ch_at`; Lean: `change a = b at h`);
  `by-symm at[ h ]` turns `h : b = a` into `a = b` (`sy_at`); `' f by-delta
  at[ h ]` refuses a hypothesis it does not change (448, "... at h") and
  is not supported yet where it would (99). A name that is no hypothesis:
  455, "Unknown identifier"; a constant's name: 99. After a tactic that
  takes no location: 453; no name, `_`, a word, a token after `*` or `*`
  after another: 454.
- `by-exacts[ e1 .. en ]`: `e1 by-exact`, .., `en by-exact`, then no goal
  may be left (89). After `' And.intro by-apply`, `by-exacts[ ' h1 ' h2 ]`
  (`ex_two`); Lean (Batteries): `exacts [h1, h2]`. No `<-` inside (83).
- `p by-cases: NAME` (top `p`, a proposition): two goals, `pos` with
  NAME : p and `neg` with NAME : ¬p. Mathematically: either p holds or it
  does not. `a b ≤ by-cases: h ' h by-exact ' h by-absurd ' h1 by-exact`
  (`bc_dec`); Lean: `by_cases h : a ≤ b`. Like Lean's `by_cases`, which
  is `open Classical in refine if h : p then ?pos else ?neg`, the step
  searches p's `Decidable` instance with `Classical.propDecidable` (a
  scoped instance of low priority) as one more candidate of the goal and
  of every subgoal, tried after the instances of higher priority: `a ≤ b`
  takes `Nat.decLe` (`bc_dec`: axioms none), `Nonempty Nat` the scoped one
  (`bc_classical`), and `p ∧ q` with a local `Decidable p` named `d` takes
  `instDecidableAnd d (Classical.propDecidable q)` (`bc_and_local`). With
  `Classical.propDecidable` in the term the kernel's report lists the
  axioms `propext`, `Classical.choice` and `Quot.sound`. All three are on
  the allowlist, so `--strict-axioms` accepts the theorem: it refuses
  only axioms outside the allowlist. `p q → by-cases: h` is not supported
  yet (93: Lean's instance has a subgoal that is a function type).
  p no proposition (`a by-cases: h` with `a : Nat`): 99. Lean's `open
  Classical` covers only the instance search, not the names inside p: write
  `Classical.em`, not `em` (Lean's `by_cases h : em p = em p` resolves
  `em`; LeanForth answers error 1). A library without
  `Classical.propDecidable` opens no scoped instance.
- `by-contra: NAME` and `by-contra`: proof by contradiction, NAME (or
  `this`) the negation of the goal, the new goal `False`; for a goal ¬q,
  NAME : q. `by-contra: k ' k by-absurd ' h by-exact` (`bk_dec`); Lean
  (Batteries): `by_contra k`. NAME may be `_` (hidden), `-` (introduced
  and cleared, Lean's `by_contra -`) or `rfl` (the equation substituted
  away, as `by-rintro[ rfl ]`): each means what it means in `by-contra[ ]`.
- `by-contra[ PATTERN ]` (slice E2b): the same, the negation taken apart
  by one case pattern, as `by-rintro[ ]` reads it (`a | b` is Lean's
  `(a | b)`; two patterns or none: 474). Mathematically: to refute a ∧ b,
  assume a and b and reach a contradiction. LeanForth: `Nat explicit: a
  Nat explicit: b b a = ¬ explicit: k a b = b a = ∧ ¬` proved by
  `by-contra[ << hab hba >> ] by-contradiction` (`bc_tuple`,
  tests/front/tactics/batch-h2/by-contra.lf; `bin/leanforth check --env
  tests/front/patterns-slice.ndjson --elab-data
  tests/front/patterns-slice.elab.ndjson by-contra.lf`). Lean
  (Batteries): `theorem bc_tuple (a b : Nat) (k : ¬b = a) : ¬(a = b ∧ b
  = a) := by by_contra ⟨hab, hba⟩; contradiction`. Not supported yet:
  Lean's `by_contra h : T` (slice E5). `by-contra-core` is its first part alone
  (Lean's `by_contra_core`), the goal p → False, `by-intro:` naming it.
  A classical goal uses `Classical.byContradiction`, with which the
  kernel's report lists `propext`, `Classical.choice` and `Quot.sound`
  (`bk_classical`), all three accepted by `--strict-axioms`.
- `by-symm`: the goal a = b becomes b = a; also for `↔`, `≠`, `HEq`, `∧`
  and `∨` (Init's `@[symm]` lemmas). `by-symm ' h by-exact` proves `b = a`
  from `h : a = b` (`sy_eq`); Lean: `symm`. No relation of two arguments
  (`¬ p`): 451; another relation (`≤`): 99.
- `by-and-intros`: every goal that is an `∧` split into its parts, again
  and again, the new goals named `refine_1`, `refine_2`. `by-and-intros
  ' h1 by-exact ' h2 by-exact ' h3 by-exact` proves `a ≤ b ∧ b ≤ a ∧ a ≤
  a` (`ai_nested`); Lean: `and_intros`.
- `by-next NAMES... =>` .. `by-end`: the block works on the main goal, its
  newest hidden hypotheses named NAMES; Lean: `next k => ...`. It is
  `by-case: _ NAMES... =>` (the tag `_` means the main goal, Lean's `case
  _`), and its step is a `by-case:` step in the step log. No goal: 90.

**Tactic batch 3b: lists of names and holes** (plan row TB2, 2026-11-22;
`src/front/tactics/intro.fs`, `revert.fs`, `clear.fs`, `rename-i.fs`,
`refine.fs`, the holes in `src/front/reader.fs`, `elab-term.fs` and
`new-goals.fs`; on main, done check
[2026-11-22-tb2-batch3b-done.md](../development/done-checks/2026-11-22-tb2-batch3b-done.md): compared with
pinned Lean node for node by `tests/front/tactics/batch-e/check.py`,
examples from `tests/front/tactics/batch-e/names.lf` and `holes.lf`). A
list of names, like a list of rules, sits between its bracket word and
`]`; unlike rules, names are read as written (over several lines since
batch 3c, below), and what follows `]` on the line is the
next step. Mathematically nothing new: these move hypotheses between the
goal and its context, and leave parts of a proof to later steps.

- `by-intro[ a b c ]` (nothing taken from the stack) introduces the
  goal's first binders as a, b, c in turn, each a hypothesis word
  afterwards; `_` an inaccessible one; `by-intro[ ]` one inaccessible
  (Lean's bare `intro`). After `by-revert[ h k ]`, `by-intro[ x y ] x
  by-exact` (`nl_intro`); Lean: `intro x y`. Too many names: 94 (the
  earlier ones done); `rfl`: 99. `by-intro: x` stays for one name.
- `by-revert[ h k ]` puts the hypotheses back into the goal, with every
  later one that depends on them, in the context's order: on `h : a = b`,
  `k : b = a` the goal becomes `a = b → b = a → a = b` (`nl_intro`);
  Lean: `revert h k`. A name no local has: 455 (before anything is
  reverted); a constant's name: 99; `_` or a LeanForth word: 459; none:
  460.
- `by-clear[ h k ]` removes the hypotheses, newest first whatever the
  order written, so `k : h = h` goes before `h` (`nl_clear`); Lean:
  `clear h k`. The goal depends on one: 442 (`w-clear-order.lf`: `a`
  after `h`); another hypothesis does: 441; a name twice: 440 the second
  time; errors of names as for `by-revert[`.
- `by-rename-i[ x y ]` names the newest inaccessible hypotheses, the last
  name the newest; `_` keeps one inaccessible (`nl_rename`,
  `nl_rename_hole`); Lean: `rename_i x y`. More names than inaccessible
  hypotheses: 211 (Lean logs it and goes on); none: 460.
- Holes in terms: `_` is a hole unification must fill (Lean's `_`), `?_`
  a new goal (Lean's `?_`) and `?: NAME` a new goal tagged NAME (Lean's
  `?NAME`; `?: _` is `?_`). Each is a value taking nothing: `_ Eq.refl`
  is `Eq.refl _`, `' And.intro ?_ $ ?_ $` is `And.intro ?_ ?_`. A hole
  that is no argument takes no implicit lambda (Lean's
  blockImplicitLambda); no expected type is propagated to an application
  before its hole arguments (Lean's shouldPropagateExpectedTypeFor).
- `t by-refine` (top `t`) closes the goal with t, each `?_` and `?: NAME`
  of t a new goal in its place, in the order made: `' And.intro ?_ $ ?_ $
  by-refine ' h1 by-exact ' h2 by-exact` proves `a = b ∧ b = a`
  (`rf_and`); Lean: `refine And.intro ?_ ?_`. Anonymous new goals are
  tagged as Lean's: one alone takes the goal's tag, several `refine_1`,
  `refine_2` after it (`rf_and_case`); `' And.intro ?: left $ ?: right $
  by-refine` tags them `left` and `right` (`rf_named`). A `_` unification
  fills is no goal (`_ Eq.refl by-refine`, `rf_natural`); one it leaves:
  461, Lean's "don't know how to synthesize placeholder" with its context
  (reported at the step's word, where Lean reports it at the hole), and 99
  when the hole is an argument (Lean's message then names it); an implicit
  argument left open: 95; t of another type: 96; a NAME any metavariable
  has already, an assigned or closed goal's too: 139.
- `_` in `by-exact`, `by-apply` and `by-have:`'s value: unification fills
  it (`ex_hole`: `_ Eq.refl by-exact`; `ap_hole`: `' Nat.le_refl _ $
  by-apply`; `hv_hole`: `a a ≤ ' Nat.le_refl _ $ by-have: h`); `by-exact`
  with a hole left open is 461 (also `?_`, which exact never makes a goal);
  `by-apply` with one apply leaves open, and a `?_` in `by-have:`'s value,
  are not supported yet (99, 93), where Lean makes each a goal.
  `by-specialize` makes a `_` it leaves open a goal before the main one
  (Lean's allowNaturalHoles), which text cannot reach yet: a hypothesis
  applied to a hole is the elaborator's 136.

**Tactic batch 3c: the anonymous constructor, exists and lists over
lines** (plan row TB2, 2026-11-22; `src/front/reader.fs`'s `<< >>`,
`elab-term.fs`'s port of Lean's elabAnonymousConstructor,
`src/front/tactics/exists.fs`, `src/author/runner.fs` and `scopes.fs`;
on main, done check
[2026-11-22-tb2-batch3c-done.md](../development/done-checks/2026-11-22-tb2-batch3c-done.md);
compared with pinned Lean node for node by
`tests/front/tactics/batch-f/check.py`, examples from
`tests/front/tactics/batch-f/anon.lf`, `exists.lf` and `lines.lf`).

Two whole theorems (the done checker's own, both accepted; a tactic word
needs `:= by`, a bare `:=` before it is error 81). A nested "and" from
three items, the last field taking the rest:

| LeanForth | Lean |
| --- | --- |
| `theorem t2` | `theorem t2` |
| `  Nat explicit: a  Nat explicit: b` | `(a b : Nat)` |
| `  a b = explicit: h  b a = explicit: k` | `(h : a = b) (k : b = a)` |
| `  a b = b a = a b = ∧ ∧` | `: a = b ∧ b = a ∧ a = b` |
| `:= by ⟨ ' h ' k ' h ⟩ by-exact` | `:= by exact ⟨h, k, h⟩` |
| `end t2` | |

An "if and only if" from its two directions (a = b ↔ b = a):

| LeanForth | Lean |
| --- | --- |
| `theorem t3` | `theorem t3` |
| `  Nat explicit: a  Nat explicit: b` | `(a b : Nat)` |
| `  a b = b a = ↔` | `: a = b ↔ b = a` |
| `:= by << ' Eq.symm ' Eq.symm >> by-exact` | `:= by exact ⟨Eq.symm, Eq.symm⟩` |
| `end t3` | |

- `<< a b >>` is the anonymous constructor: the one constructor of the
  expected type applied to the items. Mathematically, a pair: a proof of
  A ∧ B is a proof of A together with one of B. LeanForth: `<< ' h ' k >>`;
  Lean: `⟨h, k⟩`. `⟨ a b ⟩` is the same pair of words in Lean's spelling.
  The items are complete terms one after another, no comma (`' h
  Eq.symm` is one item); a hypothesis there takes no values, as in
  `by-rw[ ]`. It works wherever a term is read: `<< ' h ' k >> by-exact`
  proves `a = b ∧ b = a` from `h : a = b`, `k : b = a` (`an_and`); with
  more items than fields the last field takes the rest, so `⟨ ' h ' k ' h
  ⟩` is `⟨h, ⟨k, h⟩⟩` (`an_three`, `an_nested`); `<< a a Eq.refl >>`
  proves `∃ x, a = x`, written `' Eq a $ Exists` (`an_exists`; Lean
  `⟨a, Eq.refl a⟩`); `<< >>` proves `True` (`an_true`); the expected type
  is put through whnf, so `id (A ∧ B)` is And's (`an_id`). Lean's errors:
  an unknown expected type where nothing can fix it (`<< ' h ' h >>
  by-have`: 462, "Invalid `⟨...⟩` notation: The expected type of this term
  could not be determined"); no inductive type (463, Prop, which natural
  text cannot write yet); no constructor (`False`: 464); several (`a = b
  ∨ b = a`: 465, with Lean's note); too few items (`<< ' h >>` for `∧`:
  466, "Constructor `And.intro` has 2 explicit field, but only 1 was
  provided", Lean's own plural); items for a constructor with no explicit
  field (`a = b`: 467, `Eq.refl`). The error is reported at the step's
  word, with `<<`'s place as the second place (Lean reports it at `⟨`).
  `>>` with no `<<`: 83; a tactic word, `end` or `:=` before `>>`: 458 at
  `<<`; a binder opened inside: 21.
- `<< ?_ ?_ >> by-refine` gives the goals Lean's `refine ⟨?_, ?_⟩` gives,
  tagged `refine_1` and `refine_2` (`an_refine`, `an_case`), and `<< ' h
  ' k >> by-exact` is Lean's `exact ⟨h, k⟩`: the constructor forms need
  no word of their own.
- `by-exists[ e1 .. en ]` is Lean's `exists e1, .., en`: `<< e1 .. en ?_
  >> by-refine`, then `by-trivial` tried (a failure forgotten). With `h :
  a = b`, `k : b = a`: `by-exists[ ' h ' k ]` proves `a = b ∧ b = a ∧ a
  = b` (`ex_and3`; Lean `exists h, k`); `by-exists[ a ]` proves `∃ x, a
  = x` (`ex_eq`); a goal trivial cannot close stays (`ex_open`). One term
  at least (460); Lean's errors of the constructor reported at
  `by-exists[`, as Lean reports them at `exists`.
- Lists over several lines (the owner's wish of 2026-11-22): every
  bracket list (`by-rw[ ]`, `by-rewrite[ ]`, `by-rwa[ ]`, `by-exacts[ ]`,
  `by-exists[ ]`, `by-intro[ ]`, `by-revert[ ]`, `by-clear[ ]`,
  `by-rename-i[ ]`, `at[ ]`, `<< >>`) may run over lines, each item at its
  own line and place in errors and in `--steps`; `\` and `( )` comments
  may stand between the items (`lines.lf`):
  ```forth
  by-revert[ h
             k ]
  by-intro[ x       \ the first
            ( a comment ) y ] x by-exact
  ```
  A forgotten closing word does not swallow the proof: a LeanForth word
  that is never an item (in a list of names any but `_` and `*`; in a list
  of terms a tactic word, a declaration's word such as `theorem`, or
  `#check`), `end NAME`, `:=` or the text's end stops the list with 458,
  "this list is never closed", at the word that opened it.

Narrower than Lean (each an answer, never a wrong acceptance): a ⟨ ⟩
where Lean postpones its elaboration (no expected type, or one that is a
metavariable's application, for instance an operand of `+`): 132; an
expected type that is a pi of an implicit or instance binder: 133 (so is
a negation, whose arrow is the library's `Not`, of a kind the export may
have merged: `x-anon-pi.lf`, where Lean says 463 "not an inductive
type"); an item of another type: Lean's coercion first (batch 13: one found is inserted), and where none exists
Lean's application type mismatch (222, rejected; batch 10); 131, unsupported, with the text "not supported yet: a
coercion (plan FE4)", where the field's type is a pi, or a type application that is no proposition while the item's
type is one too, or the data is older than format 4.4 and a coercion is found (the theorem is not accepted); a private constructor: 139; a type longer
than 30 characters in the message: Lean indents it on its own line,
LeanForth keeps it inline. A name in `by-revert[ ]`, `by-clear[ ]` or
`at[ ]` that is no hypothesis (455) is reported at the list's word, where
Lean reports it at the name; the name's own place is recorded and shown by
`--steps`. `use` (Mathlib) is not built yet.

A worked theorem, checked with
`bin/leanforth check --env tests/front/decide-slice.ndjson --elab-data
tests/front/decide-slice.elab.ndjson FILE.lf`:

```forth
theorem an_have
  Nat explicit: a  Nat explicit: b
  a b = explicit: h  b a = explicit: k
  b a = a b = ∧
:= by
  a b = b a = ∧
  << ' h     \ the left side
     ' k >>  by-have: x
  << ' x And.right
     ' x And.left >> by-exact
end an_have
```

Mathematically: from a = b and b = a, the pair (a = b, b = a) gives b = a
∧ a = b by taking its parts in the other order. Lean: `have x : a = b ∧ b
= a := ⟨h, k⟩; exact ⟨x.2, x.1⟩`.

**Tactic blocks, slice 1: braces, `by-focus`, `by-have-by:`** (plan row
TB2, piece F, 2026-11-22; design
[TACTIC_BLOCKS.md](../design/TACTIC_BLOCKS.md), the owner's spellings of
OWNER_DECISIONS.md "Blocks in proof text"; `src/front/tactics/blocks.fs`,
`have.fs`, the runner's block modes in `src/front/tactic-run.fs`; on
main, done check
[2026-11-22-tb2-blocks1-done.md](../development/done-checks/2026-11-22-tb2-blocks1-done.md);
compared with pinned Lean node for
node by `tests/front/tactics/blocks-1/check.py`, examples from
`tests/front/tactics/blocks-1/braces.lf`, `have-by.lf` and `focus.lf`).
Three things a first proof with blocks meets (the done checker met each):
the statement and its hypotheses are written as in "A complete tactic
proof" above, and a three-part "and" A ∧ (B ∧ C), Lean's `A ∧ B ∧ C`, is
`A B C ∧ ∧` (`A B ∧ C ∧` is (A ∧ B) ∧ C); in `' Eq.symm ' h $` the
function is second and its value on top, `$ ( func value -- func(value) )`,
so `' h ' Eq.symm $` is another term; and a wrong term inside a block is
refused as anywhere else, with 96 (type mismatch) or, where Lean would
first try a coercion: one found is inserted (batch 13: `i n Int.add_comm
by-have:= k` with `i : Int` and `n : Nat` gives `k : i + ↑n = ↑n + i`),
with none Lean's type mismatch (221, or 222 for an argument: exit 4,
rejected; batch 10), and 131 "not supported yet: a coercion" (exit 2,
not accepted) where the expected type is a pi, or a type application
that is no proposition while the term's type is a type application too
(Lean's monad lift), or the data older than format 4.4 and a coercion
found. A term whose type is no type application is coerced to one (batch
14, Lean's coerceMonadLift? giving way at once): `o n =` with `o : Option
Nat` and `n : Nat` is `o = some n`, as in Lean. When the search cannot tell yet, because a type still
holds a metavariable (`h2 h1 Nat.le_trans by-have:= k` with `h1 : a ≤ b`
and `h2 : b ≤ c` swapped, where `h1` meets `c ≤ ?m`), the coercion waits
as in Lean: it is tried again whenever the other waiting problems are,
first by unifying the two types at default transparency, and when it is
still open at the end, LeanForth gives Lean's type mismatch, 222 for an
argument, 221 for a term (exit 4, rejected; batch 11,
`tests/front/simp-init-cases/w_coe_postponed.lf`). A run stops at a file's first error: no later theorem of
the file is reported, and the library's declarations print before the
file's own theorems. A block is a group of tactics that works on part
of the proof. A brace `{ ... }` closes itself; a block a `by-` word opens
closes with `by-end`. Blocks nest and may run over lines.

- `{ tacs }` is Lean's bullet `· tacs` (and Lean's own `{ tacs }`, which
  differs only as the whole body of a `have`'s `by` inside `try`: see
  "Tactic blocks, slice 3"): the
  first goal alone, the tactics, and at `}` no goal may be left; the
  other goals come back after it. Mathematically: one case of a proof
  with several parts, finished before the next. With `h : a = b`, `k : b
  = a`: `by-constructor { ' h by-exact } { ' k by-exact }` proves `a = b
  ∧ b = a` (`br_and`); Lean: `constructor` / `· exact h` / `· exact k`.
  A goal left at `}`: 89, "unsolved goals", at `}` as Lean's; `{` with
  no goal: 90, "No goals to be solved", also at `}` as Lean's; `{ }` is
  read, as Lean's parser reads it, and is 89 over a goal. Names given
  inside a brace go at its `}`, so two braces may both name a hypothesis
  `x` (`br_names`). A brace may
  stand in an alternative's or a case's block: `| zero => { by-constructor
  { by-rfl } { by-rfl } }` (`br_ind`), `by-case: right => { ' k by-exact }
  by-end` (`br_case`; Lean: `case right => · exact k`, where `{` stands
  for the bullet: Lean's `case` takes no `{ }` block, and rejects
  `case right => { exact k }` as unexpected syntax).
- `by-focus tacs by-end` is Lean's `focus tacs`: the first goal alone, the
  tactics; the goals they leave come back first, before the others, and
  none need be closed (`fo_open`: `by-constructor by-focus a b = ' h
  by-have: x by-end ' x by-exact ' k by-exact`; Lean: `constructor` /
  `focus` / `  have x : a = b := h` / `exact x` / `exact k`). No goal: 90.
  Names given inside stay after `by-end`.
- `T by-have-by: h tacs by-end` is Lean's `have h : T := by tacs`:
  mathematically, an intermediate claim T with its own proof. The tactics
  prove T from the goal's hypotheses (h is not one of them), then the
  goal goes on with h : T. With `h : a = b`: `b a = by-have-by: k ' Eq.symm
  ' h $ by-exact by-end ' k by-exact` proves `b = a` (`hb_symm`; Lean:
  `have k : b = a := by exact Eq.symm h` / `exact k`). Goals left at
  `by-end`: 89 at `by-have-by:` (Lean's at `by`), always reported, as
  Lean's; `_` as the name: 99 (not supported yet). Names given inside the
  block go at its `by-end`; h stays.
- Closers: `}` with no brace open (83), at an alternative, a case or a
  `by-` block (83, that block's place second); `by-end` in a brace (83,
  the `{` second); `end NAME` with a brace open (82, the `{` second); `|`
  inside a brace (83); an empty `by-focus` or `by-have-by:` (85); `{` and
  `}` are no names (84) and name no binder (78); `{` right inside
  `by-induction-with`, before its first `|`, is Lean's pre-tactic, not
  supported yet (72).

A worked theorem with nested braces and a have-by, checked with
`bin/leanforth check --env tests/front/decide-slice.ndjson --elab-data
tests/front/decide-slice.elab.ndjson FILE.lf` (`hb_inner` of
`have-by.lf`):

```forth
theorem hb_inner
  Nat explicit: a  Nat explicit: b
  a b = explicit: h  b a = explicit: k
  b a = a b = ∧
:= by
  a b = b a = ∧ by-have-by: j
    by-constructor
    { a b = ' h by-have: x  ' x by-exact }
    { ' k by-exact }
  by-end
  ' And.intro ' And.right ' j $ $ ' And.left ' j $ $ by-exact
end hb_inner
```

Mathematically: first the claim j : a = b ∧ b = a, proved part by part
(the left part through an intermediate x : a = b), then b = a ∧ a = b
from j's parts in the other order. Lean: `have j : a = b ∧ b = a := by` /
`  constructor` / `  · have x : a = b := h` / `    exact x` / `  · exact
k` / `exact And.intro (And.right j) (And.left j)`.

Narrower than Lean (each an answer, never a wrong acceptance): where Lean
logs an error, admits the goal and goes on (a brace's or an alternative's
`closeUsingOrAdmit`, a term that does not elaborate, a have-by's unsolved
goals), LeanForth stops at that first error; the verdict is the same,
rejected, but Lean may report further errors that LeanForth does not
(the owner's decision 6). A term error inside a have-by inside a block
that does not recover (a slice 3 `try`) is final in LeanForth, where Lean
throws it on and the `try` takes it (Lean's errToSorry; slice 3 models it, see
"Tactic blocks, slice 3" below). have-by's unsolved goals are told at `by-have-by:`, Lean's at
`by`. `try`, `first`, `any_goals` and `repeat` are slice 3 of the
design, not built yet.

**Tactic blocks, slice 2: `t1 <;> t2` and `by-all-goals`** (plan row
TB2, piece F, 2026-11-22; on main, done check
[2026-11-23-tb2-blocks2-done.md](../development/done-checks/2026-11-23-tb2-blocks2-done.md);
a refused proof text exits 4, its error number in the message's "error
NNN"; an "and" of four parts A ∧ (B ∧ (C ∧ D)) is `A B C D ∧ ∧ ∧`, and
(A ∧ B) ∧ (C ∧ D), which two `by-constructor` steps split evenly, is
`A B ∧ C D ∧ ∧`; goals a chain leaves open are closed by the steps after
it, for instance by a `by-all-goals` block; `src/front/tactics/blocks.fs`, the reader's then-step in
`src/front/tactic-syntax.fs`, the runner's per-goal modes in
`src/front/tactic-run.fs`; compared with pinned Lean node for node by
`tests/front/tactics/blocks-2/check.py`, examples from
`tests/front/tactics/blocks-2/and-then.lf` and `all-goals.lf`).

- `t1 <;> t2` is Lean's `t1 <;> t2`, the macro `focus (t1; all_goals t2)`
  (Init/Tactics.lean:451-456): t1 on the first goal alone, then t2 on each
  goal t1 leaves, then the other goals after those left. Mathematically:
  split a claim into cases and treat every case the same way. With `h :
  a = b`, `k : b = a`: `by-constructor <;> by-assumption` proves `a = b ∧
  b = a` (`at_and`; Lean: `constructor <;> assumption`). Lean's token stays
  between the two steps; t1 is the step just before `<;>` in its block, a
  closed block too (`n by-induction-with | zero => by-rfl | succ m ih =>
  by-rfl by-end <;> by-rfl`, `at_ind`; Lean: `(induction n with | zero =>
  rfl | succ m ih => rfl) <;> rfl`); t2 is one tactic or one block
  (`by-constructor <;> { by-assumption }`, `at_brace`; Lean: `constructor
  <;> { assumption }`), and an `at[ ]` after t2 belongs to t2
  (`by-intro: x <;> by-symm at[ x ]`, `at_loc`). `a <;> b <;> c` is `(a
  <;> b) <;> c`, as Lean's: the goals b leaves, in order, then c on each
  (`at_chain`). When t1 leaves no goal, t2 never runs (`at_none`: `' h
  by-exact <;> ' k by-exact` is accepted, as Lean accepts `exact h <;>
  exact k`). Names given in t1 or t2 stay after the chain, as Lean's do,
  in each goal that has them (`at_names`). A chain may stand in a brace,
  a `by-` block or an alternative (`at_inner`, `at_alt`).
- `by-all-goals tacs by-end` is Lean's `all_goals tacs`
  (BuiltinTactic.lean:229-253): the tactics once on each goal, that goal
  alone, a goal already solved when its turn comes skipped; the goals each
  run leaves, in order, are the goals after it. Mathematically: the same
  argument in every open case. `by-constructor by-all-goals by-assumption
  by-end` proves `a = b ∧ b = a` (`ag_and`; Lean: `constructor` /
  `all_goals assumption`); on `∃ x, a = x`, `by-constructor by-all-goals
  by-rfl by-end` runs `by-rfl` once: it proves `a = ?w` and so chooses the
  witness ?w, the second goal, which is then skipped (`ag_assigned`).
  Names given inside stay after `by-end`.
- Errors: a goal t2 or the block fails on fails the proof, at that step,
  with Lean's message (the first goal that fails: `w-then-second.lf`,
  `w-ag-second.lf`, 96 "Type mismatch"); goals left at the proof's end:
  89 with every goal and its tag (`w-then-open.lf`); `<;>` with no step
  before it in its block (first in a block, right after another `<;>`):
  468; nothing after it, before `}`, `by-end`, `|` or `end`: 85 at that
  word, the `<;>` second; a value before `<;>`: 86; `<;>` right inside
  `by-induction-with`, before its first `|`: 72 (Lean's pre-tactic);
  `at[` right after `<;>`: 453; t1 with no goal: 90 at t1, Lean's focus.

A worked theorem with `<;>` (`at_rest` of `and-then.lf`), checked with
`bin/leanforth check --env tests/front/decide-slice.ndjson --elab-data
tests/front/decide-slice.elab.ndjson FILE.lf`:

```forth
theorem at_rest
  Nat explicit: a  Nat explicit: b
  a b = explicit: h  b a = explicit: k
  a b = a b = ∧ b a = ∧
:= by
  by-constructor
  by-constructor <;> ' h by-exact <;> ' h by-exact
  ' k by-exact
end at_rest
```

Mathematically: (a = b ∧ a = b) ∧ b = a splits into a = b ∧ a = b and
b = a; the first splits again and h proves both parts; the chain's last
step finds nothing left of the first part, and k proves the second.
Lean: `constructor` / `constructor <;> exact h <;> exact h` / `exact k`.

A worked theorem with `by-all-goals` (`ag_left` of `all-goals.lf`), the
same command:

```forth
theorem ag_left
  Nat explicit: a  Nat explicit: b
  a b = explicit: h  b a = explicit: k
  a b = a b = ∧ b a = b a = ∧ ∧
:= by
  by-constructor
  by-all-goals by-constructor by-end
  ' h by-exact
  ' h by-exact
  ' k by-exact
  ' k by-exact
end ag_left
```

Mathematically: (a = b ∧ a = b) ∧ (b = a ∧ b = a) splits into its two
halves, each half splits again, and the four parts come in order, those of
the first half first. Lean: `constructor` / `all_goals constructor` /
`exact h` / `exact h` / `exact k` / `exact k`.

Narrower than Lean (each an answer, never a wrong acceptance): where
Lean's `all_goals` (and so `<;>`) logs an error, admits that goal, runs
the other goals and aborts at the end, LeanForth stops at the first error
(the owner's decision 6; the same verdict and the same first error). The
error goes on to the blocks around it, as Lean's abort does: a
`by-any-goals` pass takes it back with the pass (slice 3), a brace or the
proof's `by` keeps it (final). A name given by t1 and used
after the chain on a goal that lacks it is 76 (malformed elaboration)
where Lean says unknown identifier (`w-then-name.lf`; both reject,
TACTIC_STATUS row NR).

**Tactic blocks, slice 3: `by-try`, `by-first`, `by-repeat`, `by-any-goals`**
(plan row TB2, piece F; design [TACTIC_BLOCKS.md](../design/TACTIC_BLOCKS.md); done on main
6effda9d, done check [2026-11-25-tb2-blocks3-done.md](../development/done-checks/2026-11-25-tb2-blocks3-done.md);
a wrong proof text is refused with exit 4, a shape not supported yet with exit 2;
`src/front/tactics/blocks.fs` over the
runner's handlers in `src/front/tactic-run.fs`; tests in `tests/front/tactics/blocks-3/`).
Each is a block closed by `by-end`; the steps inside may be any tactics or blocks. A
handler block takes back only Lean's own errors: a refusal of LeanForth's (not supported,
no room, out of fuel, an internal fault) passes through every one of them.

| Mathematics | LeanForth | Lean |
|---|---|---|
| try an argument; if it fails, as if not tried | `by-try ' k by-exact by-end` | `try exact k` |
| the first of several arguments that works | `by-first \| ' k by-exact \| ' h by-exact by-end` | `first \| exact k \| exact h` |
| the argument again until it no longer applies | `by-repeat by-constructor by-end` | `repeat constructor` |
| the argument in each case where it works | `by-any-goals ' h by-exact by-end` | `any_goals exact h` |
| try the argument in every case left | `by-constructor <;> by-try ' h by-exact by-end` | `constructor <;> try exact h` |

- `by-try tacs by-end` is Lean's `try tacs` (Init/Tactics.lean:445, `first | tacs | skip`):
  when the block fails with Lean's error, the proof goes on from the state as it was at
  `by-try` (goals, assignments, names, step log); the tactics inside run without Lean's
  error recovery, so an error Lean would log there is thrown and taken back.
  `by-try ' k by-exact by-end ' h by-exact` proves `a = b` (`try_skip`).
- `by-first | tacs | tacs ... by-end` is Lean's `first` (BuiltinTactic.lean:631-641): each
  alternative is begun by `|` and runs on the state as it was at `by-first`; the first that
  ends is kept and the rest never run; every alternative but the last runs without error
  recovery; the last runs as the block around it does, and its error is the block's
  (`w-first-all.lf`, 96). One alternative alone is that block. An alternative that closes a
  goal and then fails is rolled back whole (`first_rollback`). Names given in the
  alternative that ran stay after `by-end` (`names_first`).
- `by-repeat tacs by-end` is Lean's `repeat` (Elab/Tactic/Repeat.lean:17-26): the block again
  and again, without error recovery, until a pass fails; that pass is put back, the earlier
  ones kept. A block that never fails is stopped by the run's step fuel: error 91 (exit 3),
  never a loop.
- `by-any-goals tacs by-end` is Lean's `any_goals` (BuiltinTactic.lean:256-270): the block on
  each goal alone, in order; where it fails that goal is kept as it was; the goals left are
  those of each pass, in order. It fails only when it ends on no goal: 469, Lean's "Tactic
  failed on all goals:" at `by-any-goals` (also with no goal at all; Lean prints the block's
  text after it, LeanForth does not). A failing `by-all-goals` or `<;>` inside a pass is
  taken back with the pass (`any_all_goals`, `any_chain`).
- `t <;> by-try ... by-end` and `t <;> by-first ... by-end`: a block is one t2 (`try_then`,
  `first_then`).
- Errors: an empty `by-first` or alternative 85; a tactic before the first `|` 72; `|`
  where no `by-first` or `by-induction-with` is innermost 83.

A worked theorem with each word (from `try.lf`, `first.lf`, `repeat.lf`, `any-goals.lf`), each
checked with `bin/leanforth check --env tests/front/decide-slice.ndjson --elab-data
tests/front/decide-slice.elab.ndjson FILE.lf`:

```forth
theorem try_partial
  Nat explicit: a  Nat explicit: b
  a b = explicit: h  b a = explicit: k
  a b = b a = ∧
:= by
  by-constructor
  by-try ' h by-exact ' h by-exact by-end
  ' h by-exact
  ' k by-exact
end try_partial
```

Mathematically: a = b ∧ b = a splits in two; the attempt to prove both parts by h proves
the first and fails on the second, so it is dropped whole, and h and k prove the parts.
Lean: `constructor` / `try (exact h; exact h)` / `exact h` / `exact k`.

```forth
theorem first_then
  Nat explicit: a  Nat explicit: b
  a b = explicit: h  b a = explicit: k
  a b = b a = ∧
:= by
  by-constructor <;> by-first | ' k by-exact | ' h by-exact by-end
end first_then
```

Mathematically: in each part, k if it fits, else h. Lean: `constructor <;> first | exact k |
exact h`.

```forth
theorem repeat_ctor
  Nat explicit: a  Nat explicit: b
  a b = explicit: h  b a = explicit: k
  a b = a b = ∧ b a = ∧
:= by
  by-repeat by-constructor by-end
  ' h by-exact
  ' h by-exact
  ' k by-exact
end repeat_ctor
```

Mathematically: split conjunctions until the first part is an equation, then prove the
three parts. Lean: `repeat constructor` / `exact h` / `exact h` / `exact k`.

```forth
theorem any_some
  Nat explicit: a  Nat explicit: b
  a b = explicit: h  b a = explicit: k
  a b = b a = ∧
:= by
  by-constructor
  by-any-goals ' h by-exact by-end
  ' k by-exact
end any_some
```

Mathematically: h proves the parts it fits (a = b); k the one left. Lean: `constructor` /
`any_goals exact h` / `exact k`.

Narrower than Lean (each an answer, never a wrong acceptance): where Lean logs an error and
goes on (a term that does not elaborate, a brace that fails, under error recovery) while a
block that may still take it back is open (a `by-any-goals` pass, which keeps error
recovery for its steps, a `by-first`'s last alternative and a `by-have-by:` in it),
LeanForth cannot tell
whether a later failure will take the message back: it answers 490, not supported yet
(exit 2), "Lean logs this error and goes on; a block around may take it back: not followed
yet" (`u-any-term.lf`, `u-any-brace.lf`, which Lean rejects; `u-any-gap.lf`, which Lean
accepts: the known gap, until "log and carry on, as Lean"). The same holds for an error a
tactic's own alternatives may take back (a macro's rules). Outside such a block the error
is Lean's rejection, as before. A `by-have-by:` inside `by-try`, `by-repeat` or an
alternative of `by-first` but the last does not recover either, as in pinned Lean: a brace
that fails in it after a step is thrown, and the block around takes the whole `have` back,
so `by-try b a = by-have-by: j b a = by-show { ' h by-exact } by-end by-end` then
`' h by-exact` is accepted and a later `' j by-exact` is refused (error 76; Lean: "Unknown
identifier `j`"). Mathematically: the failed attempt at b = a leaves nothing behind. Lean:
`try (have j : b = a := by show b = a; (· exact h))` / `exact h` (`recover.lf`,
`w-try-brace.lf`). A brace that is the `by-have-by:`'s whole body (its first and only
step) is the exception, observed on pinned Lean: Lean logs the error of `by { exact h }`
and `by { { exact h } }` there and rejects, while it throws that of `by · exact h`,
`by (· exact h)` and `by skip; { exact h }` and accepts. So
`by-try b a = by-have-by: j { ' h by-exact } by-end by-end` then `' h by-exact` answers 490
(`u-try-have-brace.lf`, `u-try-have-brace2.lf`; never accepted), and outside any
`by-try`, `by-first` or `by-repeat` the brace's error is Lean's rejection.

A statement's hypothesis whose type is written as a `∀` or an arrow
takes values, so it is written with a tick when it stands alone, `' h
by-apply`; one whose type is a relation or is headed by a constant (`¬`
too) takes none.

### D.1 Glossary

| Word | Takes from the stack | How it reads the line | What it creates or changes | What it does | Lean |
| --- | --- | --- | --- | --- | --- |
| `by` | `( -- )` | ordinary; right after `:=` only (error 69 elsewhere; natural form; error 51 in kernel form) | read: records the proof's position and opens the tactic block (step 0) | Marks that a tactic proof follows `:=`. | `:= by` |
| `by-rfl` | `( -- )` | ordinary | read: a step. Run: assigns the main goal `Eq.refl` and removes it from the goals | Closes the goal `a = b` when both sides are definitionally equal (otherwise error 97), and `p ↔ p` by `Iff.rfl` (`rf_iff`); a goal that is no relation (`¬p`): 457 with Lean's hint; `x R x` for another relation R, with elaboration data of format 4.4 (batch 12): Lean's error 529, "No `[refl]` lemma registered for relation", when R has no `@[refl]` lemma (`a < a`; in Init only `Iff`, `List.Perm`, `Array.Perm` and `Vector.Perm` have one), an ordinary failure that `try` undoes, so `by-rw[`'s closing rfl goes on as Lean's; 93 when R has a lemma (applying it is not ported yet) or with older data, the cause named below the message (batch 14). | `rfl` |
| `by-exact` | `( t -- )` | ordinary | read: a step holding the term. Run: elaborates t against the goal, assigns it, removes the goal | Closes the goal with the term t; a goal named in either type may be assigned, as Lean's `exact` does; a type mismatch is error 96, a wrong number of values 86 or 87. | `exact t` |
| `by-intro: HYP-NAME` | `( -- )` | parsing: one name, or `_` | read: a step; HYP-NAME becomes a hypothesis word in the locals. Run: replaces the goal by one with the first binder introduced | Introduces one hypothesis HYP-NAME from the goal's first binder, of the binder's kind (explicit, implicit `{x}` or strict implicit `⦃x⦄`; an instance binder `[x]` is not supported yet, 99); a goal that shows no binder is unfolded first, as Lean's whnf at the transparency in force (batch 9): `¬p` gives HYP-NAME : p and the goal `False`, `a ≠ b` HYP-NAME : a = b (not inside `by-with-reducible`, where `¬` stays); `_` leaves it inaccessible (it cannot be written afterwards); error 94 when there is none (`a < 1` unfolds to `Nat.le`, no binder), 84 when HYP-NAME is a LeanForth word. | `intro HYP-NAME` |
| `by-sorry` | `( -- )` | ordinary | read: a step. Run: assigns the goal `sorryAx T Bool.false`, records an open part | Closes the goal with an open part; the declaration is accepted but reported NOT PROVED. | `sorry` |
| `by-apply` | `( t -- )` | ordinary | read: a step holding t. Run: assigns the main goal t applied to new goals, which take its place | Closes the goal with t when t's conclusion fits it; t's arguments the goal does not fix become goals. No fit: error 380; an instance not found: 125; an instance found that differs from the one the goal fixes: 384; t still unknown after elaboration: 99 (not supported yet). | `apply t` |
| `by-assumption` | `( -- )` | ordinary | read: a step. Run: assigns the main goal the newest hypothesis whose type is the goal's, removes the goal | Closes the goal with a hypothesis; none fits: error 381. | `assumption` |
| `by-constructor` | `( -- )` | ordinary | read: a step. Run: as `by-apply` with the first constructor of the goal's inductive type that fits | Proves an `And`, `Or`, `True`, `≤`... goal by one of its constructors; the goal is no inductive type: 382; none fits: 383. | `constructor` |
| `by-left` | `( -- )` | ordinary | read: a step. Run: as `by-apply` with the first of the goal's two constructors | Proves an `Or`, `≤`... goal by its first constructor; the goal is no inductive type: 385; it has not two constructors: 386; the constructor does not fit: 380. | `left` |
| `by-right` | `( -- )` | ordinary | read: a step. Run: as `by-apply` with the second of the goal's two constructors | Proves an `Or`, `≤`... goal by its second constructor; the goal is no inductive type: 387; it has not two constructors: 388; the constructor does not fit: 380. | `right` |
| `by-exfalso` | `( -- )` | ordinary | read: a step. Run: assigns the main goal `False.elim` of a new goal `False`, which takes its place with its name | Turns any goal into `False`; no error of its own. | `exfalso` |
| `by-intros` | `( -- )` | ordinary | read: a step. Run: replaces the main goal by one with every leading binder introduced | Introduces all the goal's leading binders as inaccessible hypotheses, unfolding nothing; none leaves the goal as it is; a `let` or an instance binder: 99 (not supported yet). | `intros` |
| `by-clear` | `( t -- )` | ordinary | read: a step holding t. Run: replaces the main goal by one whose context lacks t | Removes the hypothesis t; t no hypothesis: 389; another hypothesis depends on it: 441; the goal does: 442. | `clear t` |
| `by-change` | `( T -- )` | ordinary | read: a step holding T. Run: replaces the main goal by one of type T, the old one assigned `id` of it (the same goal when T is its type) | Restates the goal as a definitionally equal T; not equal: 443; T no proposition: 96. | `change T` |
| `by-show` | `( T -- )` | ordinary | read: a step holding T. Run: as `by-change` on the first goal T fits, which becomes the main goal | Picks and restates the goal T fits; none: 444 (one goal), 445 (several); no goal: 90. | `show T` |
| `by-swap` | `( -- )` | ordinary | read: a step. Run: the second goal becomes the first | Swaps the first two goals; fewer than two: 446. | `swap` (Batteries) |
| `by-specialize` | `( t -- )` | ordinary | read: a step holding t. Run: a new hypothesis of t's type, named as t's head hypothesis, which goes when nothing depends on it | Replaces the hypothesis h by t = h applied; t's head no hypothesis: 447; a hole of t left open is a new goal before the new main one (Lean's allowNaturalHoles), which text cannot reach yet: a hypothesis applied to a hole is 136. | `specialize t` |
| `by-revert` | `( h -- )` | ordinary | read: a step holding h. Run: replaces the main goal by one with h, and the hypotheses that depend on it, as binders | Puts h back into the goal; h no hypothesis: 389; a `let` among them: 93. | `revert h` |
| `by-delta` | `( f -- )` | ordinary | read: a step holding f. Run: replaces the main goal by one with f unfolded, assigned `id` of it | Unfolds the definition f in the goal; nothing to unfold (a theorem's name too): 448; f no constant: 99. | `delta f` |
| `by-unfold` | `( f -- )` | ordinary; a trailing `at[ h ... ]` may follow | read: a step holding f. Run: in the main goal's context, f elaborated; at each place, the place's type unfolded and changed in place (`id` of the new target; a hypothesis replaced definitionally) | Unfolds the definition f, or the let variable f, at the goal or the hypotheses named (D.14); a recursive definition by its `eq_def` through simp, with a proof; nothing changed: 507; a local with no value: 508; a definition whose data the export left out: 93; f no constant or local, `at[ * ]`: 99. | `unfold f` |
| `by-unfold[ f ... ]` | `( -- )` | parsing: a list of terms up to `]`; a trailing `at[ h ... ]` may follow | read: a step holding the terms. Run: `by-unfold` of each in order, each at every place named | As `by-unfold`, for several names in order; `<-`: 99. | `unfold f g` |
| `by-contradiction` | `( -- )` | ordinary | read: a step. Run: assigns the main goal a proof from contradictory hypotheses, removes it | Closes the goal from `False`, `¬p` and `p`, `a ≠ a`, a statement `decide` refutes, or a hypothesis of a type with no constructor and no index (`Empty`: exfalso, then cases); none: 449; an indexed family's case split or `noConfusion` it would need: 99 (not supported yet). | `contradiction` |
| `by-trivial` | `( -- )` | ordinary | read: a step. Run: the first of Lean's rules for `trivial` that closes the goal | Closes simple goals (`True`, `a = a`, `∧` of such, closed decidable ones, contradictions, a hypothesis); all fail: 381; a rule not supported yet: 99. | `trivial` |
| `by-absurd` | `( h -- )` | ordinary | read: a step holding h. Run: assigns the main goal `absurd` of h and a new goal, which takes its place | Leaves the goal `p` for `h : ¬p`, else `¬p` for `h : p`. | `absurd h` (Batteries) |
| `by-have: HYP-NAME` | `( T e -- )` | parsing: one name after it, on its line | read: a step holding T and e; HYP-NAME a hypothesis word. Run: assigns the main goal `have HYP-NAME : T := e; ?g`, the new goal ?g in its place | Adds HYP-NAME : T proved by e; e not of type T: 96; T no type: 130; `_`: 99; a value leaving a metavariable: 93. | `have HYP-NAME : T := e` |
| `by-have` | `( e -- )` | ordinary | read: a step holding e; `this` a hypothesis word. Run: as `by-have:` with T the type of e | Adds `this` proved by e; e leaving a metavariable: 93. | `have := e` |
| `by-have:= HYP-NAME` | `( e -- )` | parsing: one name after it, on its line | read: a step holding e; HYP-NAME a hypothesis word. Run: as `by-have` | Adds HYP-NAME proved by e, of e's type; `_` (batch 10): an inaccessible `x✝`, as Lean's `have _ := e`; e leaving a metavariable: 93. | `have HYP-NAME := e` |
| `by-let: HYP-NAME` | `( T e -- )` | parsing: one name after it, on its line | read: as `by-have:`. Run: as `by-have:` with a `let`, whose value later steps unfold | Adds HYP-NAME : T := e; e not of type T: 96. | `let HYP-NAME : T := e` |
| `by-suffices: HYP-NAME` | `( T e -- )` | parsing: one name after it, on its line | read: as `by-have:`. Run: assigns the main goal `have HYP-NAME : T := ?g; e`, ?g of type T in its place | Proves the goal by e from HYP-NAME : T, leaving T; e not of the goal's type: 96. | `suffices HYP-NAME : T from e` |
| `by-have-goal: HYP-NAME` | `( T -- )` | parsing: one name after it, on its line | read: a step holding T; HYP-NAME a hypothesis word. Run: two goals, T (tag HYP-NAME), then the main goal with HYP-NAME : T | States HYP-NAME : T to be proved first; T no type: 130. | `have HYP-NAME : T` (Mathlib) |
| `by-replace: HYP-NAME` | `( T e -- )` | parsing: one name after it, on its line | read: as `by-have:`. Run: `by-have:`, then the old hypothesis of that name removed when nothing depends on it | Replaces HYP-NAME by a new one of type T; errors as `by-have:`. | `replace HYP-NAME : T := e` |
| `by-induction` | `( t -- )` | ordinary | read: a step holding t. Run: replaces the main goal by one goal per case | Induction on the variable t; the cases are left open (alone it ends in error 89). A hypothesis that depends on t (`h : a ≤ b` for `a by-induction`) is generalized, as Lean's: taken out before, given back by its own name in each case (batch 10; `tests/front/simp-init-cases/ind_gen.lf`); a trailing `generalizing[ ]` names more (below). | `induction t` |
| `by-induction-with` | `( t -- )` | ordinary; opens a block that `by-end` closes | read: a block step holding t. Run: as `by-induction`, each case taken by an alternative | Induction on t with the cases written as alternatives; hypotheses that depend on t are generalized as for `by-induction`, and those a trailing `generalizing[ ]` names (before the first `\|`). | `induction t with` |
| `by-cases` | `( t -- )` | ordinary | read: a step holding t (a hypothesis `' h` or a variable). Run: the main goal replaced by one goal per constructor that can occur, each with that constructor's fields (inaccessible names) and its equations solved | Case analysis on t (prover batch A, `tests/front/tactics/prover-a/`): `C.casesOn` (`Nat.casesAuxOn` for Nat); an inductive family's indices are generalized with equations (`Eq`, or `HEq` when the types differ: `' h by-cases` on `h : a ≤ b`), which each case solves by substitution, `injection` (`List.cons.noConfusion`, `Nat.Internal.elimOffset` for `a + 1 = b + 1`) or, for constructors that differ, closes (`0 = a + 1`: no goal, `noConfusion_of_Nat`); no inductive type: 646 with Lean's explanation; a term that is no free variable, a let, an equation only Lean's `acyclic` solves: 99 (not supported yet). | `cases t` |
| `by-cases-with` | `( t -- )` | ordinary; opens a block that `by-end` closes | read: a block step holding t. Run: as `by-cases`, each case taken by an alternative `\| ctor fields => tactics` | Case analysis with the cases written as alternatives; a case its equations close and an alternative wrote: 645 ("Alternative `refl` is not needed"); a case that can occur and no alternative wrote: 207. | `cases t with` |
| `\| CASE-TAG HYP-NAME ... =>` | `( -- )` | parsing: tokens of its line up to `=>`; only right inside `by-induction-with` (error 83 elsewhere) | read: an alternative block; the names become hypotheses until the alternative ends. Run: introduces the case's fields and runs the block | One alternative of an induction. CASE-TAG is the name of the case (`zero`, `succ`); each HYP-NAME becomes a new word for one of the case's variables or hypotheses (`k`, `ih` in `\| succ k ih =>`) until the alternative ends. The alternative ends at the next `\|` or at `by-end`. | `\| tag names =>` |
| `=>` | | read only by `\|` and `by-case:` as their terminator; run alone it is error 84 | none | Ends an alternative's header. | `=>` |
| `by-end` | `( -- )` | ordinary | read: closes the innermost `by-induction-with`, `by-case:`, `by-focus` or `by-have-by:` block | Closes the block; with none open, or a brace innermost (the `{` second), error 83; an empty `by-focus` or `by-have-by:` block: 85. | indentation |
| `{` .. `}` | `( -- )` | ordinary; `{` opens a block that its own `}` closes, over lines; may nest | read: a block step; names given inside it go at `}`. Run: the first goal alone, the block, no goal left at `}`, the other goals back | Works on the first goal alone and must close it (Lean's bullet); a goal left: 89 at `}`; no goal: 90 at `}`; `}` with no brace innermost: 83 (the open block second). | `· tacs`, `{ tacs }` |
| `<;>` | `( -- )` | ordinary; opens a block of one step, closed by the next tactic word or closer after that step | read: marks the step before it in its block (t1; none: 468) and opens the then-block after it, t2 its one step (none: 85 at the closer). Run: t1 on the first goal alone, t2 on each goal t1 leaves, then the other goals | `t1 <;> t2`: treats every goal t1 makes alike; a value before it: 86. | `t1 <;> t2` |
| `by-all-goals` | `( -- )` | ordinary; opens a block that `by-end` closes | read: a block step; names given inside it stay. Run: the block once on each goal not solved when reached, that goal alone; the goals each run leaves, in order, are the goals after it | Runs the same tactics on every goal; the first goal they fail on stops the proof with its error. | `all_goals tacs` |
| `by-paren` | `( -- )` | ordinary; opens a block that `by-end` closes | read: a block step; names given inside it stay. Run: the steps on the goals as they are, nothing checked at `by-end` | Lean's `(t; t')`, written so because `(` starts a Forth comment (prover batch A): `' h by-cases <;> by-paren by-first \| ... by-end by-end`; empty: 85. | `(tacs)` |
| `by-focus` | `( -- )` | ordinary; opens a block that `by-end` closes | read: a block step; names given inside it stay. Run: the first goal alone, the block, then the goals it leaves before the others | Works on the first goal alone without having to close it; no goal: 90. | `focus` |
| `by-have-by: HYP-NAME` | `( T -- )` | parsing: one name after it, on its line; opens a block that `by-end` closes | read: a block step holding T; HYP-NAME a hypothesis word after the block, names given inside it go at `by-end`. Run: a new goal T, untagged, in the main goal's context, the main goal assigned `have HYP-NAME : T := ?p; ?g` (?g in its place), then the block on ?p alone | Proves the claim T by its own tactics, then goes on with HYP-NAME : T; goals left at `by-end`: 89 (always reported); T no type: 130; `_`: 99. | `have HYP-NAME : T := by tacs` |
| `by-rw[` | `( -- )` | ordinary; opens a rule block that `]` closes | read: a block step. Run: rewrites the goal with each rule, then tries `by-rfl` | Starts a list of rewrite rules; every value built until `]` is a rule: an equation `a = b`, or an `↔` `p ↔ q`, which rewrites p to q by the equation `p = q` proved by `propext` (batch 9; the theorem's axioms then name `propext`), either way and under the rule's binders. The closing `rfl` is tried as Lean's `try (with_reducible rfl)`: on a relation with no `@[refl]` lemma (`a < 0`, even `?n < 0` after `by-apply`) it fails and is undone with elaboration data of format 4.4 (batch 12), and stops with 93 with older data. A rule's premise that the rewrite leaves open (`' Nat.sub_add_cancel` on `n - m + m`: its `m ≤ n`), and a `?_` in the rule, become goals right after the rewritten one, a later rule's before an earlier one's, as Lean's (prover batch B); three or more open holes made by one rule: 99. | `rw [` |
| `by-rewrite[` | `( -- )` | ordinary; opens a rule block that `]` closes | read: as `by-rw[`. Run: rewrites with each rule, no `by-rfl` | The same without the closing `rfl`. A rule naming a definition (`' Nat.pow`, prover batch A) rewrites with its equation theorems, each in turn until one rewrites (Lean's `rw [f]`); none: 647, "Failed to rewrite using equation theorems for `Nat.pow`", with the hint "Try rewriting with `Nat.pow.eq_def`" when there are several; for `by-rw[` too. New goals a rule leaves: 99 (not supported yet). | `rewrite [` |
| `]` | `( r1 ... rn -- )` | ordinary | read: the n values become the block's rules (or terms), in order; closes it | Ends the list of `by-rw[`, `by-rewrite[`, `by-rwa[`, `by-simp-only[`, `by-simp[`, the four `by-simpa` brackets, `by-dsimp[`, `by-dsimp-only[`, `by-simp-all[`, `by-simp-all-only[`, `by-simp-rw[`, `by-exacts[` or `by-exists[`; with none open, error 83; with a `<<` open inside the list, 458 at `<<` (its `>>` is missing). | `]` |
| `<-` | `( r -- )` (top: the rule just written) | ordinary; only inside `by-rw[`, `by-rewrite[`, `by-rwa[`, `by-simp-only[`, `by-simp[`, `by-simp-rw[`, a `by-simpa` bracket, `by-dsimp[`, `by-dsimp-only[`, `by-simp-all[` or `by-simp-all-only[` (83 elsewhere), after a rule (86) | read: the values so far become the bracket's rules, the last one marked right to left | Rewrites with r from right to left; in a `by-dsimp` bracket: 99 (not ported). | `← r` |
| `-' NAME` | `( r1 ... rn -- )` | parsing: NAME as `'` reads it; only right inside `by-simp-only[`, `by-simp[`, a `by-simpa` bracket, `by-dsimp[`, `by-dsimp-only[`, `by-simp-all[` or `by-simp-all-only[` (83 elsewhere) | read: the values so far become the bracket's rules, then an item of its own: NAME's rule taken out | Takes the rule NAME out of simp's set ([D.10](#d10-by-simp-only--simp-only)); a rule the set does not hold: nothing (Lean's warning); a hypothesis before `'*`, NAME with `<-`, a simproc: 99. | `-NAME` |
| `'*` | `( r1 ... rn -- )` | ordinary; only right inside a simp-family bracket: `by-simp-only[`, `by-simp[`, `by-simpa`'s, `by-dsimp`'s or `by-simp-all`'s (83 elsewhere) | read: the values so far become the bracket's rules, then an item of its own | Adds every hypothesis that is a proposition, after the other items, less those `-'` takes out ([D.10](#d10-by-simp-only--simp-only)). In a `by-dsimp` or `by-simp-all` bracket, whose Lean syntax has no `*`: 515, before any item is applied ([D.17](#d17-by-dsimp-by-dsimp--by-dsimp-only-), [D.18](#d18-by-simp-all-by-simp-all--by-simp-all-only-)). | `*` |
| `by-rwa[` | `( -- )` | ordinary; opens a rule block that `]` closes | read: as `by-rw[`. Run: rewrites with each rule, then `rfl` (reducible) or else `assumption` | Rewrites, then closes the goal; neither closes it: 381; `rfl` failing on a goal that is no `=` (a `≤`, a negation) falls to the hypothesis, as Lean's. With `at[ h ]`, rewrites h and closes the goal with it (456 when its type differs). | `rwa [` |
| `by-simp` | `( -- )` | ordinary | read: a step. Run: simplifies the main goal's target, or the hypotheses of a trailing `at[ ]`, with Lean's default simp set (format 4.1's data; see [D.12](#d12-by-simp-simp-with-the-default-set)) | Closes the goal when it becomes `True`; nothing changed: 500; a simproc not ported yet that could fire, a lemma the export lacks, a side condition the discharger cannot finish yet, a definition to unfold: 99; data with two simp records of one root key and rank, or a gap in its ranks: 504 (exit 4). | `simp` |
| `by-simp[` | `( -- )` | ordinary; opens a rule block that `]` closes | read: a block step. Run: as `by-simp`, with the bracket's rules added to the default set (each after the lemmas it holds under the same key), and a trailing `at[ ]` ([D.12](#d12-by-simp-simp-with-the-default-set)) | The rules and items as `by-simp-only[`'s (501, 502, 503, 506, 516; helper theorems `THM._simp_1_k`; a library definition's equations and name to unfold, [D.12](#d12-by-simp-simp-with-the-default-set)); a simproc: 99; otherwise as `by-simp`. | `simp [` |
| `by-simp-only[` | `( -- )` | ordinary; opens a rule block that `]` closes | read: a block step. Run: simplifies the main goal's target, or the hypotheses of a trailing `at[ ]` (`at[ * ]`: every hypothesis nothing depends on, and the target), with the rules, `eq_self` and `iff_self` (see [D.10](#d10-by-simp-only--simp-only)) | Rewrites the goal with the equations given (and those `↔`, `¬`, `≠`, `∧` and `∀` hypotheses give) until none applies; closes it when it becomes `True` (or a hypothesis `False`); nothing changed: 500; a variable that is no proposition: 501; `<-` on a rule to `True`: 502, to `False` (a `¬` or `≠`): 503; a library rule equivalent to `x = x`: 506; a library theorem that is no plain equation, or with `<-`, made into helper theorems `THM._simp_1_k`, each with a verdict line of its own; a library definition: its equations and its name to unfold (`simp only [f]`, [D.12](#d12-by-simp-simp-with-the-default-set)), with `<-`: 516; `-' NAME` and `'*` items; a definition of the text: 93; a case not ported yet: 99. | `simp only [` |
| `by-simp-rw[` | `( -- )` | ordinary; opens a rule block that `]` closes; takes `<-` and `at[ ]`, not simp's `-' NAME` and `'*` (83) | read: a block step. Run: on the main goal alone, `by-simp-only[ ]` with no rule at the location (no error when unchanged), then `by-simp-only[ ' r ]` with each rule in turn ([D.16](#d16-by-simp-rw-)) | Rewrites with each rule in order, also under binders; a rule that changes nothing: 500; the goal closed before a rule: 90; otherwise as `by-simp-only[` (99). | `simp_rw [` |
| `by-dsimp` | `( -- )` | ordinary; a trailing `at[ ]` may follow | read: a step. Run: the main goal's target, or the hypotheses of a trailing `at[ ]`, simplified by definitional steps alone with the default set's `rfl` lemmas and dsimprocs; each new type put in place by definition, no proof ([D.17](#d17-by-dsimp-by-dsimp--by-dsimp-only-)) | Closes the goal at a hypothesis that becomes `False`, a target that becomes `True`, or an `=` whose sides are definitionally equal at reducible transparency; nothing changed: 514; a lemma the export lacks that could match, a `let`, a class projection, a recursor to reduce: 99. | `dsimp` |
| `by-dsimp[` | `( -- )` | ordinary; opens a rule block that `]` closes; a trailing `at[ ]` may follow | read: a block step. Run: as `by-dsimp`, with the bracket's rules added: an `rfl` theorem, or a definition to unfold alone (no equation lemma) ([D.17](#d17-by-dsimp-by-dsimp--by-dsimp-only-)) | As `by-dsimp`; a theorem whose proof is no `rfl` is not used (Lean's dsimp skips it). | `dsimp [` |
| `by-dsimp-only[` | `( -- )` | ordinary; opens a rule block that `]` closes; a trailing `at[ ]` may follow | read: a block step. Run: as `by-dsimp[`, with the rules alone ([D.17](#d17-by-dsimp-by-dsimp--by-dsimp-only-)) | As `by-dsimp`, with Lean's own reductions (beta, a structure projection of a constructor, a `match` on a constructor) and the rules, after any step (an earlier `by-unfold` or `by-split` leaves none of its own settings behind). | `dsimp only [` |
| `by-simpa` | `( -- )` | ordinary | read: a step. Run: the main goal's target simplified with the default set (no error when unchanged), then a hypothesis named `this` simplified, then the goal closed by a hypothesis whose type matches ([D.15](#d15-by-simpa-by-simpa--by-simpa-only--and-their-using-forms)) | Closes the goal as Lean's `simpa`; the target simplified to `True` closes it alone; no hypothesis fits: 381; otherwise as `by-simp` (99, 504). | `simpa` |
| `by-simpa[` | `( -- )` | ordinary; opens a rule block that `]` closes; no `at[ ]` | read: a block step. Run: as `by-simpa`, the rules added to the default set | The rules and items as `by-simp[`'s; otherwise as `by-simpa`. | `simpa [` |
| `by-simpa-only[` | `( -- )` | ordinary; opens a rule block that `]` closes; no `at[ ]` | read: a block step. Run: as `by-simpa` with `by-simp-only[`'s set (the rules, `eq_self`, `iff_self`) | The rules and items as `by-simp-only[`'s; otherwise as `by-simpa`. | `simpa only [` |
| `by-simpa-using` | `( e -- )` | ordinary | read: a step holding e. Run: the target simplified as `by-simpa`'s; unless that closes it, e elaborated, noted as a hypothesis, simplified, and the goal closed by it when its type and the target agree at reducible transparency | Lean's `simpa using e`; the types differ: 517 with e, its type and the target; e holding the goal: 220; an `h` whose simplified type starts with an implicit `∀` (`True → ∀ {n}, p n`): 99 (`h : ∀ {n}, p n` itself is applied to a hole, as Lean). | `simpa using e` |
| `by-simpa-using[` | `( e -- )` | ordinary; opens a rule block that `]` closes; no `at[ ]` | read: a block step holding e, the rules after it. Run: as `by-simpa-using`, the rules added to the default set | As `by-simpa-using`, the rules as `by-simp[`'s. | `simpa [..] using e` |
| `by-simpa-only-using[` | `( e -- )` | ordinary; opens a rule block that `]` closes; no `at[ ]` | read: as `by-simpa-using[`. Run: as `by-simpa-using` with `by-simp-only[`'s set | As `by-simpa-using`, the rules as `by-simp-only[`'s. | `simpa only [..] using e` |
| `by-simp-all` | `( -- )` | ordinary; no `at[ ]` | read: a step. Run: on the main goal, every proposition hypothesis a rule; each hypothesis nothing depends on simplified in turn with the others (its own rule left out), then the target, round after round until nothing changes; changed hypotheses put back in their order, one that became `True` removed ([D.18](#d18-by-simp-all-by-simp-all--by-simp-all-only-)) | Closes the goal at a hypothesis that becomes `False` or a target that becomes `True`; nothing changed: 509; a binder over a proof or an arrow between two propositions (Lean's contextual rules): 99; otherwise as `by-simp` (99). | `simp_all` |
| `by-simp-all[` | `( -- )` | ordinary; opens a rule block that `]` closes; no `at[ ]` | read: a block step. Run: as `by-simp-all`, the rules added to the default set | The rules and items as `by-simp[`'s, but `-' h` takes a hypothesis out without `'*`, and `'*` is Lean's parse error 515; otherwise as `by-simp-all`. | `simp_all [` |
| `by-simp-all-only[` | `( -- )` | ordinary; opens a rule block that `]` closes; no `at[ ]` | read: a block step. Run: as `by-simp-all` with `by-simp-only[`'s set (the rules, `eq_self`, `iff_self`) and the hypotheses | As `by-simp-all[`. | `simp_all only [` |
| `generalizing[ HYP-NAME ... ]` | `( -- )` | parsing: names up to `]`, over lines (458 as for `at[`); right after `by-induction`, or right after `by-induction-with` before its first alternative (650 elsewhere, or after a second list) | read: the names become the step's list | The induction generalizes the hypotheses named too: each is taken out before the induction and given back by its own name in each case, so an induction hypothesis holds for every value of it. Errors (Lean's): 648 a variable the target's type names ("Variable `α` cannot be generalized because the induction target depends on it"), 649 one generalized anyway or named twice ("Unnecessary `generalizing` argument: Variable `h` is generalized automatically"), 455 an unknown name; `_`, `*` or another LeanForth word among the names 651, none 460. Example: `n by-induction-with generalizing[ m ] \| zero => ... by-end` (`tests/front/tactics/prover-a/gen.lf`). | `induction n generalizing m with` |
| `at[ HYP-NAME ... ]` | `( -- )` | parsing: names up to `]`, over lines (458 at `at[` when a LeanForth word other than `_` and `*`, or the text's end, comes first); right after `by-rw[ ]`, `by-rewrite[ ]`, `by-rwa[ ]`, `by-change`, `by-symm`, `by-delta`, `by-simp-only[ ]`, `by-simp`, `by-simp[ ]`, `by-simp-rw[ ]`, `by-dsimp`, `by-dsimp[ ]`, `by-dsimp-only[ ]` (453 elsewhere) | read: the names (and `\|-` or `⊢` for the goal, or `*` alone) become the step's location | Runs the tactic at each hypothesis named, then at the goal when named (455 unknown name, reported at the tactic's word; `*`: 99, except the simp and dsimp words' `at[ * ]` (D.10, D.12, D.17); no name, `_`, `*` among names: 454). | `at h ⊢` |
| `by-intro[ HYP-NAME ... ]` | `( -- )` | parsing: names up to `]`, over lines (458 at `by-intro[` when a LeanForth word other than `_` and `*`, or the text's end, comes first), `_` an inaccessible one, none allowed | read: a step; each name a hypothesis word. Run: `by-intro:`'s step for each name in turn; none: one inaccessible | Introduces the goal's first binders as the names; too many: 94; `rfl`: 99; `*`: 84. | `intro a b c` |
| `by-revert[ HYP-NAME ... ]` | `( -- )` | parsing: names of hypotheses up to `]`, over lines (458 at `by-revert[` when a LeanForth word other than `_` and `*`, or the text's end, comes first; 459 for `_` or `*`; 460 for none) | read: a step. Run: the main goal's locals so named reverted at once, with those depending on them | Puts the hypotheses back into the goal in the context's order; unknown name: 455 (at `by-revert[`; Lean reports it at the name); a constant: 99. | `revert h k` |
| `by-clear[ HYP-NAME ... ]` | `( -- )` | as `by-revert[` | read: a step. Run: each named local cleared from the main goal, newest first | Removes the hypotheses; 440, 441, 442 as `by-clear`; names as `by-revert[`. | `clear h k` |
| `by-rename-i[ HYP-NAME ... ]` | `( -- )` | as `by-intro[`, one name at least (460) | read: a step; each name a hypothesis word. Run: renameInaccessibles of the main goal | Names the newest inaccessible hypotheses; too many names: 211. | `rename_i x y` |
| `by-rename: HYP-NAME` | `( T -- )` (top: T) | parsing: one name after it, on its line | read: a step holding T; HYP-NAME a hypothesis word. Run: the newest hypothesis whose type is definitionally T (T's holes filled by the search, which is then undone) renamed HYP-NAME in a new main goal (see [D.11](#d11-by-funext-by-ext-by-infer-instance-by-rename-by-generalize-by-skip-by-done-by-iterate)) | Renames a hypothesis found by its type; none: 482; `_`: 99. | `rename T => HYP-NAME` |
| `by-funext` | `( -- )` | ordinary | read: a step. Run: `apply funext`, then a hidden variable introduced, again until `apply funext` fails (that pass undone) | Turns a goal `f = g` between functions into `f x = g x`; on a goal that is no equation of functions nothing changes; a function of two arguments: 93 (not supported yet). | `funext` |
| `by-funext[ NAME ... ]` | `( -- )` | parsing: names up to `]` as `by-intro[`, one at least (460) | read: a step; each name a hypothesis word (`_` a hidden one). Run: for each name, `apply funext`, then the name introduced | The same with the variables named; a goal that is no equation of functions: 380. | `funext x y` |
| `by-ext` | `( -- )` | ordinary | read: a step. Run: Lean's `ext`: the main goal's equation extended by the `@[ext]` theorem of its type (the highest priority first, the theorem's conclusion matched first), every binder of each new goal introduced with a hidden name, again on each new goal to depth 100 | Turns `f = g` between functions into `f x = g x`, `p = q` between pairs into `p.1 = q.1` and `p.2 = q.2`, `p = q` between propositions into `p ↔ q`, and so on to the bottom; below the first level a goal no theorem extends stays as it is. Errors: 670 a goal that is no equation (Lean's "This extensionality tactic only applies to equalities, not"), 671 no theorem for the type ("No applicable extensionality theorem found for type", with Lean's note); elaboration data older than format 4.2 (no `ext` records): 93. Needs format-4.2 data. | `ext` |
| `by-ext[ NAME ... ]` | `( -- )` | parsing: names up to `]` as `by-intro[` | read: a step; each name a hypothesis word (`_` a hidden one). Run: as `by-ext`, the names introduced in turn where the goal is a pi, the binders after the last name with hidden names | The same with the variables named: `by-ext[ x ]` on `f = g` between functions into pairs leaves `(f x).1 = (g x).1` and `(f x).2 = (g x).2` with `x` named. A name left over is ignored (Lean's linter only warns). The name `rfl` where it would be introduced: 99 (in Lean the pattern `rfl` substitutes; not supported yet). | `ext x y` |
| `by-split` | `( -- )` | ordinary; `at[ h ]` or `at[ ⊢ ]` after it | read: a step. Run: Lean's `split` on an if-then-else: the target's first `ite` or `dite` (the explicit arguments, left to right, the innermost of a condition first) split by cases into goals `isTrue` (`h✝ : c`) and `isFalse` (`h✝ : ¬c`), each target simplified with `h✝` (Lean's `simpIfTarget`: `if c then t else e` becomes `t` or `e`); `at[ h ]` the same in `h`'s type, `h` simplified in each goal | Turns `(if p then a else b) = 1` into `a = 1` with `p` and `b = 1` with `¬p`. Errors: 672 no if-then-else in the target, or neither target changes (Lean's "Could not split an `if` or `match` expression in the goal", with mkCasesHint for a conjunction or pair and the trace hint); 673 none in `h`'s type ("... in the type `T` of `h`"). Not supported yet (99): a `match` (Lean's `splitMatch`), `at[ * ]`, several locations, the cases hint of a structure with fields (`p ↔ p`), an if-then-else applied to more arguments (`(if p then f else g) x`), and any other step the Meta layer does not port. A later `by-dsimp` is Lean's: split's own simp run leaves no setting behind. | `split`, `split at h` |
| `by-infer-instance` | `( -- )` | ordinary | read: a step. Run: `by-exact` of `inferInstance`, its instance found by instance search | Closes a goal that is a class (`Decidable (a = b)`, `Subsingleton (Decidable p)`); none found: 125; the goal no class: 110; a search that meets an instance the export left out: 119 (not supported yet). The context's local instances of the class (a parameter or hypothesis of class type) are tried first, the newest first, as Lean. | `infer_instance` |
| `by-generalize: NAME` | `( e -- )` (top: e) | parsing: one name after it, on its line; a trailing `at[ h ... ]` may follow | read: a step holding e; NAME a hypothesis word. Run: e's occurrences in the goal, and in the hypotheses of `at[ ]` (taken out and put back), replaced by a new variable NAME | Abstracts e into a variable; `at[ * ]` (prover batch A): every hypothesis that holds e (Lean's getLocalHyps, `32 by-generalize: x at[ * ]`, `tests/front/tactics/prover-a/more.lf`); a result that is not type correct or `_`: 99 (not supported yet). | `generalize e = NAME`, `... at h`, `... at *` |
| `by-generalize-eq: HYP-NAME NAME` | `( e -- )` (top: e) | parsing: two names after it, on its line; a trailing `at[ h ... ]` may follow | read: as `by-generalize:`, HYP-NAME a hypothesis word too. Run: as `by-generalize:`, then HYP-NAME : e = NAME | The same, keeping the equation; errors as `by-generalize:`. | `generalize HYP-NAME : e = NAME` |
| `by-skip` | `( -- )` | ordinary | read: a step. Run: nothing | Does nothing, with goals or none. | `skip` |
| `by-done` | `( -- )` | ordinary | read: a step. Run: no goal may be left | Checks the proof is finished at that point; goals left: 89 at `by-done` (inside `by-try` taken back). | `done` |
| `by-iterate` | `( n -- )` (n a numeral) | ordinary; opens a block that `by-end` closes; names given inside it stay | read: a block step holding n. Run: the block's tactics n times over, each pass on the goals of its moment, no focus and no save (0: none at all) | Repeats a tactic block an exact number of times; a pass's error is that step's (90 no goal, 383, ...); n no numeral: 99; open blocks weighing more than 240 (an iterate its count and 2, the proof's `by` 4: a count up to 234 alone; [D.2](#d2-by-by-end-and-the-block-words)): 99, as Lean's recursion depth runs out at 252; names inside are resolved when the text is read, so `0 by-iterate ' nonexistent by-exact by-end` is error 1 where Lean accepts it. | `iterate n tacs` |
| `by-calc[ T1 e1 T2 e2 .. ]` | `( -- )` | parsing: a list of terms up to `]`, in pairs (a relation, then its proof) | read: a step holding the terms. Run: each relation elaborated as a type (a later one's first `_` given the type of the right side before it), its left side defeq the right side before it, its proof against it, the chain joined by `Trans.trans` with the instance found for each pair of relations; the main goal closed by the chain, or, when the goal is `x ~ y` and the chain `x ~ b`, by the chain and a new goal `b ~ y` tagged `calc.step`; `?_` proofs are new goals, which with `calc.step` last go in front of the other goals, as Lean's `pushGoals` puts them (see [D.13](#d13-by-calc-by-with-reducible-and-its-siblings)) | Proves a relation by a chain of steps; 512 no relation, 513 a left side not the right side before it, 510 no `Trans` instance; a chain that is not the goal and cannot be extended: 131 (Lean then reports `throwCalcFailure`'s sides, not ported); an odd count or a later step `_` alone: 99; an empty list 460. | `calc T1 := e1` `T2 := e2` .. |
| `by-with-reducible` | `( -- )` | ordinary; opens a block that `by-end` closes; names given inside it stay | read: a block step. Run: the block's tactics on the goals as they are, no focus and no save, each at reducible transparency (their elaboration and isDefEq too), the transparency before it back however a step ends | Runs tactics unfolding only reducible definitions; the errors are the tactics'; nesting past 118 (2 units of the 240 each; Lean's limit 167): 99. | `with_reducible tacs` |
| `by-with-reducible-and-instances` | `( -- )` | as `by-with-reducible` | as `by-with-reducible`, at instances transparency | As `by-with-reducible`, instances unfolding too; an elaboration that needs an instance unfolded there: 139 (not supported yet). | `with_reducible_and_instances tacs` |
| `by-with-unfolding-all` | `( -- )` | as `by-with-reducible` | as `by-with-reducible`, at all transparency | As `by-with-reducible`, every definition unfolding. | `with_unfolding_all tacs` |
| `by-refine` | `( t -- )` (top: t) | ordinary | read: a step holding t. Run: elaborates t against the goal, assigns it, its `?_` and `?: NAME` new goals in its place, tagged as Lean's | Closes the goal with t up to its holes; a `_` left open: 461 (99 as an argument); an implicit argument left: 95; a mismatch: 96; a NAME taken: 139. | `refine t` |
| `_` | `( -- t )` | ordinary (kernel form: 52) | read: a hole node | A hole unification fills (or a goal where the tactic allows one: `by-specialize`). | `_` |
| `?_` | `( -- t )` | ordinary (kernel form: 52) | read: a synthetic hole node | A new goal of `by-refine`; elsewhere left open (461 in `by-exact`). | `?_` |
| `?: NAME` | `( -- t )` | parsing: one name after it on its line (2 when none); `_` gives `?_` | read: a synthetic hole node with NAME | A new goal tagged NAME; a NAME any metavariable has, an assigned or closed goal's too: 139. | `?NAME` |
| `<<` .. `>>`, `⟨` .. `⟩` | `( -- )`, then `( v1 .. vn -- t )` | ordinary; `<<` opens a list (a frame: its words take only its items) that `>>` closes, over lines | read: a node of the items | The anonymous constructor: the expected type's one constructor applied to the items, the rest nested; errors 462-467, 132, 83, 458. | `⟨a, b⟩` |
| `by-exists[` | `( -- )` | ordinary; opens a term block that `]` closes, one term at least (460) | read: a step whose terms are the values up to `]`. Run: refine with `<< e1 .. en ?_ >>`, then `by-trivial` tried | Gives the witnesses; the goal trivial cannot close stays. | `exists e1, .., en` |
| `by-obtain[` `by-rcases[` | `( e -- )` | ordinary; reads one pattern up to `]` itself (472-474, 458, 72) | read: a step whose value is e and whose pattern items follow, postfix. Run: e generalized unless a hypothesis, then split as the pattern says (470, 471; 99 for indexed families); `rfl` substitutes (slice E2a) | Takes e apart and names its pieces ([D.8](#d8-by-obtain-by-rcases-case-patterns)). | `obtain pat := e`, `rcases e with pat` |
| `by-rintro[` | `( -- )` | ordinary; reads one pattern or more up to `]` itself (472, 473, 481, 458, 72) | read: a step whose pattern items follow, postfix. Run: each pattern introduces the goal's next binder, then splits it as by-rcases[ does | Introduces and takes apart ([D.9](#d9-by-subst-by-subst-by-subst-vars-rfl-by-rintro-substitution)). | `rintro p1 .. pn` |
| `by-subst` | `( h -- )` | ordinary | read: a step whose value is h. Run: Lean's subst (475-479; 99 for a let) | Replaces a variable by what an equation says ([D.9](#d9-by-subst-by-subst-by-subst-vars-rfl-by-rintro-substitution)). | `subst h` |
| `by-subst[` | `( -- )` | ordinary; names up to `]` (455) | read: a step of hypothesis names. Run: by-subst of each in turn | The same, several at once. | `subst h1 h2` |
| `by-subst-vars` | `( -- )` | ordinary | Run: subst of every local in turn until none goes | Every equation with a variable side used. | `subst_vars` |
| `by-exacts[` | `( -- )` | ordinary; opens a term block that `]` closes (no `<-`) | read: a step whose terms are the values up to `]`. Run: `by-exact` of each, then no goal may be left | Closes the goals one term each; a mismatch: 96; a goal left: 89. | `exacts [` (Batteries) |
| `by-cases: HYP-NAME` | `( p -- )` (top: p) | parsing: one name after it, on its line | read: a step holding p; HYP-NAME a hypothesis word. Run: assigns the main goal `dite p` of two new goals, `pos` (HYP-NAME : p) and `neg` (HYP-NAME : ¬p), which take its place | Splits on whether p holds; p's `Decidable` instance by a search under `open Classical`, as Lean's: `Classical.propDecidable`, priority low, a candidate of the goal and of every subgoal after the instances of higher priority (with it the report's axioms are `propext`, `Classical.choice`, `Quot.sound`, which `--strict-axioms` accepts); p no proposition or `_`: 99; an instance whose subgoal is a function type (`p → q`): 93. | `by_cases HYP-NAME : p` |
| `by-contra: HYP-NAME` | `( -- )` | parsing: one name after it, on its line | read: a step whose pattern is HYP-NAME; HYP-NAME a hypothesis word or one of the leaf patterns (`_` hidden, `-` cleared, `rfl` substituted). Run: `by-contra-core`, then `by-rintro[`'s walk on the same step | Proves the goal p from HYP-NAME : ¬p and the goal `False` (for p = ¬q, HYP-NAME : q); `rfl` substitutes the equation (478 when it is none, Lean's). | `by_contra HYP-NAME` (Batteries) |
| `by-contra[` | `( -- )` | ordinary; reads one pattern up to `]` itself (472-474, 458, 72) | read: a step whose pattern items follow, postfix, a sequence node last. Run: `by-contra-core`, then `by-rintro[`'s walk on the same step | The same, the negation taken apart by the pattern (tuples, alternatives, `_`, `-`, `rfl`). | `by_contra PATTERN` (Batteries) |
| `by-contra` | `( -- )` | ordinary; `this` a hypothesis word | read: a step. Run: as `by-contra: this` | The same, the hypothesis named `this`. | `by_contra` (Batteries) |
| `by-contra-core` | `( -- )` | ordinary | read: a step. Run: the goal ¬q becomes q → False, else p becomes ¬p → False (`Decidable.byContradiction`, else `Classical.byContradiction`) | The first half of `by-contra:`; p no proposition: 99. | `by_contra_core` (Batteries) |
| `by-symm` | `( -- )` | ordinary | read: a step. Run: assigns the main goal the relation's `@[symm]` lemma applied to a new goal, which takes its place | Turns a = b into b = a (also `↔`, `≠`, `HEq`, `∧`, `∨`); no relation of two arguments: 451; another relation: 99. | `symm` |
| `by-and-intros` | `( -- )` | ordinary | read: a step. Run: every goal that is an `∧`, and each part in turn, assigned `And.intro` of two new goals tagged `refine_1` and `refine_2` | Splits every `∧` goal into its parts; no error of its own. | `and_intros` |
| `by-next HYP-NAME ... =>` | `( -- )` | parsing: as `by-case:` with no tag; closed by `by-end` | read: a `by-case:` step whose tag is `_`. Run: as `by-case: _` | Works on the main goal, its hidden hypotheses renamed; no goal: 90. | `next names =>` |
| `by-case: CASE-TAG HYP-NAME ...  =>` | `( -- )` | parsing: as `\|`; closed by `by-end` | read: a case block. Run: takes the goal of that tag (or whose tag ends or starts with it; `_`: the main goal), renames its hidden hypotheses with the names, newest first | Works on one case after `by-induction`; errors 210 (no such tag), 211 (too many names), 89 (goal left at `=>`), 90 (`_` with no goal). | `case tag names =>` |
| `by-decide` | `( -- )` | ordinary | read: a step. Run: assigns the main goal `of_decide_eq_true P I h` after `Decidable.decide P I` reduced to `true`, removes the goal | Proves a closed decidable statement (`2 + 2 = 4`, `10 < 20`, `¬`, `∧`, `∨`, Bool equality) by evaluation; false: error 250; a free variable in the goal: 251; a metavariable: 252; evaluation stuck: 253; no `Decidable` instance: 122; an exponent above 256, or a `let` in a goal with a free variable: 93 (not supported yet). | `decide` |
| `by-omega` | `( -- )` | ordinary | read: a step. Run: the main goal closed by `assumption` (reducible and instances transparency), else made `False` (an introduced negation), refuted from the hypotheses, and assigned `THM._proof_1_k h1 .. hn`, a helper theorem that holds omega's proof, removes the goal | Proves linear arithmetic over `Nat` and `Int`: `+`, `-`, `*` by a numeral, `/` and `%` by a numeral, `<` `≤` `=` `≠` `∣`, `¬` `∧` `∨` `↔`, `min`, `max`, if-then-else, `Fin` values and `Nat` casts, from the hypotheses and the negated goal (`a b < explicit: h  a 2 + b 1 + ≤ := by by-omega`, `tests/front/tactics/omega/cases.lf`). No hypothesis omega can read: error 660 (Lean's "omega could not prove the goal: No usable constraints found ..."); a failure with constraints left (Lean prints a possible counterexample), an equality whose every coefficient is 2 or more (Lean's balanced mod), or omega's options: 99 (not supported yet). Over universe parameters the helper's are renamed u_1, u_2 ... in the order Lean's closure meets them. | `omega` |
| `by-native-decide` | `( -- )` | ordinary; always refused, not supported (error 254, exit 2): it rests on `Lean.ofReduceBool` | read: a step. Run: error 254 | Never proves anything: Lean's `native_decide` trusts the compiler through an axiom LeanForth does not accept. | `native_decide` |
| `by-try`, `by-first`, `<;>`, `by-all-goals`, `by-any-goals`, `by-repeat` | | combinators; implemented (TACTIC_BLOCKS.md, slices 2 and 3; see "Tactic blocks" above), the spellings the owner's | n/a | n/a | `try`, `first`, `<;>`, `all_goals`, `any_goals`, `repeat` |
| `**` `by-alt: CASE-TAG HYP-NAME ... =>` | | an open question of the design: spelling alternatives without `\|` | n/a | n/a | `\| tag names =>` |
| `**` `by-refine`, `by-subst` and others | | named in FE2 §3/FE5 as later tactics; no spelling is fixed (plan row TB2 lists the batches) | n/a | n/a | `refine`, `subst`, ... |

Designs: [FE1G_TACTICS.md](../design/FE1G_TACTICS.md) (the first tactics,
§3.2 words, §7 FE1i hook), [FE1I_AUTOMATION.md](../design/FE1I_AUTOMATION.md)
(§4 `by-decide`, §5 `by-omega`, stack table at line 266),
[S2_INTERFACE.md](../design/S2_INTERFACE.md) §4, §5 and appendix G
(induction and rewriting; it overrides FE1G where they differ).

### D.2 `by`, `by-end` and the block words

`by` must follow `:=` directly (`lfn-by-here?`, `src/front/reader.fs:177`: no
value, no binder opened since, not already seen; error 69 elsewhere) and, in
natural form, opens the first block, the proof (`lft-w-by`,
`tactic-syntax.fs:300`). At `end NAME` every block must be closed (82), and
no value may be left (86). `by-induction-with` opens a block of alternatives;
`by-end` closes it. Blocks nest, as deep as Lean's recursion depth allows
(maxRecDepth, 512 levels): each open block weighs its share, in units of
two levels (the proof's `by` 4, a `by-have-by:` body 8, `n by-iterate` n + 2,
`by-repeat` 5, `by-first`'s alternatives 0, any other block 4), and the
block whose open would make the open blocks weigh more than 240 is not
supported yet (99, exit 2, never accepted). Each share is at least what one
level of the block costs pinned Lean 4.35.0 in its costliest one-line
spelling, so LeanForth stops at or before the depth where Lean fails with
"maximum recursion depth has been reached", a little before it as a rule:
59 nested `by-try` (Lean 72 `try (...)`), 29 nested `by-have-by:` (Lean 32),
27 `by-try` around `126 by-iterate` (Lean 35); the table of measures is in
`tests/front/tactics/rec-depth/test.fs`, the twins beside it.
Mistakes in a shape each stop at their word
with a code, listed in the
[programming reference](../programming/LEANFORTH_WORDS.md#errors). A tactic
word outside a tactic proof is 81. An empty proof is read; it stops when run
with Lean's "unsolved goals" (89) at `by`.

```text
\ (illustration, not run; tests/front/05-unsolved.lf and s2w-rw-empty.lf are the checked cases)
theorem t   0 0 + 0 =   := by   end t
```

### D.3 `by-rfl`, `by-exact`, `by-intro:`, `by-sorry`

`by-rfl` is Lean's `rfl`: it closes `a = b` when both sides are
definitionally equal and builds `Eq.refl` (`src/front/tactics/rfl.fs`, on
the tactic library's `lf-goal-refl`). As in Lean, the goal may become an
equation only once a definition is unfolded: `a a = id`, Lean's
`id (a = a)`, is closed (`tests/front/s2-rfl-id.lf`). When the sides
differ, error 97 shows Lean's `apply_rfl` message, which unfolds only
reducible definitions first: for `a b = id` its sides are `Prop` and
`a = b`, the two arguments of `id` (`tests/front/s2w-rfl-id.lf`). `by-exact` takes a term from the
stack and closes the goal with it (`src/front/tactics/exact.fs`, on
`lf-close-main-goal-using`); a type mismatch is
error 96. `by-intro: HYP-NAME` reads NAME, makes it a hypothesis word and, when
run, introduces the goal's first binder as a hypothesis named NAME, usable
until the block ends, of the binder's own kind (explicit, implicit or strict
implicit, as Lean's `intro` since plan row TB1); with no binder left it is
error 94. `by-sorry` closes
the goal with `sorryAx`; the declaration is then accepted but reported NOT
PROVED, with each open part listed (`lfr-sorry`, `tactic-run.fs:391`).

```text
\ tests/front/s1-rfl.lf: accepted, term equal to Lean's node for node
theorem t
  0 0 + 0 =
:= by
  by-rfl
end t
```

```text
\ tests/front/03-zero-add-exact.lf (accepted on all of Init, done check 2026-11-14-s1)
theorem zero_add_ex Nat explicit: n   0 n + n =   := by  n Nat.zero_add by-exact   end zero_add_ex
```

```text
\ tests/front/s1-rfl-wrong.lf (reformatted here): stops at by-rfl with Lean's message (exit 4)
theorem t   0 0 + 1 =   := by   by-rfl   end t
```

Lean: `rfl`; `exact Nat.zero_add n`; the wrong twin gives Lean's
"Tactic `rfl` failed: The left-hand side 0 + 0 is not definitionally equal to the right-hand side 1". `by-intro:` is defined (`src/front/tactics/intro.fs`)
and run end to end on `∀` and `→` statements since statement slice B
(`tests/front/tactics/binders/`, [Binders inside terms](#binders-inside-terms));
`tests/front/07-intro-exact.lf` shows its form:

```text
\ tests/front/07-intro-exact.lf (the words as written; its statement is replaced in the unit test)
by-intro: h
h by-exact
```

```text
\ tests/front/06-sorry.lf: by-sorry (read; end-to-end run uses stand-in statements, see the file)
theorem zero_add_sorry   Nat explicit: n   0 n + n =   := by   by-sorry   end zero_add_sorry
```

### D.4 `by-induction`, `by-induction-with`, `|`, `by-end`

`n by-induction-with` is Lean's `induction n with`: `n` must be a variable
of an inductive type; the eliminator is the data's (`Nat.recAux`) or
`T.rec`. When run it replaces the main goal by one goal per case and builds
the motive from the goal. Each `| CASE-TAG HYP-NAME ... =>` alternative takes its
case's goal and names its explicit fields (`| succ k ih =>`: the number `k`
and the hypothesis `ih : 0 + k = k`). The header is on one line: `|` reads
the tag and the names up to `=>` (`lft-header`, `tactic-syntax.fs:276`);
a header whose line ends before `=>` is error 84, and the tag and names must not
be LeanForth words. Blocks nest; an inner `ih` hides the outer one. Errors:
205 no inductive type, 206 a name of no case (`suc`), 207 a case not written,
208 too many names, 209 mutual or nested types, 213 a name written twice, 99 a
form not ported (a target that is no variable, hypotheses depending on it,
index targets). Plain `n by-induction` is defined too: it makes one goal per
case and leaves them open, so alone it ends in error 89
(`tests/front/s2w-induction-plain.lf`); its cases are meant for `by-case:`
(D.6), or use `by-induction-with`.

```text
\ tests/front/01-zero-add-rw.lf: accepted by the kernel with the S2 slice, term equal to Lean's
theorem zero_add''
  Nat explicit: n
  0 n + n =
:= by
  n by-induction-with
  | zero =>       by-rfl
  | succ k ih =>  by-rw[ ' Nat.add_succ ih ]
  by-end
end zero_add''
```

```text
\ tests/front/04-nested-ih.lf: an induction inside an alternative
theorem zero_add_nested
  Nat explicit: n  Nat explicit: m
  0 n + n =
:= by
  n by-induction-with
  | zero =>       by-rfl
  | succ k ih =>
    m by-induction-with
    | zero =>       by-rw[ ' Nat.add_succ ih ]
    | succ j ih =>  ih by-exact
    by-end
  by-end
end zero_add_nested
```

Lean: `induction n with | zero => rfl | succ k ih => rw [Nat.add_succ, ih]`.
Wrong twins: `tests/front/s2w-alt-name.lf` (`| suc k ih =>`, error 206),
`s2w-alt-missing.lf` (a case left out, 207), `s2w-alt-names.lf` (too many
names, 208), `s2w-alt-twice.lf` (213), `s2w-induction-plain.lf` (89).

### D.5 `by-rw[ ]`, `by-rewrite[ ]`

In plain words: each rule is an equation `a = b`; the tactic finds `a` in the
goal and writes `b` in its place, one rule after the other, then closes
the goal by `rfl` if the two sides have become the same. A worked example
is under [rewrite rule](#rewrite-rule): with the rule `Nat.add_succ`, the goal
`0 + (k + 1) = k + 1` becomes `succ (0 + k) = succ k`.

`by-rw[ r1 r2 ... ]` is Lean's `rw [r1, r2, ...]`: each rule is a
hypothesis (written by name) or a theorem written `' NAME`; its equation's
left side is abstracted wherever it occurs in the goal (`kabstract` at
reducible transparency), the motive is type-checked, and the goal becomes
the rewritten one; then `rfl` is tried at reducible transparency
(`trw-w-rw`, `src/front/tactics/rewrite.fs`, on the tactic library's
`lf-goal-rewrite`, `src/front/meta-tactic/rewrite.fs`).
`by-rewrite[ ... ]` is `rewrite` and does not try `rfl` (`trw-rules`). The rules
are the values built between `by-rw[` and `]`; each stays on the stack until
`]` takes them, in order. Every value between the brackets is a rule, so an
applied hypothesis is written with `$`: `ih k $` is Lean's `ih k`. No tactic
word may stand inside the brackets (error 82). Errors: 215 no occurrence of
the pattern, 216 motive not type correct, 217 dependent motive, 218 no
equation, 219 a metavariable pattern, 220 the occurs check, 99 a form not
ported (a definition as a rule, `Iff`, an instance binder; two or more
metavariables of the rule's own left open, whose order Lean takes from the
term). Side goals (prover batch B): a premise of the rule the rewrite
leaves open (`by-rw[ ' Nat.sub_add_cancel ]` on `n - m + m = n` leaves
`m ≤ n`) and a `?_` in the rule are new goals right after the rewritten
one, a proposition's made synthetic opaque, a later rule's before an
earlier one's (`by-rw[ ' Nat.sub_add_cancel ' Nat.sub_add_cancel ]` on
two such sums leaves the second sum's premise first), at a hypothesis
too; Lean's `rw [Nat.sub_add_cancel]` is the same
(tests/front/tactics/prover-b/rw-side.lf). An instance a
rule's term leaves open that none fills is Lean's own error, as for a
term anywhere: 125 "failed to synthesize instance of type class" with the
class below it, or 126 when the problem is stuck (`by-apply` and
`by-constructor` the same). Not yet (`**`, S2
merge B and later): `←`, `at h`, `using`, and `++` as a word (`generalizing` is `generalizing[ ]`, below).

```text
\ tests/front/ps-succ-add.lf (the owner's proof set; accepted, term pinned to Lean's)
theorem ps_succ_add
  Nat explicit: n  Nat explicit: m
  n Nat.succ m + n m + Nat.succ =
:= by
  m by-induction-with
  | zero =>       by-rfl
  | succ k ih =>  by-rw[ ' Nat.add_succ ih ' Nat.add_succ ]
  by-end
end ps_succ_add
```

The zero case is closed by `by-rfl`: `Nat.succ n + 0` unfolds to
`Nat.succ n` and `Nat.succ (n + 0)` to `Nat.succ n`. `by-rfl` also closes
`n + (m + 0) = n + m + 0` (`ps-mul-add.lf`): `Nat.add n (m + 0)` does not
unfold (its match is stuck on `m`), the other side does, and the two then
agree, as in Lean.

```text
\ tests/front/ps-length-append.lf (excerpt: rewriting with earlier theorems)
  | nil =>           by-rw[ ' List.nil_append ' List.length_nil ' ps_zero_add ]
  | cons x t ih =>   by-rw[ ' List.cons_append ' List.length_cons ' List.length_cons ih ' ps_succ_add ]
```

The other files of the owner's set are `ps-add-comm.lf` and `ps-mul-add.lf`.
Wrong twins: `s2w-rw-empty.lf` (`by-rw[ ]` leaves the goal: 89),
`s2w-rw-definition.lf` (a definition as a rule: its equation theorems, which S2's slice lacks and generating Nat.add's is not supported yet, 93), and `s2w-rw-unsolved.lf`,
`s2w-not-eq.lf`, `s2w-pattern.lf`, each refused with Lean's first message.

### D.6 `by-case:`

`by-case: CASE-TAG HYP-NAME ... =>` ... `by-end` is Lean's `case CASE-TAG
HYP-NAME ... =>` (`src/front/tactics/case.fs`). It picks one open goal by
its case tag. It looks for the tag itself first, then for a tag that ends
with it (`zero` finds `succ.zero`), then for one that starts with it
(`succ` finds `succ.zero`). The names rename the goal's hidden hypotheses
(shown `n✝`), newest first: the last name goes to the newest one. An older
hypothesis hidden by a newer one of the same name is renamed too. A newer
hidden hypothesis does not hide an older visible one. `_` skips a
hypothesis. Names that are all `_` change nothing, so they are never too
many. The block then works on that goal alone and must close it. The
other goals come back after `by-end`, in their order.

The tag must be a name. Lean's other tag forms are refused, not supported
yet (error 72, plan FE5): the tag `_`, a tag written `@tag`, and a second
tag (`case t1 | t2 =>`).

Errors: 210 "Case tag `suc` not found.", then Lean's note or hint ("There
are no cases to select.", "The only available case tag is `succ`." or
"Available tags:"; Lean's previews of each tag after the hint are not
printed); 211 "too many variable names provided"; 89 unsolved goals at the
block's `=>`.

```text
\ tests/front/01-zero-add.lf: accepted with the S2 slice, term equal to Lean's
theorem zero_add'
  Nat explicit: n
  0 n + n =
:= by
  n by-induction
  by-case: zero =>       by-rfl                           by-end
  by-case: succ k ih =>  ' Nat.succ ih congrArg by-exact  by-end
end zero_add'
```

More cases are in `tests/front/s2-case.lf` (cases in another order, a tag
found by its end or its start, the exact tag before a tag that ends with
it, a hidden older `k`, `_`, the other goals in their order). Wrong twins:
`s2w-case-tag.lf`, `s2w-case-tags.lf`, `s2w-case-none.lf`,
`s2w-case-suffix.lf` (210), `s2w-case-names.lf` and `s2w-case-newer.lf`
(211), `s2w-case-unsolved.lf` and `s2w-case-shadow.lf` (89),
`s2w-case-under.lf` (97: three `_` are not too many, then `rfl` fails),
each refused with Lean's first message.

### D.7 `by-decide`, `by-native-decide`

`by-decide` is Lean's `decide` (`src/front/tactics/decide.fs`, plan row
S3, slice S3a). It proves a statement that mentions no variable by
working it out. Lean keeps, for each decidable statement P, an instance I
that says how to compute whether P holds: `Decidable.decide P I` is a
`Bool`. `by-decide` finds that instance and reduces `decide P I`, the way
the kernel will, with the numbers computed as numbers (the front end's
`reduceNat?`, which shares the kernel's table of fourteen operations on
natural numbers). When the result is `true`, the goal is closed by
`of_decide_eq_true P I (id (decide P I = true) (Eq.refl true))`, the term
Lean builds; the kernel then repeats the whole computation, so nothing the
tactic did is trusted.

The statement must be closed. A hypothesis in the context is allowed, but
the goal may not use one: a free variable is error 251, with Lean's hint
about `+revert` (which LeanForth does not have); `n + 0 = n` is true but
needs `omega` or `simp`, not `decide`. A false statement is error 250,
"Tactic `decide` proved that the proposition ... is false". A statement
whose instance cannot be computed (one defined through `Classical.choice`)
is 253, "failed to reduce" (Lean's further explanation, the unfolded
instances and the hint, is plan S3b). A proposition with no `Decidable`
instance (`Nonempty Nat`) is 122, "failed to synthesize". `2 ^ 300`
answers not supported yet (93): Lean prints a warning and works out the
power another way, plan S3b. A goal with a metavariable is 252, before
251 when it has both; no text reaches it before FE2's holes. A goal with
a free variable that also holds a `let` (or `have`) expression or a
let-bound hypothesis answers not supported yet (93), never 251: Lean
first removes or substitutes those (`zetaReduce`), which LeanForth does
not do yet (plan S3b; since review s3a-decide B2 a `let` expression is
caught too, where before only a let-bound hypothesis was). No LeanForth
text reaches this yet (`let:` gives errors 51 and 52); a goal built from
a library constant's type can.

| Form | Example |
| --- | --- |
| mathematics | $\gcd(1071, 462) = 21$; $\neg(2 + 2 = 5)$ |
| LeanForth | `1071 462 Nat.gcd 21 =`, `2 2 + 5 = Not`, each with `by-decide` as its proof and checked by LeanForth's kernel |
| Lean | `theorem dc_gcd : Nat.gcd 1071 462 = 21 := by decide` |

```text
\ tests/front/tactics/decide/dc-arith.lf: accepted, term equal to Lean's
theorem dc_gcd
  1071 462 Nat.gcd 21 =
:= by
  by-decide
end dc_gcd
```

```text
\ tests/front/tactics/decide/dc-logic.lf: accepted, term equal to Lean's
theorem dc_and
  7 8 = Not 2 2 ≤ And
:= by
  by-decide
end dc_and
```

`*` on numerals and the symbol words `-` `/` `%` `^` `<` `>` `≥` `≠` `¬`
`∧` `∨` `↔` work as in Lean (plan S3a-ops: the instance search unfolds
reducible definitions in its keys, as Lean's does; the words build Lean's
macros; owner, 2026-11-20). The talk's theorems, in three forms:

| Form | Example |
| --- | --- |
| mathematics | $2^{32} + 1 = 641 \cdot 6700417$ (Euler: Fermat's $F_5$ is composite); $20 > 10 \land 10 \ge 10 \land 3 \ne 4$ |
| LeanForth | `2 32 ^ 1 + 641 6700417 * =`; `20 10 > 10 10 ≥ 3 4 ≠ ∧ ∧`, typed `20 10 > 10 10 >= 3 4 Ne /\ /\`; each with `by-decide` as its proof and checked by LeanForth's kernel |
| Lean | `theorem sy_euler : 2 ^ 32 + 1 = 641 * 6700417 := by decide`; `theorem sy_compare : 20 > 10 ∧ 10 ≥ 10 ∧ 3 ≠ 4 := by decide` |

```text
\ tests/front/tactics/decide/dc-symbols.lf: accepted on decide's slice of
\ Init and on all of Init, its term node for node pinned Lean's (check.py)
theorem sy_compare
  20 10 >  10 10 ≥  3 4 ≠  ∧ ∧
:= by
  by-decide
end sy_compare

\ tests/front/tactics/decide/dc-symbols-init.lf: its ^ needs all of Init
\ (check.py --init, make reference-decide-init)
theorem sy_euler
  2 32 ^ 1 +  641 6700417 * =
:= by
  by-decide
end sy_euler
```

```text
\ tests/front/tactics/decide/dc-ascii.lf: the same theorem typed in ASCII,
\ its term node for node sy_compare's
theorem as_compare
  20 10 >  10 10 >=  3 4 Ne  /\ /\
:= by
  by-decide
end as_compare
```

Each of these is checked by LeanForth's kernel: `by-decide` builds the
proof term, and only the kernel's check accepts it. A user runs the talk's
theorems with `bin/leanforth check --snapshot INIT.lfsnap --elab-data
INIT.elab.ndjson tests/front/tactics/decide/dc-symbols.lf` (an Init
snapshot and its elaboration data, [COMMAND_LINE.md](COMMAND_LINE.md)), and
the same with `dc-symbols-init.lf`: each of their 9 and 5 theorems prints
"accepted", axioms none.

More: `dc-arith.lf` and `dc-logic.lf` (`2 + 2 = 4`, `10 < 20`, `3 ≤ 3`,
`Nat.mul 12345 6789 = 83810205`, `100 % 7 = 2`, `¬`, `∨`, `True`, Bool
`and`, a hypothesis beside a closed goal); `dc-ops.lf` (`6 * 7 = 42`,
Pythagoras, Gauss's `1 + ... + 10 = 55`, `20 > 10`, `10 ≥ 10`, `3 ≠ 4`,
2024 a leap year, 28 perfect, `12345 * 6789 = 83810205`); `dc-init.lf`
(`10 - 20 = 0`, `17 / 5 = 3`, `2 ^ 10 = 1024`, `2 ^ 64 = 2 ^ 32 * 2 ^ 32`)
and `dc-ops-init.lf` (`17 / 5 = 3 ∧ 17 % 5 = 2`, `2 ^ 11 - 1 = 23 * 89`,
Euler's `2 ^ 32 + 1 = 641 * 6700417`, the taxicab number 1729,
`2 ^ 10 > 1000`), `dc-symbols.lf`, `dc-symbols-init.lf`, `dc-ascii.lf` and
`dc-ascii-init.lf` (the talk's theorems with symbol words and typed in
ASCII), `sy-vars.lf` and `sy-vars-init.lf` (every symbol word on Nat and
Int variables, proved from a hypothesis False so that only the statement
is compared), checked against all of Init
(`tests/front/tactics/decide/check.py --init`, `make reference-decide-init`)
and, the files without `-init`, on decide's slice in every test run. Wrong twins:
`w-dc-add.lf`, `w-dc-lt.lf`, `w-dc-and.lf`, `w-dc-mul.lf`, `w-dc-gt.lf`,
`w-dc-ne.lf`, `w-dc-ge.lf`, `w-sy-lt.lf`, `w-sy-ne.lf`, `w-sy-ge.lf`,
`w-sy-or.lf`, `w-sy-iff.lf`, `w-sy-not.lf`, and on Init `w-dc-euler.lf`,
`w-dc-divmod.lf`, `w-sy-euler.lf`, `w-sy-divmod.lf` (250), `w-dc-fvar.lf`,
`w-dc-fvar0.lf` (251), `w-dc-nonempty.lf` (122), `w-dc-choice.lf`,
`w-dc-choice-bool.lf` (253), `w-dc-none.lf` (90), each refused with Lean's
first message. A divisibility, `3 12 divides` (`3 ∣ 12` in Lean; also
`3 12 ∣` and `3 12 Dvd.dvd`), is proved by `by-decide` against all of Init
with Lean's term, through `Nat.decidable_dvd` (`dc-dvd-init.lf`,
`sy-dvd-init.lf`); `3 12 ∣ #check` prints `3 ∣ 12 : Prop` as
Lean does (`c-sy-check.lf`). Not yet: a hypothesis whose type has numerals
(`1 1 = explicit: h`) stops with 139 (plan FE2).

`by-native-decide` is Lean's `native_decide`. Lean runs the compiled
decision procedure and trusts it through the axiom `Lean.ofReduceBool`,
which LeanForth never accepts (ADR 0021 D7), so the word is always
refused: error 254, not supported, exit 2 (`x-dc-native.lf`).

Lean: `decide`, `native_decide`. `by-omega` is LeanForth's port of Lean's `omega` (batch O1,
`src/front/tactics/omega.fs` and `src/front/omega/`): for
$h : a < b \vdash a + 2 \le b + 1$, LeanForth
`Nat explicit: a  Nat explicit: b  a b < explicit: h  a 2 + b 1 + ≤ := by by-omega`,
Lean `theorem om_lt (a b : Nat) (h : a < b) : a + 2 ≤ b + 1 := by omega`; the
proof is a helper theorem `om_lt._proof_1_1` over the hypotheses it uses, as
Lean's, node for node (`tests/front/tactics/omega/check.py`). The combinators `by-try`, `by-first` and `<;>` are built (the
"Tactic blocks" sections above).

### D.8 `by-obtain[ ]`, `by-rcases[ ]`: case patterns

Plan row TB2, piece E, slice E1 (design
[TACTIC_PATTERNS.md](../design/TACTIC_PATTERNS.md); on main, done check
[2026-11-22-tb2-patterns-e1-done.md](../development/done-checks/2026-11-22-tb2-patterns-e1-done.md)).
When a pattern leaves several goals (alternatives), close each with its
own `{ ... }` (see "Tactic blocks"). The line that gives a theorem's
verdict is `NAME: accepted`; the count of declarations before it is the
library's. A refused proof text exits 4 (invalid) or, where it meets
something not built yet, 2 (unsupported); 1 (rejected) is the kernel's
answer to a finished term. `e by-obtain[ pat ]` is Lean's `obtain pat := e` and `e
by-rcases[ pat ]` Lean's `rcases e with pat`: the value first, then one
pattern up to `]`. The value is a hypothesis (`' h`) or any term (`' foo
' a $`), which is first generalized to a new variable, named as the
pattern when the pattern is a name, else a hidden `x✝`. The pattern
takes the value apart, constructor by constructor, and names the
pieces.

**A pattern** is Lean's pattern without commas and without parentheses:

| Item | Meaning |
|---|---|
| `x` | a name for this piece (a hypothesis of the goals that follow) |
| `_` | the piece keeps the constructor's own name, hidden (`left✝`) |
| `-` | the piece and every hypothesis that depends on it are cleared when the goal is finished (it gets no name, so nothing can refer to it; what a later step can wrongly name is `h` itself or a statement variable the split cleared, refused with 76) |
| `<< p1 .. pn >>` or `⟨ p1 .. pn ⟩` | one constructor's fields, in order; the last field takes the patterns left over; missing ones are `_` |
| `p1 \| p2 \| ..` | alternatives: a goal per constructor, in order; the last constructor takes the alternatives left over |

A bar binds tighter than a space: `<< a b | c d >>` is three fields `a`,
`b | c`, `d` (Lean's `⟨a, b | c, d⟩`). Inside the bracket a bar is the
pattern's, also at the start of a line. `( ... )` is Forth's comment
everywhere, also inside a pattern: `( a | b )` is not read at all.

**Translation, both ways**:

| Lean | LeanForth |
|---|---|
| `obtain ⟨x, hx⟩ := h` | `' h by-obtain[ << x hx >> ]` |
| `obtain ⟨x, hx⟩ := foo a` | `' foo ' a $ by-obtain[ << x hx >> ]` |
| `rcases h with a \| b` (or `(a \| b)`) | `' h by-rcases[ a \| b ]` |
| `⟨a, b \| c, d⟩` (or `⟨a, (b \| c), d⟩`) | `<< a b \| c d >>` |
| `a \| (b \| c)` | `a \| b \| c` or `a \| << b \| c >>` |
| `(a \| b) \| c` | `<< a \| b >> \| c` |
| `⟨a \| b⟩` | `<< a \| b >>` |
| `rcases n with _ \| n` | `' n by-rcases[ _ \| n ]` |

Going back to Lean: an element `a | b` is `a | b` at the top of rcases
and inside a tuple, and `<< a | b >>` as an alternative is `(a | b)`. On
`(p ∨ q) ∨ r`, `<< a | b >> | c` and `a | b | c` differ: the first splits
`p ∨ q` again, the second names it `a` and gives `r` the alternatives
`b | c` (`nest.lf`).

**Goals** come depth first: each split's goals in constructor order, the
rest of the pattern matched in each before the next. A split of a type
with two constructors or more tags its goals `parent.ctor` (`inl`,
`inr.inl`, `succ`); with one constructor (∧, ∃) the goal keeps its tag,
so there is no case `intro` (`w-tag-intro.lf`, Lean's "Case tag `intro`
not found."). A Nat splits by `Nat.casesAuxOn`, so its goals read `0`
and `n + 1`. The hypotheses that depend on what is split are reverted and
come back in each goal under their names, a hidden one hidden still
(`hidden.lf`, `w-hidden-extra.lf`).

The same theorem three ways, an ∃ taken apart:
- mathematics: from h : ∃ w, a = w follow a witness w and a proof a = w;
- LeanForth (`obtain.lf`'s `ob_exists`):
  ```forth
  theorem ob_exists
    Nat explicit: a
    ' Eq a $ Exists explicit: h
    ' Eq a $ Exists
  := by
    ' h by-obtain[ ⟨ w hw ⟩ ]
    << w ' hw >> by-exact
  end ob_exists
  ```
- Lean: `obtain ⟨w, hw⟩ := h; exact ⟨w, hw⟩`.

Alternatives, three ways:
- mathematics: a = b ∨ b = a gives b = a ∨ a = b, by cases;
- LeanForth (`rcases.lf`'s `rc_or`):
  ```forth
  theorem rc_or
    Nat explicit: a  Nat explicit: b
    a b = b a = ∨ explicit: h
    b a = a b = ∨
  := by
    ' h by-rcases[ h1 | h2 ]
    ' Or.inr ' h1 $ by-exact
    ' Or.inl ' h2 $ by-exact
  end rc_or
  ```
- Lean: `rcases h with h1 | h2; exact Or.inr h1; exact Or.inl h2`.

Run either with `bin/leanforth check --env tests/front/decide-slice.ndjson
--elab-data tests/front/decide-slice.elab.ndjson FILE.lf`.

**Errors.** Lean's: 470 "Tactic `rcases` failed: `e` is not a free
variable", 471 "Tactic `rcases` failed: `e : T` is not an inductive
datatype". The reader's: 472 a bar with nothing before it, after
another bar or before a closer; 473 a closer that is not the open
bracket's (`>>` for `⟨`, `]` with a tuple open); 474 "by-obtain[,
by-rcases[ and by-contra[ take one pattern": none or more than one
pattern at the top (Lean's `rcases h with a b` is a parse error);
458 a LeanForth word inside the pattern (its `]` is missing); 72 a token
beginning with `@`.

**Narrower than Lean** (each refused, never accepted): a split of an indexed family such as `a = b` or
`a ≤ b` (99, slice E4); a quotient (99); typed pieces `(h : T)`, `@pat`,
several targets and `obtain pat : T` have no form yet (slice E5); a
recursor whose parameters are not the major type's first arguments
(99); a name the goal's context lacks, a pattern's or a statement
variable's that a split or `-` cleared (`' h` after `' h by-obtain[ << a
b >> ]`, even for a later name or `_` pattern), is refused with
LeanForth's 76, whose text "malformed elaboration: a term that is no
node, or a value unfit for the declaration" here means "no hypothesis of
that name in this goal", where Lean says "Unknown identifier" (plan NR);
471's message on a function type needs binder kinds (136, plan FE2:
`h : ¬ a = b`'s arrow is the library's `Not`, whose kind is the export's;
`x-not-inductive.lf`).

### D.9 `by-subst`, `by-subst[ ]`, `by-subst-vars`, `rfl`, `by-rintro[ ]`: substitution

Plan row TB2, piece E, slice E2a (design
[TACTIC_PATTERNS.md](../design/TACTIC_PATTERNS.md); on main, tests in
`tests/front/tactics/batch-h/`, done check
[2026-11-24-tb2-patterns-e2a-done.md](../development/done-checks/2026-11-24-tb2-patterns-e2a-done.md)).
Writing the statements for these (see also "A complete tactic proof"): an
application is `' Nat.succ a $`, so n + 1 = n + 1 as successors is
`' Nat.succ a $ ' Nat.succ a $ =`; a hypothesis that is an "and" of two
equations is `a b = b a = ∧ explicit: h`; a tuple item in `by-rintro[ ]`
is written as in `by-obtain[ ]`, `by-rintro[ << x y >> ]`. An equation `h : x = t` (or `t = x`)
whose one side is a variable lets that variable be replaced by the other
side everywhere: in the goal and in every hypothesis after it, which come
back under their names (a hidden one hidden still). The equation and the
variable are gone afterwards (`w-subst-var-used.lf`: naming `b` after
`' h by-subst` on `h : a = b` is 76, Lean's "Unknown identifier").

| Lean | LeanForth | What it does |
|---|---|---|
| `subst h` | `' h by-subst` | h an equation: the right side's variable is eliminated, else the left's, each side as whnf leaves it (`h : n = id m` eliminates `m`); an `HEq a b` of one type is made `a = b` first |
| `subst x` | `' x by-subst` | x a variable: the oldest equation with x alone on a side (the right first), the other side free of x |
| `subst h1 h2` | `by-subst[ h1 h2 ]` | each name in turn, in the goal the one before left |
| `subst_vars` | `by-subst-vars` | subst of every hypothesis in order, the first that goes, again, until none does |
| `obtain ⟨x, rfl⟩ := h` | `' h by-obtain[ << x rfl >> ]` | `rfl` in a pattern: the piece is an equation, substituted at once |
| `rintro x ⟨a, b⟩` | `by-rintro[ x << a b >> ]` | each pattern introduces the goal's next binder, then takes it apart |
| `rintro (a \| b) c` | `by-rintro[ a \| b c ]` | a bar binds tighter than a space: `a \| b` is one pattern |
| `rintro (x y) -` | `by-rintro[ x y - ]` | rintro's group without a type is its patterns in a row |

Going back to Lean: an element of `by-rintro[ ]` that holds a bar is a
parenthesized pattern, `by-rintro[ a | b c ]` is `rintro (a | b) c`;
`by-rintro[ << a | b c >> ]` would be `rintro ⟨a | b, c⟩`. Lean's
`rintro a | b` is a parse error; LeanForth has no bare top-level bar to
read that way, so the grouping never changes (`w-rintro-group.lf`).

A substitution, three ways:
- mathematics: from h : a = b, b may be replaced by a, so b = a becomes
  a = a;
- LeanForth (`subst.lf`'s `sb_right`):
  ```forth
  theorem sb_right
    Nat explicit: a  Nat explicit: b
    a b = explicit: h
    b a =
  := by
    ' h by-subst
    by-rfl
  end sb_right
  ```
- Lean: `theorem sb_right (a b : Nat) (h : a = b) : b = a := by subst h; rfl`
  (the term: `Eq.ndrec (motive := fun x => x = a) (Eq.refl a) h`).

`rfl` in a pattern, three ways:
- mathematics: from h : ∃ x, a = x, the witness x is a itself;
- LeanForth (`rfl.lf`'s `rf_exists`):
  ```forth
  theorem rf_exists
    Nat explicit: a
    ' Eq a $ Exists explicit: h  a a = explicit: k
    a a =
  := by
    ' h by-obtain[ << x rfl >> ]
    ' k by-exact
  end rf_exists
  ```
- Lean: `obtain ⟨x, rfl⟩ := h; exact k`.

`by-rintro[ ]`, three ways (a statement holds no arrow yet, so the
binders come from `by-revert[ ]`):
- mathematics: (a = b ∨ b = a) → a = a → (b = a ∨ a = b), by cases on
  the first premise;
- LeanForth (`rintro.lf`'s `ri_alts`):
  ```forth
  theorem ri_alts
    Nat explicit: a  Nat explicit: b
    a b = b a = ∨ explicit: h  a a = explicit: k
    b a = a b = ∨
  := by
    by-revert[ h k ]
    by-rintro[ h1 | h2 k ]
    ' Or.inr ' h1 $ by-exact
    ' Or.inl ' h2 $ by-exact
  end ri_alts
  ```
- Lean: `revert h k; rintro (h1 | h2) k; exact Or.inr h1; exact Or.inl h2`.

Run each with `bin/leanforth check --env tests/front/decide-slice.ndjson
--elab-data tests/front/decide-slice.elab.ndjson FILE.lf` (the files are
in `tests/front/tactics/batch-h/`).

**Errors** (Lean's text, the goal after a blank line): 476 "Tactic
`subst` failed: 'a' occurs at" and the other side (`h : a = a`); 478
"... invalid equality proof, it is not of the form (x = t) or (t = x)"
and the type (neither side a variable, or `rfl` on a piece that is no
equation); 479 "... did not find equation for eliminating 'a'"; 480
"... variable 'k' is a let-declaration" (only inside `by-subst-vars`,
which goes on to the next hypothesis); 475 and 477 come from the goal
operation alone, which the tactics never reach. 481: `by-rintro[ ]`
with no pattern (Lean's `rintro` needs one). 94 "Tactic `introN` failed:
no additional binders ...": more `by-rintro[ ]` items than the goal has
binders. 455: a name in
`by-subst[ ]` that no hypothesis has, reported at `by-subst[`.

**Narrower than Lean** (each refused, never accepted): `' k by-subst` on
a let variable, which Lean unfolds (99, `x-let.lf`); on a `by-have:`
hypothesis, whose revert is not ported (93, `x-have.lf`; Lean accepts);
an equation whose dependents include a let or a have (93, the same
revert), also inside `by-subst-vars`; rintro's typed group `(x y : T)`
and `rintro … : T` (no form, slice E5); a goal whose motive is no lambda
(none of these tactics builds one). Where Lean synthesizes pending
instance problems before an `rfl`, LeanForth does so at the end of the
pattern's walk (no test meets a pending problem there).

### D.10 `by-simp-only[ ]`: simp only

`by-simp-only[ r1 ... rn ]` is Lean's `simp only [r1, ..., rn]`
(`src/front/tactics/simp-only.fs` over `src/front/simp/`, plan row FE9,
slices SL1a-1, SL1a-2 and parts of SL1b and SL2 of `docs/design/TACTIC_SIMP.md`). It rewrites the
main goal's target (or, with `at[ ]` below, hypotheses) with the equations
given, everywhere and again and again, until
none applies, the way Lean's simplifier does: the same rules in the same
order at the same places, so the proof term is Lean's node for node
(`tests/front/tactics/simp-1/check.py` compares it with pinned Lean
4.35.0). Two rules are always added, as Lean adds them to `simp only`:
`eq_self` (`a = a` becomes `True`) and `iff_self`. A target that becomes
`True` is closed; otherwise the simplified target replaces the goal. The
kernel checks the finished term; the tactic is not trusted.

**The rule list.** Between `by-simp-only[` and `]`, each rule is a tick
and a name:

- `' Nat.add_zero`: a theorem of the library whose statement is an
  equation (`n + 0 = n`), used left to right;
- `' h`: a hypothesis of the goal, named in the statement or introduced
  by a tactic (`by-intro:`, `by-have:`). An equation `h : a = b` rewrites
  `a` to `b`; an `↔`, `h : p ↔ q`, rewrites `p` to `q` (Lean's
  `propext h`); a negation `h : ¬ p` rewrites `p` to `False` (Lean's
  `eq_false h`), and so does `h : a ≠ b`, which is `¬ (a = b)`, for
  `a = b`; a conjunction `h : p ∧ q` gives a rule for each part (`h.1`,
  then `h.2`, each again by these cases); a `∀`, `h : ∀ x, f x = g x`,
  rewrites every `f t` to `g t` (Lean's `fun x => h x`, applied to `t`);
  any other proposition `h : p` (such as `a ≤ b`) rewrites `p` to `True`
  (Lean's `eq_true h`) (slice SL1b, `src/front/simp/preprocess.fs`);
- `' h <-`: the equation `h : a = b` right to left (Lean's `← h`), so
  `b` is rewritten to `a` (by `Eq.symm h`); the same for an `↔`;
- a library theorem that is no plain equation, or one written with `<-`
  (`' Nat.lt_irrefl`, `¬ n < n`; `' Nat.not_lt <-`, `a ≤ b` to `¬ b < a`):
  as Lean, the cases above are made into helper theorems, one per rule,
  named after the theorem being proved, `THM._simp_1_1`, `THM._simp_1_2`
  and so on (Lean's `mkAuxLemma`; simp family slice 1,
  `src/front/aux-lemma.fs`). Each helper is checked by the kernel like any
  theorem and gets a verdict line of its own before its theorem's. A
  helper made by an alternative that failed is dropped with it, but its
  number is kept, as Lean keeps it: a `by-first` whose first alternative
  made `_simp_1_1` and failed makes `_simp_1_2`, and only `_simp_1_2` is
  written to the export. The same
  helper asked for twice in one proof is made once. A name the text or
  the library already has is skipped;
- `-' NAME`: the rule `NAME` taken out of the set (Lean's `-NAME`): a
  library theorem, or one of `eq_self`'s companions; `-' Nat.not_lt` after
  `' Nat.not_lt <-` takes out the reversed rule. A rule the set does not
  hold changes nothing (Lean only warns). Given again later in the list,
  the rule is back (`' Nat.add_zero -' Nat.add_zero ' Nat.add_zero`
  rewrites with `Nat.add_zero`, as Lean's
  `simp only [Nat.add_zero, -Nat.add_zero, Nat.add_zero]` does);
- `'*`: every hypothesis that is a proposition, after the other rules
  (Lean's `*`); `'* -' h` leaves `h` out; with `at[ h ]`, `h`'s own
  rule is not used on `h` itself, only the others are (Lean's
  `simp only [*] at h`, which erases `h` while it simplifies `h`);
- nothing at all: `by-simp-only[ ]` uses only `eq_self` and `iff_self`.

Rules are separated by spaces, not commas: Lean's
`simp only [h, ← k, Nat.add_zero]` is `by-simp-only[ ' h ' k <- ' Nat.add_zero ]`.
For example, with `a b = explicit: h` and the statement `b 0 + a =`,
`by-simp-only[ ' h <- ' Nat.add_zero ]` proves it (Lean:
`simp only [← h, Nat.add_zero]` for `(h : a = b) : b + 0 = a`).

Why the list comes after the word here, when terms are postfix: see
"Why the proof layer is not all reverse Polish" below.

| Form | Example |
| --- | --- |
| mathematics | for every natural number $n$: $n + 0 + 0 = n$; and if $a = b$ then $a \cdot 2 = b \cdot 2$ |
| LeanForth | `n 0 + 0 + n =` proved by `by-simp-only[ ' Nat.add_zero ]`; `a 2 * b 2 * =` with `a b = explicit: h` proved by `by-simp-only[ ' h ]` |
| Lean | `theorem simp_add_zero (n : Nat) : n + 0 + 0 = n := by simp only [Nat.add_zero]` |

```text
\ tests/front/tactics/simp-1/simp-only.lf: accepted, terms equal to Lean's
theorem simp_add_zero
  Nat explicit: n
  n 0 + 0 + n =
:= by
  by-simp-only[ ' Nat.add_zero ]
end simp_add_zero

theorem simp_hyp
  Nat explicit: a  Nat explicit: b
  a b = explicit: h
  a 2 * b 2 * =
:= by
  by-simp-only[ ' h ]
end simp_hyp
```

`Nat.add_zero` rewrites `n + 0 + 0` to `n` (twice), then `eq_self` turns
`n = n` into `True` and the goal is closed; Lean's term is
`of_eq_true (eq_self n)` (`Nat.add_zero` holds by definition, so its
rewrites leave no step in the proof). In `simp_hyp`, `h` rewrites `a` to
`b` inside `a * 2`, giving `b * 2 = b * 2`, which `eq_self` closes.
A rule's result is simplified again, as in Lean: with `h : a = b` and
`h2 : b = c`, `by-simp-only[ ' h ' h2 ]` takes `a = c` to `c = c`. A
library rule's variables are found by unification, also when they meet
twice or sit under `*` or `-`: `n * 0 = 0` by `' Nat.mul_zero`,
`(a + 1) - (a + 1) = 0` by `' Nat.sub_self` (`simp-only.lf`'s
`simp_mul_zero` and `simp_sub_self`).

**At hypotheses: `at[ ]`.** After the list, `at[ h ]` simplifies the
hypothesis `h` instead of the target (Lean's `simp only [..] at h`),
`at[ h1 h2 ]` several hypotheses, and `at[ h |- ]` the hypotheses and
then the target (`|-` is Lean's `⊢`), as Lean's `simpGoal` does
(`src/front/simp/goal.fs`, slice SL1a-2; twins in
`tests/front/tactics/simp-2/`). Each hypothesis in turn:

- rewritten by a rule that holds by definition (as `Nat.add_zero`), it
  keeps its name and takes the new statement, with no proof step (Lean's
  `replaceLocalDeclDefEq`);
- rewritten with a proof, it is replaced by a new hypothesis of the same
  name (`Eq.mp` of the proof), made after the target; the old one is
  removed;
- simplified to `False`, it closes the goal (`False.elim`); simplified
  to `True`, it stays as `h : True`.

A rule `' h` in the list also rewrites `h` itself: `by-simp-only[ ' h ]
at[ h ]` with `h : a = b` makes `h : True` (Lean does the same). "No
progress" (error 500) is given only when nothing changed at any of the
places.

**Every hypothesis: `at[ * ]`** (Lean's `simp only [..] at *`, slice
SL1b): the target and every hypothesis that is a proposition, is no
`let` and that no other hypothesis or the target mentions (Lean's
`getNondepPropHyps`), the hypotheses in the order of the context, then
the target. "No progress" is again error 500, given only when nothing
changed anywhere.

| Form | Example |
| --- | --- |
| mathematics | if $a = b$ and $a + 0 = c$ then $a + 0 = c$, simplified everywhere to $b = c$ |
| LeanForth | `a b = explicit: h`, `a 0 + c = explicit: k` and `a 0 + c =`, proved by `by-simp-only[ ' h ' Nat.add_zero ] at[ * ]` then `' k by-exact` |
| Lean | `theorem simp_at_star_all (a b c : Nat) (h : a = b) (k : a + 0 = c) : a + 0 = c := by simp only [h, Nat.add_zero] at *; exact k` |

`h` rewrites itself to `True`; `k` and the target both become `b = c`
(`tests/front/tactics/simp-2/simp-star.lf`).

**Hypotheses that are no equation** (`simp-hyps.lf`, each term equal to
pinned Lean's):

| Form | Example |
| --- | --- |
| mathematics | if $a \le b \iff b \le a$ and $b \le a$, then $a \le b$ |
| LeanForth | `a b ≤ b a ≤ ↔ explicit: h` and `b a ≤ explicit: hq`, the goal `a b ≤`, proved by `by-simp-only[ ' h ]` then `' hq by-exact` |
| Lean | `theorem simp_iff (a b : Nat) (h : a ≤ b ↔ b ≤ a) (hq : b ≤ a) : a ≤ b := by simp only [h]; exact hq` |

With `h : ¬ a ≤ b` (LeanForth `a b ≤ ¬ explicit: h`) and `k : a ≤ b`,
`by-simp-only[ ' h ] at[ k ]` turns `k` into `False` and closes the goal
(Lean: `simp only [h] at k`); with `h : a ≤ b ∧ b ≤ a` (`a b ≤ b a ≤ ∧`),
`by-simp-only[ ' h ]` proves `b a ≤` by `h.2` alone, as Lean's term.

| Form | Example |
| --- | --- |
| mathematics | if $a + 0 = b$ then $a = b$ |
| LeanForth | `a 0 + b = explicit: h` and `a b =`, proved by `by-simp-only[ ' Nat.add_zero ] at[ h ]` then `' h by-exact` |
| Lean | `theorem simp_at_defeq (a b : Nat) (h : a + 0 = b) : a = b := by simp only [Nat.add_zero] at h; exact h` |

```text
\ tests/front/tactics/simp-2/simp-at.lf: accepted, its term equal to Lean's
theorem simp_at_defeq
  Nat explicit: a  Nat explicit: b
  a 0 + b = explicit: h
  a b =
:= by
  by-simp-only[ ' Nat.add_zero ] at[ h ]
  ' h by-exact
end simp_at_defeq
```

`h` becomes `a = b` by definition, so the proof is `h` itself (Lean's
term is `fun a b h => h`). With `h : a = b` and `k : a + 0 = c`,
`by-simp-only[ ' h ' Nat.add_zero ] at[ k |- ]` turns `k` into `b = c`
and the target `b + 0 = c` into `b = c` (`simp-at.lf`'s `simp_at_goal`).

**Below binders** (simp group 3, slice SL1b; `src/front/simp/main.fs`;
twins in `tests/front/tactics/simp-3/`): a target with an arrow, a `∀`
or a `fun` is simplified on both sides of the arrow (Lean's
`implies_congr`), under the `∀`'s variable (`forall_congr`) and in the
`fun`'s body (`funext`). Such a goal is written with `→`, `∀` or `fun`
([Binders inside terms](#binders-inside-terms)), or made with `by-revert`
as here:

| Form | Example |
| --- | --- |
| mathematics | for every natural number $a$: $a + 0 = a$, simplified under the "for every" to "true" |
| LeanForth | the statement `a 0 + a =` with `Nat explicit: a`, proved by `' a by-revert by-simp-only[ ' Nat.add_zero ]`, then `by-intro: a ' True.intro by-exact` |
| Lean | `theorem simp_binder_forall (a : Nat) : a + 0 = a := by revert a; simp only [Nat.add_zero]; intro a; exact True.intro` |

```text
\ tests/front/tactics/simp-3/simp-binders.lf: accepted, its term equal to Lean's
theorem simp_binder_arrow
  Nat explicit: a  Nat explicit: b  Nat explicit: c
  a c = explicit: h2  a b = explicit: h
  c b =
:= by
  ' h by-revert
  by-simp-only[ ' h2 ]
  by-intro: h
  ' h by-exact
end simp_binder_arrow
```

After `' h by-revert` the goal is `a = b → c = b`; `h2` rewrites its
left side, so the goal becomes `c = b → c = b` (Lean's term uses
`implies_congr`).

**Through `if` and other congruence lemmas** (slice SL2;
`src/front/simp/congr.fs`): `c t e ite` is Lean's `if c then t else e`.
A function with Lean's `@[congr]` lemmas (here `ite_congr`) is simplified
through them as Lean does: the condition, and each branch under its
hypothesis; an argument Lean keeps as it is (a `Decidable` instance) is
kept, and an instance the lemma needs is found as Lean finds it.

| Form | Example |
| --- | --- |
| mathematics | if $a = b$ then (1 if $a = 0$, else 2) equals (1 if $b = 0$, else 2) |
| LeanForth | `a b = explicit: h` and `a 0 = 1 2 ite b 0 = 1 2 ite =`, proved by `by-simp-only[ ' h ]` |
| Lean | `theorem simp_ite (a b : Nat) (h : a = b) : (if a = 0 then 1 else 2) = (if b = 0 then 1 else 2) := by simp only [h]` |

`ite_congr` rewrites the first condition to `b = 0`; the two sides are
then the same and `eq_self` closes the goal (`simp-congr.lf`, both
terms equal to Lean's).

A congruence lemma may also be an `↔` (simp batch 5): `∃ _ : a = b, b * 1
= a` is simplified through `exists_prop_congr`, whose hypotheses are
`↔`s and whose result goes through `propext`, as in Lean; and a
hypothesis whose right side has arguments (`dite_congr`'s `u h`) is
matched over them as Lean does (`exists_prop_congr.lf` in
`tests/front/simp-init-cases`, terms equal to Lean's).

A function without `@[congr]` lemmas whose arguments include an
instance (or a proof) is simplified by Lean's automatic congruence
theorem, `f.congr_simp`, which Lean made once for the library
("realized"). LeanForth reads the library's realized theorems from the
elaboration data (format 4.1, written by `ELAB_FORMAT=4.1
scripts/export-elab.sh`) and uses the one Lean uses, with the new
instance found as Lean finds it:

| Form | Example |
| --- | --- |
| mathematics | if $a = b$ then the truth value of $a = 0$ equals that of $b = 0$ |
| LeanForth | `a b = explicit: h` and `a 0 = Decidable.decide b 0 = Decidable.decide =`, proved by `by-simp-only[ ' h ]` |
| Lean | `theorem simp_decide (a b : Nat) (h : a = b) : decide (a = 0) = decide (b = 0) := by simp only [h]` |

The proof is `Decidable.decide.congr_simp` applied to `a = 0`, `b = 0`,
the rewrite's proof, the old instance and `instDecidableEqNat b 0`
(`tests/front/tactics/simp-3/simp-decide.lf`, its term equal to Lean's
node for node).

The argument kinds (which arguments are rewritten, which stay fixed)
come from Lean's `getFunInfo` facts of the function, computed as Lean
computes them (`src/front/fun-info.fs`, simp batch 4): a result type
that is a definition is unfolded to look for more parameters
(`Lean.Omega.Coeffs.ofList xs`), a proof test unfolds `outParam`
(`a ∈ l`, `Membership.mem`), and a class argument that is a function
(`GetElem?`'s `valid`, `[Monad m]`) no longer stops simp. Since simp
batch 5 (task C) the unifier takes such a function too: a function
argument at one of its class's out-parameters (`valid`) and every
argument whose type mentions it (`GetElem.getElem`'s proof `h`) are
compared last, as Lean's `isDefEqArgs` does, so a lookup `l[i]?`
rewrites like any other term:

| Form | Example |
|---|---|
| Mathematics | for a list l of naturals and an index i, l[i + 0]? = l[i]? |
| LeanForth | `l i 0 + GetElem?.getElem?  l i GetElem?.getElem? =` closed by `by-simp` |
| Lean | `theorem getelem_add_zero (l : List Nat) (i : Nat) : l[i + 0]? = l[i]? := by simp` |

(`tests/front/simp-init-cases/getelem_add_zero.lf`, accepted with
pinned Lean's term; its twin `l[i + 0]? = l[i + 1]?` is refused.)

**Running it.** The theorems `by-simp-only[ ]` can use are those of the
library the file is checked against. The test library is
`tests/front/simp-slice.ndjson`, cut from Lean's `Init` from the roots in
`tests/front/simp-slice.roots` (1,803 declarations, among them
the rules `Nat.add_zero`, `Nat.zero_add`, `Nat.mul_one`, `Nat.one_mul`,
`Nat.mul_zero`, `Nat.sub_self`, `and_self`, `and_true`, `true_and`,
`eq_self` and `iff_self`):

```text
bin/leanforth check --env tests/front/simp-slice.ndjson \
  --elab-data tests/front/simp-slice.elab.ndjson my.lf
```

It exits 0 when every theorem is accepted, 4 when the text has an error
Lean also reports, and 2 when it meets a case not supported yet.

**Refused with Lean's error** (exit 4): a target nothing rewrites, as
`n = n + 1` with `by-simp-only[ ]`: error 500, "`simp` made no progress"
(also when the only rule given cannot be unified, `h : a * 7 = c` at
`a * 6 = c`). A rule that is not needed is no error: `b = b` is closed
by `eq_self` even with `' h` in the list, and a tactic after it then
meets no goal (error 90, Lean's "No goals to be solved"). Two rules Lean
refuses (plan 9.4.8z2): a variable that is no proposition, `' a` with
`a : Nat`, error 501 "Invalid argument: Variable `a` is not a
proposition or let-declaration"; and `<-` on a hypothesis that is no
equation, `' h <-` with `h : a ≤ b`, error 502 "Invalid `←` modifier:
Cannot be applied to a rule that rewrites to `True`", with Lean's note
naming `a ≤ b`; and `<-` on a negation (or a `≠`), error 503 "Invalid
`←` modifier: Cannot be applied to simp theorems of the form `¬ P`",
with Lean's note that the rule would rewrite `a ≤ b` to `False`; the
same two for a library theorem with `<-` (`' Nat.not_lt <-` is fine,
`' Nat.lt_irrefl <-` is 503). A library rule whose left side, reduced, is
a variable its right side equals (`refl_n : ∀ n, n = n` given as a rule)
is error 506, "Invalid simp theorem: Equation is equivalent to", with the
equation (Lean's `checkBadRewrite`).

**Not supported yet** (exit 2, error 99 at `by-simp-only[`; Lean accepts
each):

- a hypothesis changed by definition that another hypothesis or the
  target depends on;
- a let variable as a rule (Lean unfolds it);
- a helper theorem needed outside a theorem's proof (in a `def`), a
  helper that holds by definition used from right to left
  (`' Nat.add_zero <-`: its rule is `dsimp`'s), and a helper whose
  definitional check at Lean's implicit transparency reaches a step not
  ported (`n + 0 = n` proved by `rfl`: error 93); `-' h` before `'*`,
  `-' NAME <-`, and taking out a constant whose type is a simproc's
  (`Lean.Meta.Simp.Simproc`: LeanForth cannot tell whether it is
  registered, `tests/front/tactics/simp-5/u-erase-simproc.lf`);
- a hypothesis that is an `∧` inside an `∧` (`h.2.2`: its type is a
  nested inference, plan FE1c); an implication or `∀` hypothesis used as
  a rule (`h : c → a = b`) works, its condition proved by simp's default
  discharger (D.12, "Rules with a side condition");
- a permutation rule (its two sides the same up to swapping variables:
  `Nat.add_comm`) where Lean's term order (`acLt`) cannot be decided
  here: two different metavariables, a universe metavariable in a
  `Sort`, two number literals of one length longer than 64 bits. A
  permutation rule otherwise works as in Lean: it rewrites only toward a
  term `acLt` calls smaller (`h : ∀ x y, x + y = y + x` turns `b + a`
  into `a + b` when `a` was introduced first, and leaves `a + b`), and a
  rule whose rewrite gives the term itself (`h : True`, used as
  `True = True`; `Nat.add_comm` at `a + a`) is no rewrite;
- a definition to unfold (`' Nat.add`), a term in `<< >>`, a theorem
  declared earlier in the same LeanForth text;
- a side condition the discharger leaves to a step not ported yet: an
  equation theorem's hypothesis no local proves (Lean's `unifyEq?`), or a
  nested simp that reaches a case of this list (D.12, "Rules with a side
  condition"); an instance a rule needs is found, as Lean finds it;
- unification Lean does that LeanForth's does not yet (a library's
  unification hints other than Init's one, `¬ p` against `p → False`;
  that hint inside a check where a step would wait for a metavariable;
  `Nat.pow` with an exponent above 256). Init's hint is tried as Lean
  tries it, a class projection such as `n + m` unfolds to its instance's
  field at instances transparency (isDefEqProjInst), and first-order
  approximation unfolds the other side when it fails (`?f 2` against
  `id (Nat.succ 2)`). Closed Nat arithmetic unifies as in Lean: `6` against
  `2 * 3` (evalNat), `Nat.succ 7` against `8` and `5 - 2` against `3`
  (isDefEqNat, which folds a side with no variable and no hole);
- the goal's parts below a `let` or a `match`; a `∀` whose domain, a
  proposition, is rewritten with a proof (Lean's
  `forall_prop_domain_congr`); a `fun` of two or more variables whose
  body is rewritten with a proof; a `∀` that is no proposition; inside
  an argument other terms depend on, which Lean simplifies with `dsimp`,
  a case D.17 lists as not supported yet;
- a rewrite Lean proves with an automatic congruence theorem the
  library does not hold (Lean then makes it in the user's file), whose
  argument kinds differ from the ones Lean computes, or of a function
  whose further parameters only unfolding its result type shows (`h :
  ¬p` applied to a proof); an instance the theorem needs that is not
  found (Lean then takes another way). A function that is a local
  variable (`q : (a : α) → p a → Prop` in `q a h`) takes its argument
  kinds from its type (simp batch 6), but a rewrite of its arguments
  that needs a congruence theorem, because it has an instance or a proof
  argument, is not supported yet (error 99): for `f : (p : Prop) →
  [Decidable p] → Bool`, `f (q ∧ True) = f q`, which Lean's `simp`
  proves, or `q a h` when the rewrite changes `a`. Lean makes that
  theorem for the local itself (mkCongrSimpCore?); LeanForth uses only
  the library's theorem of a constant (`f.congr_simp`). For a constant,
  a proof argument whose type the rewrite changes (Lean's casts) goes
  through the library's theorem with Lean's removeUnnecessaryCasts, as
  in Lean (simp batch 6); the next step of
  `UInt8.ofNatLT (n + 0) h = UInt8.ofNatLT n h'`, the simproc index's
  query on the new term, is not supported yet;
  a congruence lemma applied to more arguments than its left side has
  (an `if` applied to more arguments);
  a congruence lemma whose type holds `binderNameHint` (Lean resolves
  it in the lemma's hypotheses);
  a function rewritten with a proof at the head of its arguments;
- a `∀` over a further unnamed `Nat →` (`∀ a, Nat → a + 0 = a`): the
  same unification as the two-variable `fun`. A rule under two binders
  whose body mentions both variables works since simp batch 6 (`∀ a b,
  a + 0 + (b + 0) = a + b` by `Nat.add_zero` leaves `∀ a b, True`
  unsolved, error 89, as Lean's `simp only` does; `cond b0 true b1 =
  (b0 || b1)` for all `b0 b1` is proved);
- an `if` branch or a `decide` argument changed only by a definitional
  rule (`if c = 0 then a + 0 else 1` or `decide (a + 0 = 0)` with
  `' Nat.add_zero`): the condition or a rule with a proof works;
- a hypothesis holding an `if` cannot be stated yet (error 139 at the
  statement, exit 2), so `at[ h ]` on one is not reachable from text.

A rule whose type holds `binderNameHint` (Init's `ite_eq_dite`,
`List.map_unattach` and their family) rewrites as in Lean: in the
result, each `binderNameHint v b e` becomes `e` (Lean's
`resolveBinderNameHint`, `src/front/binder-hint.fs`), and `by-rw[`
resolves its new goal alike. One known difference, in display only: Lean
also renames the binder that `v` names, after `b`'s binder or to a fresh
inaccessible name; LeanForth keeps the old name, so a goal printed after
such a rewrite may show another binder name than Lean's. The terms are
Lean's node for node (`tests/front/tactics/simpa/hint.lf`, `p = binderNameHint
p p q` rewriting `p` to `q`).

Also error 99 (exit 2) where Lean refuses with an error of its own: a
rule set that loops (`h : a = a + 0` used at `a`: Lean stops with its
maximum recursion depth error) and `<-` on a let variable (Lean gives
an error). A hypothesis named twice (`at[ h h ]`)
is simplified twice, as in Lean.

### D.11 `by-funext`, `by-ext`, `by-infer-instance`, `by-rename:`, `by-generalize:`, `by-skip`, `by-done`, `by-iterate`

Small tactics 1 (plan row TB2; `src/front/tactics/funext.fs`,
`infer-instance.fs`, `rename.fs`, `generalize.fs`, `skip.fs`, `done.fs`,
over the goal operations `lf-goal-apply-const`, `lf-goal-generalize-eq`
and `lf-goal-generalize-hyp` of `src/front/meta-tactic/`). Each is a
port of pinned Lean 4.35.0's tactic: `funext` is the macro `repeat
(apply funext; intro)`, or `apply funext; intro x` per name
(`Init/NotationExtra.lean:279-284`); `infer_instance` is `exact
inferInstance` (`Init/Tactics.lean:518`); `rename` is
`Elab/Tactic/ElabTerm.lean:365-383`; `generalize` is
`Elab/Tactic/Generalize.lean` over `Meta/Tactic/Generalize.lean`
(`generalizeHyp`); `skip` and `done` are `BuiltinTactic.lean`'s. Every
term below is checked node for node against pinned Lean's
(`tests/front/tactics/batch-small-1/`, `check.py`):

| Form | Example |
| --- | --- |
| mathematics | the successor function equals itself, shown pointwise: for every $x$, $\mathrm{succ}\,x = \mathrm{succ}\,x$ |
| LeanForth | the statement `' Nat.succ ' Nat.succ =`, proved by `by-funext[ x ]` then `by-rfl` |
| Lean | `theorem fx_one : Nat.succ = Nat.succ := by funext x; rfl` |

`ext` (`by-ext`, `by-ext[ ]`, prover batch B) is `Elab/Tactic/Ext.lean`'s
`extCore` (depth 100) over `applyExtTheoremAt`: the `@[ext]` theorems of
the equation's type come from the elaboration data's `ext` records
(format 4.2) through `src/front/data-index.fs`; the terms are checked
against pinned Lean's in `tests/front/tactics/prover-b/` (`check.py`):

| Form | Example |
| --- | --- |
| mathematics | two functions $f, g : \mathbb{N} \to \mathbb{N} \times \mathbb{N}$ agree when both components agree at every $x$: $(\forall x,\ (f\,x)_1 = (g\,x)_1) \wedge (\forall x,\ (f\,x)_2 = (g\,x)_2) \Rightarrow f = g$ |
| LeanForth | the statement `' f ' g =` (with `h1`, `h2`), proved by `by-ext[ x ]` (two goals: the first and the second component at `x`), then `' h1 ' x $ by-exact` and `' h2 ' x $ by-exact` |
| Lean | `theorem ex_nested (f g : Nat → Nat × Nat) (h1 : ∀ x, (f x).1 = (g x).1) (h2 : ∀ x, (f x).2 = (g x).2) : f = g := by ext x; exact h1 x; exact h2 x` |

`split` on an if-then-else (`by-split`, `by-split at[ h ]`, prover batch C)
is `Elab/Tactic/Split.lean`'s `evalSplit` over `Meta/Tactic/SplitIf.lean`
(`findSplit?`, `splitIfTarget?`, `splitIfLocalDecl?`, under Lean's default
`backward.split`): the cases come from `byCasesDec` on the if-then-else's
own `Decidable` instance, and each case's target is simplified by Lean's
four lemmas `ite_eq_left`, `ite_eq_right`, `dite_eq_left`, `dite_eq_right`
with the new hypothesis as the discharger
(`src/front/meta-tactic/split.fs`); the terms are checked against pinned
Lean's in `tests/front/tactics/split/` (`check.py`) and six Init proofs in
`tests/front/hand/` (`getelem_take.lf` and five more). A `match`, an
if-then-else applied to more arguments and the cases hint of a structure
with fields are not supported yet (99, `u-match.lf`, `u-over.lf`,
`u-iff.lf` there):

| Form | Example |
| --- | --- |
| mathematics | for $p$ decidable and $a, b \in \mathbb{N}$ with $p \Rightarrow a = 1$ and $b = 1$: $(\text{if } p \text{ then } a \text{ else } b) = 1$ |
| LeanForth | the statement `p a b ite 1 =` (with `ha`, `hb`), proved by `by-split`, then `by-next h =>  ' ha ' h $ by-exact  by-end` and `by-next h =>  ' hb by-exact  by-end` |
| Lean | `theorem sp_ite (p : Prop) [Decidable p] (a b : Nat) (ha : p → a = 1) (hb : b = 1) : (if p then a else b) = 1 := by split; next h => exact ha h; next h => exact hb` |

| Form | Example |
| --- | --- |
| mathematics | equality of natural numbers is decidable: a decision procedure for $a = b$ exists |
| LeanForth | `a b = Decidable by-have-by: d` with the block `by-infer-instance`, `by-end` (and `Nat explicit: a`, `Nat explicit: b`) |
| Lean | `have d : Decidable (a = b) := by infer_instance` |

| Form | Example |
| --- | --- |
| mathematics | from $h : a = b$ (and $h_2 : a = b$), call the newer one $k$ |
| LeanForth | `a b = by-rename: k` |
| Lean | `rename a = b => k` |

| Form | Example |
| --- | --- |
| mathematics | to show $a + b = c$ from $h : a + b = c$, write $x$ for $a + b$ in both, with $k : a + b = x$ kept |
| LeanForth | `a b + by-generalize-eq: k x at[ h ]`, then `' h by-exact` |
| Lean | `generalize k : a + b = x at h; exact h` |

`by-skip` does nothing; `by-done` fails with Lean's "unsolved goals"
(89) while a goal is left.

`n by-iterate tacs by-end` is the macro of `Init/TacticsExtra.lean:69-75`
(`iterate 0` is `skip`, `iterate (n+1) tacs` is `(tacs); iterate n
tacs`; `src/front/tactics/iterate.fs`, a block mode of the runner;
twins in `tests/front/tactics/batch-small-1b/`):

| Form | Example |
| --- | --- |
| mathematics | split $(a = b \wedge a = b) \wedge b = a$ twice into its three parts |
| LeanForth | `2 by-iterate by-constructor by-end`, then `' h by-exact` twice and `' k by-exact` |
| Lean | `iterate 2 constructor; exact h; exact h; exact k` |

`iterate` with no count (repeat until a failure, through `try`) has no
form. Lean's macro nests one expansion per pass, so pinned Lean refuses
`iterate 252 skip` ("maximum recursion depth has been reached"; 251
passes, and nested iterates reach the limit sooner: their counts may
sum to 250 for two, 248 for three; 101 nested `iterate 1`). LeanForth
gives each open `by-iterate` the weight of its count and 2 in the bound
every open block shares ([D.2](#d2-by-by-end-and-the-block-words)) and
answers 99 (not supported yet) at the block that would make the open
ones weigh more than 240: a count up to 234 alone, two nested whose
counts sum to 232 at most, and fewer with blocks around or inside
(27 `by-try` around `126 by-iterate`, or inside it).

`by-funext[ x y ]` on a function of two arguments (`Nat.add = Nat.add`,
`fx_two`) is accepted since statement slice B, whose nested inference
settles `?β x =?= Nat → Nat`. Not supported yet (exit 2, never accepted):
`by-generalize:` whose result
is not type correct (Lean's error too; 99), `at[ ]`
naming a hypothesis before one it depends on (`at[ hv v ]`, 93; Lean
refuses it too: "failed to create binder") and a goal where kabstract
must compare `a + b` with another sum (99: `b + a`, and nested sums such
as `a + b + (a + b)` or `(a + b) + c`, which Lean accepts); `_` as a
name of `by-rename:` or `by-generalize:` (99; Lean's parser refuses it);
and an instance search that meets an instance the export left out
(119). Several arguments (`generalize e1 = x, e2 = y`)
and term patterns after `funext` have no form.

Local instances: a parameter, or a hypothesis a tactic adds (`by-intro:`,
`by-have-by:`, `by-obtain[`, `by-rintro[`, `by-generalize:`'s), whose type is a class
(`Decidable p`, `DecidableEq Nat`, also written `explicit:`) is a local
instance, as Lean's `withLocalDecl` makes it, in the statement and in
each goal's own context. Instance search tries the local instances of the
class asked before every global instance, the newest first (Lean's
getInstances, `Meta/SynthInstance.lean:230-239`, and the search's order
from the last candidate): with `[i1 : Add α] [i2 : Add α]` the sum takes
`i2`, and a local `[i : Add Nat]` shadows Nat's own instance. A local of
the class for another type (`[d : Decidable q]` for `Decidable p`) is
tried and fails, and the search goes on. A local whose type is a `∀` with
instance binders (`h : ∀ [i : Inhabited Nat], Add Nat`) answers with its
binders searched first, as Lean's synthesis order. The search's cache
holds the local instances in its key (Lean's `SynthInstanceCacheKey`), so
an answer found without a local is not reused under one. Lean then
refuses `(d : Decidable True) : decide True = true := by rfl`, since
`decide True` with `d` does not reduce; LeanForth's `by-rfl` answers not
supported yet there (93). Not supported yet: a goal that is itself a pi
class problem, such as `DecidableEq α` (133: its pi is the library's,
whose binder kinds are the export's, so the implicit-lambda test stops
first; the search would then answer 117), and a binder named `__x` (139). Examples
(`tests/front/tactics/local-instances/`, each term equal to pinned Lean's):

| Mathematics | LeanForth | Lean |
|---|---|---|
| for a type α with an addition i, a + b = b gives a + b = b (the sum uses i) | `Type implicit: α  α Add instance: i  α explicit: a  α explicit: b  a b +  b =  explicit: h  a b +  b =` with `:= by ' h by-exact` | `theorem li_through {α : Type} [i : Add α] (a b : α) (h : a + b = b) : a + b = b := by exact h` |
| with two additions i1, i2 on ℕ, a + a = a + a (the sum uses i2) | `Nat Add instance: i1  Nat Add instance: i2  Nat explicit: a  a a +  a a +  =` with `:= rfl` | `theorem li_two [i1 : Add Nat] [i2 : Add Nat] (a : Nat) : a + a = a + a := rfl` |
| for a proposition p with a decision d, decide p = decide p (both use d) | `Prop explicit: p  p Decidable instance: d  p Decidable.decide  p Decidable.decide =` with `:= by p Decidable.decide Eq.refl by-exact` | `theorem li_exact (p : Prop) [d : Decidable p] : decide p = decide p := by exact Eq.refl (decide p)` |

Not supported yet either (error 93,
exit 2): a local whose type is a pi whose body is a definition, such as
`(h : ∀ x, x ≠ b)` (Lean unfolds it under the binders to decide whether
it is a class), most often reached by `by-have` of a library lemma whose
statement is one, such as `' Nat.succ_ne_zero by-have` (`∀ n, n + 1 ≠ 0`),
which Lean accepts (plan row 9.4.8z12 (e) ports whnf under the binders).
An implementation-detail local is never a local instance, as in Lean.

Names are resolved when the text is read, so `0 by-iterate ' nonexistent
by-exact by-end` is error 1 (exit 4) where Lean accepts it, as
`iterate 0` expands to `skip`; `by-try` and the other blocks do the
same. Messages: Lean prints `@funext` in apply's 380 where LeanForth
prints `funext`, and `x.succ = x.succ` (field notation) where LeanForth
prints `Nat.succ x = Nat.succ x`; `IntCast Nat` where LeanForth prints
`@IntCast Nat` (125; likewise `HAdd Nat Nat Bool`), and the goal's type
under 110, which LeanForth leaves out.

### D.12 `by-simp`: simp with the default set

`by-simp` is Lean's plain `simp` on the main goal's target: the same
walk as `by-simp-only[ ]`, but with Lean's default simp set (every lemma
marked `@[simp]` in the library: 10,296 in Init) and its simprocs, read
from the library's elaboration data of format 4.1 (`leanforth check
--elab-data`, written by `ELAB_FORMAT=4.1 scripts/export-elab.sh`). It
closes the goal when it becomes `True`; nothing changed is Lean's error
500 "`simp` made no progress"; a goal left (`¬True` becomes `False`) stays
open, so the theorem ends with its unsolved goal.

| Form | Example |
|---|---|
| Mathematics | $\neg\neg(a = a)$ |
| LeanForth | `Nat explicit: a  a a = Not Not` proved by `by-simp` |
| Lean | `theorem t (a : Nat) : ¬¬(a = a) := by simp` |

```
theorem simp_not_not
  Nat explicit: a  a a = Not Not
:= by
  by-simp
end simp_not_not
```

`a = a` becomes `True` (`eq_self`), then `¬True` becomes `False`
(`not_true_eq_false`) and `¬False` becomes `True` (`not_false_eq_true`);
Lean's term is the same node for node
(`tests/front/tactics/simp-4/check.py`).

**Simprocs.** Lean's built-in simplification procedures of the default
set run where Lean runs them: the pre ones before a term's parts are
visited, the post ones after the lemmas. These compute:
- `reduceIte` and `reduceDIte`: `if c then t else e` (and its dependent
  form) whose condition simplifies to `True` or `False` becomes that
  branch, the condition simplified inside the same run (so
  `if 2 + 3 = 5 then a else b` becomes `a`);
- Nat's literal arithmetic: `+`, `*`, `-`, `/`, `%`, `^` (exponents up to
  256, as Lean), `Nat.gcd`, `&&&`, `|||`, `^^^`, `<<<`, `>>>`,
  `Nat.succ`, `==` and `!=` on numerals, and `<`, `>` decided (Lean's
  `evalPropStep`).

| Form | Example |
|---|---|
| Mathematics | $(\text{if True then } a \text{ else } b) = a$, $7 \cdot 6 + 2 = 44$ |
| LeanForth | `Nat explicit: a  Nat explicit: b  True a b ite a =` and `7 6 * 2 + 44 =`, each proved by `by-simp` |
| Lean | `theorem t (a b : Nat) : (if True then a else b) = a := by simp`, `theorem u : 7 * 6 + 2 = 44 := by simp` |

```
theorem simp_mul_add
  7 6 * 2 + 44 =
:= by
  by-simp
end simp_mul_add
```

`7 * 6` becomes `42` and `42 + 2` becomes `44` (`Nat.reduceMul`,
`Nat.reduceAdd`), then `44 = 44` becomes `True` (`eq_self`); Lean's term is
the same node for node (`tests/front/tactics/simp-4/simprocs.lf`).

Not supported yet (error 99, exit 2), never another route than Lean's:
- a step at which a simproc whose computation is not ported yet could
  fire: `reduceCtorEq` (`x + 1 = 0` would become `False`), Nat's
  `reduceBeqDiff`, `reduceBneDiff` and `reduceSubDiff` (`(x + 2) - 1`;
  `reduceLeDiff` and `reduceEqDiff` are ported since simp batch 6: `x + 2
  ≤ 5` becomes `x ≤ 3` and `x + 2 = 5` becomes `x = 3` with Lean's
  `Nat.Simproc` lemma, `tests/front/simp-init-cases/le_diff.lf`),
  `Nat.reduceDvd`, `Nat.reduceLog2`,
  the signed fixed-width types' `reduceDiv` and `reduceMod`, Int's
  `reduceTDiv`, `reduceTMod`, `reduceFDiv`, `reduceFMod`, `reduceBdiv`,
  `reduceDvd` and `reduceNatCast`, and the Fin, Char, String, BitVec,
  List and Array simprocs. Ported since simp batch 3 (A2): every other
  simproc of `UInt8` ... `UInt64`, `Int8` ... `Int64` (`(200 : Int8) =
  -56`, `Int8.toInt 127 = 127`, `(255 : UInt8) + 1 = 0`), `ISize.toInt`,
  `ISize.toNatClampNeg` and `USize.toNat` of a literal below `2^31`
  (`2^32`) with Lean's lemma and `decide` proof, and Int's arithmetic,
  comparisons, `bmod`, `^`, `natAbs`, `toNat`, `negSucc` and `ofNat` on
  literals (`src/front/simp/simprocs/fixed.fs`, `int.fs`). Every simproc of Init's default
  set has a row by its name in `src/front/simp/simprocs/guards.fs` (or is
  a port or a named guard), each read against Lean's body: a simproc that
  computes on literals answers 99 where every operand is written as a
  literal, and goes on as Lean does elsewhere (`a = 0`, `x + y` on Int);
  four answer 99 exactly where Lean's own test fires, reading values as
  Lean's `getNatValue?` and `getOfNatValue?` do (`src/front/num/lit-values.fs`):
  `BitVec.reduceOfNat` only when `v` is at least `2^n` in
  `BitVec.ofNat n v` (`BitVec.ofNat 8 300`, which Lean rewrites; `8 255`
  is already Lean's normal form and goes on), `List.reduceReplicate` when
  `n` in `List.replicate n x` is a numeral, whatever `x` is, and
  `ISize.toInt`/`ISize.toNatClampNeg` of a numeral below `2^31` (or the
  negation of one up to `2^31`);
  one that may fire on other operands answers 99 wherever its pattern
  matches (BitVec's `(x >>> i) >>> j` and `x <<< (i : BitVec n)`,
  the Array simprocs, `default : Char`); a simproc of
  another Lean, with no row, answers 99 wherever its pattern matches;
- a lemma the library's export lacks (a `_simp_N` helper, or a lemma of
  a module the export leaves out) reached in Lean's candidate order before
  the lemma that rewrites;
- a side condition whose nested simp reaches a step not ported (with
  the default set, `b ≤ a` meets `Std.le_refl._simp_1`, whose
  unification the front end cannot finish yet:
  `tests/front/tactics/simp-disch/u-default-set.lf`), a lemma
  whose recorded index keys are not its statement's (Lean's `no_index`),
  a projection or matcher head the set's names to unfold (`simp_unfold`)
  would reduce (its other names unfold as `simp [f]`'s, below);
- data without the default set (format 4, or none).

These limits meet ordinary goals with the small test slices (found by the done check of
2026-12-05): with `tests/front/simp-slice.ndjson`, `by-simp[ ' Nat.sub_add_cancel ' h ]`
on `a - b + b = a` answers 99 (the side condition above) where
`by-simp-only[ ' Nat.sub_add_cancel ' h ]` is accepted; with
`tests/front/eqns-slice.ndjson`, `by-simp[ ' Nat.pred ]` on
`Nat.pred (Nat.succ (Nat.succ n)) = Nat.succ n` and `by-simp[ ' Nat.add ]` on
`Nat.add n (Nat.succ m) = Nat.succ (Nat.add n m)` answer 99, where
`by-simp[ ' Nat.pred ]` on `Nat.pred (Nat.succ n) = n` and the `only` forms are accepted.

**Brackets and locations: `by-simp[ ]`, `at[ ]`.** `by-simp[ ' r1 .. ' rn ]`
is Lean's `simp [r1, .., rn]`: the default set with each rule added, in
order, after the lemmas the set holds under the same key (Lean inserts
bracket items into the default set, so a rule the set already holds, such
as `' Nat.add_zero`, changes nothing). The items are `by-simp-only[ ]`'s
(D.10): a theorem whose statement is an equation (or `↔`), a hypothesis,
and a hypothesis written `' h <-` used from right to left (Lean's `← h`).
`at[ h1 .. hk ]` simplifies those hypotheses instead of the target,
`at[ h |- ]` the hypotheses and the target, `at[ * ]` every hypothesis that
is a proposition nothing depends on and the target; after both forms
(`by-simp at[ h ]`, `by-simp[ ' r ] at[ h ]`). A hypothesis that becomes
`False` closes the goal; nothing changed anywhere is Lean's error 500.

On the small test slice (`tests/front/simp-slice.ndjson`, 194 of Init's
10,296 default lemmas, the others left out) a goal or hypothesis that simp
does not close outright, such as `h : a + 0 = b` becoming `h : a = b`,
answers 99, because a left-out lemma is reached; with Init's snapshot and
its format 4.1 data (`ELAB_FORMAT=4.1 scripts/export-elab.sh`) the same text
is accepted, and a goal simp cannot close is Lean's "unsolved goals" (89).

| Form | Example |
|---|---|
| Mathematics | from $h : a = b$, $a + 0 = b$; from $h_1 : a = b$ and $h_2 : a + 0 = b$, $h_2$ becomes True |
| LeanForth | `by-simp[ ' h ]`; `by-simp[ ' h1 ] at[ h2 ]` |
| Lean | `theorem t (a b : Nat) (h : a = b) : a + 0 = b := by simp [h]`; `simp [h1] at h2` |

```
theorem simp_br_hyp
  Nat explicit: a  Nat explicit: b  a b = explicit: h
  a 0 + b =
:= by
  by-simp[ ' h ]
end simp_br_hyp
```

`a + 0` becomes `a` (`Nat.add_zero`), `a` becomes `b` (`h`), and `b = b`
becomes `True` (`eq_self`); Lean's term is the same node for node
(`tests/front/tactics/simp-4/brackets.lf`, with `simp [← h]`, `simp at h`,
`at h ⊢`, `at *`, a hypothesis that becomes `False` and `simp [h1] at h2`).

A library theorem with `<-` or one that is no plain equation becomes
helper theorems `THM._simp_1_k` as in D.10, and `-' NAME` and `'*` work
as there; `-' Nat.add_zero` takes a lemma of the default set out
(simp family slice 1). Not supported yet in the brackets (99): a
simproc, a term and `↓`/`↑` items, and the cases D.10 lists; Lean's
errors 501, 502, 503 and 506 as in D.10.

**A definition in the brackets: `simp [f]`** (simp family slice 2). In
mathematics, "simplify, unfolding the definition of pred" turns
pred(succ n) into n. In `by-simp-only[ ]` and `by-simp[ ]`, a tick of a
library definition f is Lean's `simp [f]`, which adds what Lean's
`mkSimpEntryOfDeclToUnfold` adds:

- f's equation theorems (`f.eq_1`, `f.eq_2`, ..., realized in the file
  when the data says Lean does so on demand), the i-th at priority
  100 - i (past 100 equations: 1, and 0 for the last);
- f itself as a name to unfold, when f is not recursive or has smart
  unfolding (every structural recursion), or has no equations; a
  reducible definition or a projection function is only a name to
  unfold.

simp unfolds a name to unfold before it tries the rules (Lean's
`reduceStep`: not a partial application of a definition without smart
unfolding, never an irreducible one), with no proof; a match the
unfolding leaves is reduced when its discriminant is a constructor
(Lean's `simpMatch`). `-' f` takes both the name and, as `-' f.eq_k`,
each equation out; `' f` again puts them back.

| Form | Example |
|---|---|
| Mathematics | $\mathrm{pred}(\mathrm{succ}\ n) = n$, by the definition of pred |
| LeanForth | `n Nat.succ Nat.pred n =` proved by `by-simp-only[ ' Nat.pred ]` |
| Lean | `theorem s_pred (n : Nat) : Nat.pred (Nat.succ n) = n := by simp only [Nat.pred]` |

```text
theorem s_pred
  Nat explicit: n
  n Nat.succ Nat.pred n =
:= by
  by-simp-only[ ' Nat.pred ]
end s_pred
```

Every example of `tests/front/tactics/simp-unfold/simp-unfold.lf` (a
structural recursion `Nat.add`, `Nat.pow`, `bne` at a universe level,
`-' Nat.pred`, the same at a hypothesis) runs as

```console
$ bin/leanforth check --env tests/front/eqns-slice.ndjson \
    --elab-data tests/front/eqns-slice.elab.ndjson tests/front/tactics/simp-unfold/simp-unfold.lf
```

and its `check.py` compares each term with pinned Lean's node for node.
Errors: `' f <-` of a definition is Lean's 516 "Invalid \`←\` modifier:
\`f\` is a declaration name to be unfolded" (Lean's hint after it is not
printed); f and every equation erased leaves no progress, 500. A
definition of the LeanForth file is unfolded: its equation `dbl.eq_1` is
made as Lean makes it and tagged by inferDefEqAttr's comparison at
implicit transparency, which unfolds a class projection such as `n + n`
by isDefEqProjInst (`tests/front/tactics/simp-unfold/text-def.lf`). Not
supported yet: equations the export left out (99); a class projection named (`' BEq.beq`, which Lean
unfolds to the instance's field at instances transparency), a structure
projection, a matcher that does not reduce (Lean's `simpMatchCore` and
the splitter), `dsimp`'s names, a definition whose equations Lean gives as
none (`' PEmpty.elim`), 99. A helper theorem made later in the same proof
has Lean's name: the equation data says which constants Lean realizes in
the file for each definition, the matcher's splitter as well when Lean
splits a match (`' Nat.pred`: `unfold/counter.lf`'s `cnt4`, whose helper
is `cnt4._simp_1_4` as in Lean). With equation data written before
2026-12-04, which does not say so, or a definition whose moves the data
could not record (31 of Init's, such as `Array.binSearchAux`), such a
helper is not supported yet (99), never given another name than Lean's.

**Rules with a side condition: the discharger** (simp family slice 3a).
A rule may hold only under a condition: `Nat.sub_add_cancel : m ≤ n →
n - m + m = n` rewrites `a - b + b` to `a` only when `b ≤ a` holds. In
`by-simp-only[ ]` and `by-simp[ ]` such a rule, a library theorem or a
hypothesis `h : c → l = r` or `h : c → p` (also under `∀`), is used as
Lean's simp uses it: once its left side matches, each condition is handed
to Lean's default discharger, which
- simplifies the condition with the same rules (a nested simp); when it
  becomes `True`, its proof proves the condition (`of_eq_true`);
- closes an equation whose one side is still unknown by `rfl`;
- proves a hypothesis of the shape `x = 0 → False` (a `match`
  equation's "this case did not apply") by a hypothesis of the goal of
  that type, the newest first;
- goes at most two conditions deep (Lean's `maxDischargeDepth`, 2): a
  condition of a condition of a condition is not proved.

A condition it does not prove skips the rule, without an error (another
rule may still apply; nothing changed is 500). Lean does not use the
goal's other hypotheses for an ordinary condition: `h : b ≤ a` must be
in the brackets.

| Form | Example |
|---|---|
| Mathematics | from $h : b \le a$, $(a - b) + b = a$ |
| LeanForth | `Nat explicit: a  Nat explicit: b  b a ≤ explicit: h  a b - b + a =` proved by `by-simp-only[ ' Nat.sub_add_cancel ' h ]` |
| Lean | `theorem d_hyp (a b : Nat) (h : b ≤ a) : a - b + b = a := by simp only [Nat.sub_add_cancel, h]` |

```
theorem d_hyp
  Nat explicit: a Nat explicit: b
  b a ≤ explicit: h
  a b - b + a =
:= by
  by-simp-only[ ' Nat.sub_add_cancel ' h ]
end d_hyp
```

`a - b + b` matches `Nat.sub_add_cancel`'s left side; its condition
`b ≤ a` becomes `True` by `h`, so `a - b + b` becomes `a` and `a = a`
becomes `True`. In the file's `d_nested`, `a + c - a + a = a + c` by
`by-simp-only[ ' Nat.sub_add_cancel ' Nat.le_add_right ]`, the condition
is `a ≤ a + c`, which the nested simp proves by `Nat.le_add_right`; with hypotheses `h1 : p → q`,
`h2 : r → p` and `hr : r`, `by-simp-only[ ' h1 ' h2 ' hr ]` proves `q` two
conditions deep. Every example of
`tests/front/tactics/simp-disch/disch.lf` runs as

```console
$ bin/leanforth check --env tests/front/simp-slice.ndjson \
    --elab-data tests/front/simp-slice.elab.ndjson tests/front/tactics/simp-disch/disch.lf
```

and its `check.py` compares each term with pinned Lean's node for node,
with four wrong twins Lean refuses as LeanForth does (500: a condition in
the context only, one the nested simp cannot prove, no `rfl`, three
conditions deep). Not supported yet (99): an equation theorem's
hypothesis no hypothesis of the goal proves (Lean then tries `unifyEq?`),
and a nested simp that reaches a step not ported (the default set's
`Std.le_refl._simp_1` at `b ≤ a`).

**Dependent arguments.** Where Lean's simp runs `dsimp` (an argument
that is a type or that others depend on, a binder's domain, a term that is
no proposition), `by-simp` runs LeanForth's `dsimp` (D.17) with the simp
call's set: its `rfl` lemmas, dsimprocs and definitions to unfold. A case
D.17 lists as not supported yet is 99 here too, and so is an argument a
congruence theorem keeps fixed that `dsimp` changes (simp family slice 4).

**On all of Init.** `make reference-simp-init` (part of `make daily`) runs
Init's 640 one-line `simp` and `simp [..]` proofs (and `simpa`'s and
`simp_all`'s, D.15 and D.18) as LeanForth text against Init and pinned
Lean's re-run. On 2026-12-14 (batch 13) the run has 787 proofs: 715 are
accepted with Lean's term node for node with Init's equation layer
(`SIMP_INIT_EQNS=1`) and 546 without it, none with another term and none
rejected. Error 131 now means a function or sort coercion (`CoeFun`,
`CoeSort`), a monad lift (an expected type application that is no
proposition, from a type application), or elaboration data older than
format 4.4; a coercion such as `Nat` to `Int`, or `Nat` to `Option Nat`
(batch 14), is inserted as Lean inserts it. The breakdown that follows is
the older one of 2026-12-05 (simp family slice 4), when the run had 640
proofs: 587 of the 640 can be
written in LeanForth (53 cannot: chiefly a statement Lean prints so that it
reads as another, or an item `*` or a term in the brackets). With Init's
equation layer (`SIMP_INIT_EQNS=1`), each of the 587 ends in exactly one
way: 252 accepted with Lean's term node for node (none with another term);
279 answer 99, the largest reasons a lemma whose recorded keys are not its
statement's (Lean's `no_index`, 72), unification LeanForth does not do yet
(48), a simproc family of which only the guard is ported (43) and a
congruence not built yet (48 in all); and 56 stop at the statement, whose
elaboration needs a step not ported yet (a coercion, error 131; an instance
search, 117, 120 and 121; an implicit lambda, 133; another step, 139).
Without the layer (Init's export alone) 200 are accepted, 331 answer 99 (53
of them a lemma the export leaves out, 42 a definition without its
equations) and the same 56 stop at the statement
([first measurement](../development/measurements/simp-init-2026-11-26/README.md#the-harness-make-reference-simp-init-simp-group-4-pass-3)).
`simp only`'s and `simp`'s option `config[ ]` is not built yet (`**` in
the tables above); `simpa` is D.15's, `simp_rw` D.16's, `dsimp` D.17's,
`simp_all` D.18's.

---

### D.13 `by-calc[ ]`, `by-with-reducible` and its siblings

Small tactics 2 (plan row 9.4.8z12; `src/front/elab-calc.fs`, `src/front/tactics/calc.fs`,
`src/front/tactics/with-reducible.fs`). Every example below is a theorem of
`tests/front/tactics/batch-small-2/calc.lf` or `with-reducible.lf`, copied whole; `check.py`
there checks each one's term node for node against pinned Lean's twin
(`batch-small-2.lean`), so the files are the runnable form of this section.

**calc.** In mathematics, a = b = c gives a = c, and a = b ≤ c < d gives a < d: each link
is a relation, each one's left side the right side before it, and transitivity joins them.
Lean writes `calc a = b := h1` then `_ = c := h2`; LeanForth writes the pairs in one list,
the relation then its proof, `_` standing for the right side before it:

```text
theorem cc_mix
  Nat explicit: a  Nat explicit: b  Nat explicit: c  Nat explicit: d
  a b = explicit: h1  b c <= explicit: h2  c d < explicit: h3  a d <
:= by
  by-calc[ a b = ' h1  _ c <= ' h2  _ d < ' h3 ]
end cc_mix
```

```lean
theorem cc_mix (a b c d : Nat) (h1 : a = b) (h2 : b ≤ c) (h3 : c < d) : a < d := by
  calc a = b := h1
    _ ≤ c := h2
    _ < d := h3
```

The proof term is `Trans.trans` of the chain so far and each step, with the instance Lean's
search finds for each pair (here `instTransEq`, then `Nat.instTransLeLt`). The instances
searched are those of the elaboration data: the patterns slice holds `instTransEq`,
`instTransEq_1` and Nat's `Nat.instTransLe`, `Nat.instTransLt`, `Nat.instTransLeLt`,
`Nat.instTransLtLe`; another library's are its own data's. A chain shorter than the goal is
finished by a new goal (Lean's "extend with `_ ~ y`"), tagged `calc.step`:

```text
theorem cc_ext
  Nat explicit: a  Nat explicit: b  Nat explicit: c
  a b = explicit: h1  b c = explicit: h2  a c =
:= by
  by-calc[ a b = ' h1 ]
  ' h2 by-exact
end cc_ext
```

A proof `?_` is a new goal too (one alone keeps the main goal's tag; several are `calc_1`,
`calc_2`, ..). The new goals, the `?_` ones in order and `calc.step` last, come before the
goals that were open beside the main one, as Lean's `pushGoals` puts them: after
`by-constructor` on `a = d ∧ d = d`, a calc with two `?_` and a last step leaves `calc_1`,
`calc_2`, `calc.step`, then `right` (pinned Lean's `trace_state`, 2026-11-26;
`cc_order` in `calc.lf`). Limits: a first step written alone (Lean's `calc a` for `a = _ := rfl`) has
no form, so an odd count is 99; a later step that is `_` alone is 99; a chain whose type is
not the goal's and cannot be extended is 131 (Lean looks for a coercion, then reports both
sides: not ported); a proof whose type is not its step's is Lean's "type mismatch" (221)
once the coercion search finds none, on Init (131 on data with no `CoeT`, as the test
slice of `batch-small-2`). Steps are a loop, not nested: 300 steps check in
22 s (2026-11-26), and Lean takes 1,000.

**with_reducible.** Definitional unfolding at a chosen transparency: `by-with-reducible ...
by-end` runs its tactics unfolding only reducible definitions, so `Nat.pred (Nat.succ a) =
b` no longer fits the goal `a = b` (Lean's "Type mismatch", 96), which `exact` at the
default transparency accepts:

```text
theorem wr_try
  Nat explicit: a  Nat explicit: b  a Nat.succ Nat.pred b = explicit: h  a b =
:= by
  by-try by-with-reducible ' h by-exact by-end by-end
  ' h by-exact
end wr_try
```

```lean
theorem wr_try (a b : Nat) (h : Nat.pred (Nat.succ a) = b) : a = b := by
  try with_reducible exact h
  exact h
```

The block runs on the goals as they are (no focus, no `done`); a block inside it inherits
its transparency; when a step fails, the transparency before the block is back, so the
`exact` after `try` above runs at the default again. `by-with-reducible-and-instances`
(instances unfold too) and `by-with-unfolding-all` (every definition) are the same blocks
at another transparency; at instances transparency an elaboration that needs an instance
unfolded is not supported yet (139, `u-wr-inst.lf`). rw's own closing `rfl` runs at
reducible as Lean's `with_reducible rfl` does, its `exact Iff.rfl` included, so `by-rw[ ' h ]`
leaves `Nat.pred (Nat.succ b) = b ↔ b = b` open (Lean's "unsolved goals", 89), inside a
`by-with-unfolding-all` block too (`w-rw-iff.lf`, `w-rw-all.lf`). Depth: each block weighs 2 units of the 240 (D.2): 118 nested are supported,
Lean takes 167.

### D.14 `by-unfold`, `by-unfold[ ]`

Simp family slice 2 (plan row 9.4.8z19; `src/front/tactics/unfold.fs` over
`src/front/meta-tactic/unfold.fs`, `delta.fs` and `src/front/transform.fs`). Every example
below is a theorem of `tests/front/tactics/unfold/unfold.lf`, copied whole; `check.py` there
checks each one's term node for node against pinned Lean's twin (`unfold.lean`), against the
equation slice (`tests/front/eqns-slice.ndjson` and its format-4.2 data,
`tests/front/eqns-slice.elab.ndjson`), so the file is the runnable form of this section:

```console
$ bin/leanforth check --env tests/front/eqns-slice.ndjson \
    --elab-data tests/front/eqns-slice.elab.ndjson tests/front/tactics/unfold/unfold.lf
...
uf_target: accepted; axioms: none
```

In mathematics, "by the definition of dbl" replaces dbl(n) by n + n. `' dbl by-unfold` does
that in the goal, `at[ k ]` in the hypothesis k, `at[ k |- ]` in both:

```text
def dbl
  Nat explicit: n
  Nat
:= n n +
end dbl

theorem uf_at
  Nat explicit: n  Nat explicit: m
  ' dbl n $ m = explicit: k
  n n + m =
:= by
  ' dbl by-unfold at[ k ]
  ' k by-exact
end uf_at
```

```lean
def dbl (n : Nat) : Nat := n + n
theorem uf_at (n m : Nat) (k : dbl n = m) : n + n = m := by
  unfold dbl at k
  exact k
```

The goal is changed definitionally, with no proof of its own: at the goal the new one is
wrapped in `id` of the old type (Lean's `replaceTargetDefEq`), at a hypothesis the
hypothesis is replaced (`replaceLocalDeclDefEq`). `by-unfold[ ' dbl ' tpl ]` unfolds each
name in order (`uf_two`); a library definition unfolds at its occurrence's universe level and
arguments (`' bne by-unfold`, `uf_lib`). A let variable is unfolded to its value (Lean's
`zetaDelta`):

```text
theorem uf_let
  Nat explicit: n  Nat explicit: m
  n m + n m + =
:= by
  Nat n m + by-let: x
  x n m + = by-show
  ' x by-unfold
  by-rfl
end uf_let
```

```lean
theorem uf_let (n m : Nat) : n + m = n + m := by
  let x : Nat := n + m
  show x = n + m
  unfold x
  rfl
```

A recursive definition of the library is unfolded as Lean does it: not by its value (a
recursor or well-founded fixed point) but by rewriting with its `eq_def` equation through
simp, then reducing the matcher the equation leaves where its discriminant is a constructor.
So is a definition that is not recursive but whose `eq_def` the library already holds
(`Int.natAbs`, whose `Int.natAbs.eq_def` Init made: `unfold.lf`'s `uf_eq_def`, where
`Int.natAbs (Int.ofNat n) = n` becomes `n = n`); any other is unfolded by its value. The
equation is realized in the user's file when the data says Lean does so on demand
(`src/front/eqns.fs`), once per theorem, moving the helper counter as Lean's `realizeConst`
does, so a helper `simp` makes after it has Lean's name (`unfold/counter.lf`: after
`' Nat.add by-unfold at[ h ]` the next helper is `THM._simp_1_2`, after
`by-simp-only[ ' Nat.add ] at[ h ]`, which realizes `eq_def`, `eq_1` and `eq_2`,
`THM._simp_1_4`; a constant another realization brought, as the splitter of `Nat.pow`'s
match that its `eq_def` brings, moves nothing when realized again: `counter.lf`'s
`brought`), and the change has a proof (`Eq.mpr` at the goal, `Eq.mp` at a
hypothesis) unless the equation is an `rfl` theorem, Lean's term node for node:

```text
theorem uf_rec_at
  Nat explicit: n  Nat explicit: m
  n Nat.zero Nat.add m = explicit: k
  n m =
:= by
  ' Nat.add by-unfold at[ k ]
  ' k by-exact
end uf_rec_at
```

```lean
theorem uf_rec_at (n m : Nat) (k : Nat.add n Nat.zero = m) : n = m := by
  unfold Nat.add at k
  exact k
```

`Nat.add n Nat.zero` becomes the equation's match on `Nat.zero`, which reduces to `n`;
`Nat.add n n` (`uf_rec`) keeps its match, since `n` is no constructor.

Errors, each Lean's message (the wrong twins `w-*.lf` and `unfold-wrong.lean`): nothing to
unfold at a place, 507 "Tactic \`unfold\` failed to unfold \`dbl\` in" with the term (a
constructor's or a theorem's name too, which have no value to put in); a local with no value
(a binder, a `by-have:`'s name), 508 "Tactic \`unfold\` failed: Local variable \`n\` has no
definition". Not supported yet: a definition whose equation data the export left out
(whether it has an `eq_def` is not known; `x-left.lf`), or data that names no `eq_def` for a
recursive definition or one whose `eq_def` the library holds (data written before
2026-12-04), 93, never treated as having none; a
term that is no constant or local (Lean's "is not a global or local constant"), `at[ * ]`
and `<-` in the list, 99. A definition of the LeanForth file is never recursive (LeanForth's
text has no recursive `def`), so it always unfolds by its value. Size: each place is one
pass over its type, with no recursion (`transform.fs` keeps its own stack of 384 frames, 93
past it; Lean's `Core.transform` recurses on the native stack); a recursive definition's
rewrite is one simp run, with simp's own step limit.

### D.15 `by-simpa`, `by-simpa[ ]`, `by-simpa-only[ ]` and their `using` forms

Simp family slice 3c (plan row 9.4.8z19; `src/front/tactics/simpa.fs`, a port of Lean
4.35.0's `evalSimpaCore`, `Elab/Tactic/Simpa.lean`). `simpa` simplifies the goal and a
hypothesis the same way, then closes the goal with the hypothesis. Its six spellings:

| Lean | LeanForth |
|---|---|
| `simpa` ; `simpa [r1, r2]` ; `simpa only [r1, r2]` | `by-simpa` ; `by-simpa[ ' r1 ' r2 ]` ; `by-simpa-only[ ' r1 ' r2 ]` |
| `simpa using e` ; `simpa [r1] using e` ; `simpa only [r1] using e` | `e by-simpa-using` ; `e by-simpa-using[ ' r1 ]` ; `e by-simpa-only-using[ ' r1 ]` |

The term `e` comes first, as every value before a tactic word does (`' h` for a hypothesis,
`' f ' a $ ' b $` for an application). The brackets take simp's items (`<-`, `-' NAME`, `'*`,
D.10) and no `at[ ]`: Lean's `simpa` has no location. Every example below is a theorem of
`tests/front/tactics/simpa/simpa.lf`, copied whole; `check.py` there checks each one's term node
for node against pinned Lean's twin (`simpa.lean`), against simp's slice of Init:

```console
$ bin/leanforth check --env tests/front/simp-slice.ndjson \
    --elab-data tests/front/simp-slice.elab.ndjson tests/front/tactics/simpa/simpa.lf
...
sa_and_true: accepted; axioms: propext
```

In mathematics: from h : p ∧ True, conclude p, "simplifying both sides". With `using h`, the
target is simplified first (here `p` stays `p`), then a copy of `h`, and the two must then be
the same type at reducible transparency:

```text
theorem sa_and_true
  Prop explicit: p  p True ∧ explicit: h
  p
:= by
  ' h by-simpa-using
end sa_and_true
```

```lean
theorem sa_and_true (p : Prop) (h : p ∧ True) : p := by simpa using h
```

The proof both make is `Eq.mp (and_true p) h`. Without `using`, a hypothesis named `this` is
simplified too, and the goal is closed by a hypothesis whose type matches (Lean's
`MVarId.assumption`):

```text
theorem sa_assumption
  Prop explicit: p  p explicit: hp
  p True ∧
:= by
  by-simpa
end sa_assumption
```

```lean
theorem sa_assumption (p : Prop) (hp : p) : p ∧ True := by simpa
```

**Field notation and applications after `by-simpa-using`.** LeanForth has no field notation.
Lean's `h.symm`, for `h : a = b`, is the theorem `Eq.symm` applied to `h`, so it is written
as an application: the explicit argument first, then the constant, `' h Eq.symm` (or
`h Eq.symm`: a hypothesis whose type is no function takes no value, so `' h` and `h` are the
same here). `h.1` and `h.left`, for `h : a ∧ b`, are `And.left h`, written `h And.left`;
`h.mp hp`, for `h : a ↔ b`, is `h hp Iff.mp`. An application `f a b` is written with its
explicit arguments first, then the function: `a b f` when `f`'s type as written takes exactly
those (as `Iff.mp`'s does), otherwise with a tick, `' f a $ b $` (`' f` is `f` unapplied,
each `$` gives it one more argument: A, "A function variable takes its arguments"); in
both, the implicit arguments are found as Lean finds them. In mathematics: from h : q = (p ∧ True),
conclude p = q, by reading h backwards (q = p ∧ True gives p ∧ True = q) and simplifying
both sides (p ∧ True is p):

```text
theorem sa_symm
  Prop explicit: p Prop explicit: q  q p True ∧ = explicit: h
  p q =
:= by
  ' h Eq.symm by-simpa-using
end sa_symm
```

```lean
theorem sa_symm (p q : Prop) (h : q = (p ∧ True)) : p = q := by simpa using h.symm
```

An application: from h : p ↔ (q ∧ True) and hp : p, h's forward direction gives q ∧ True,
which simplifies to q:

```text
theorem sa_app
  Prop explicit: p Prop explicit: q  p q True ∧ ↔ explicit: h  p explicit: hp
  q
:= by
  h hp Iff.mp by-simpa-using
end sa_app
```

```lean
theorem sa_app (p q : Prop) (h : p ↔ q ∧ True) (hp : p) : q := by simpa using Iff.mp h hp
```

Both terms are Lean's node for node (`sa_app`'s is `Eq.mp (and_true q) (Iff.mp h hp)`), and
so is `sa_proj`'s, `h And.left by-simpa-using` for Lean's `simpa using h.1`. This is how
`make reference-simp-init` writes Init's simpa proofs (`tests/front/simp-init.lean`: the
term elaborated by Lean, printed in this form, and read back by Lean, which must give the
same term). LeanForth has no named arguments (`(c := 1)`); where this form drops one, the
harness writes the term ascribed with its type, `e T :` (Lean's `(e : T)`), when Lean reads
`(e : T)` back to the same term (the type fixes the argument), and otherwise writes nothing.

The other twins of the file: an rfl lemma at `h` (the term is `h` itself) and at the target
(`id`), rules and `only`, `this`, a target simp closes alone (then `e` is never elaborated,
as in Lean, but its names must still be known: see the differences below), `h` or `this`
simplified to `False` (which closes any goal), a term that is no local
(`' And.intro ' hp $ ' True.intro $ by-simpa-using`), and a mismatch under `by-try`, rolled
back (`sa_try`).

Errors, each Lean's message (the wrong twins `w-*.lf` and `simpa-wrong.lean`): the simplified
`e` does not fit the simplified target, 517 "Type mismatch: After simplification, term" with
`e`, its type and the target (also when the two agree only by unfolding a definition, which
reducible transparency does not do); no hypothesis closes the goal without `using`, 381
"Tactic \`assumption\` failed" with the goal; `e` leaving a metavariable it made unassigned
(`' And.left _ $ by-simpa-using`), 95 at the step (`w-hole.lf`: Lean names the argument,
"don't know how to synthesize implicit argument \`b\`", LeanForth says the term leaves a
metavariable unassigned); `e` holding the goal itself, 220 (not reachable from LeanForth
text).

Where LeanForth differs from Lean (each fails closed or prints the same error differently):

- `e`'s names are looked up when the text is read, before any tactic runs, so an unknown
  name is error 1 even when simp closes the target alone and Lean, which then never
  elaborates `e`, accepts (`' foo by-simpa-using` on `a = a`).
- The printed types of an error, whose code and first line are Lean's: a structure built by
  a constructor Lean prints as `⟨..⟩`, LeanForth as the application, and a term in field
  notation (`Eq.symm h`, `h.mp hp`, `h.left`) LeanForth prints as the application with its
  implicit arguments (`@Eq.symm Prop q r h`, `Iff.mp p (q ∧ True) h hp`, `And.left q (p ∧
  True) h`: the wrong twins `w-symm.lf`, `w-app.lf`, `w-proj.lf`). Lean prints the two
  types of a 517 with `@` where only implicit arguments differ, LeanForth plainly; and
  LeanForth prints `@id Prop p` where Lean prints `id p` (a 517 whose target is `id p`),
  the other way round. A non-dependent
  `∀` LeanForth may print as Lean does not: `∀ (a : True), q` where Lean prints `True → q`
  (h's type in a 517), and `Nat → True` where Lean prints `∀ (n : Nat), True` (an
  unsolved goal, 89). The printer is not changed for these.

Not supported yet (99): an `h` whose simplified type starts with an implicit `∀`
(Lean applies it to new metavariables), and every case `by-simp` does not support (the
default set's Nat simprocs at an equation of two variables, for one). Not ported: Lean's
`unnecessarySimpa` linter (a warning; the proof is the same), `simpa?`, `simpa!`, `using!`,
`config[ ]` and the discharger option.

### D.16 `by-simp-rw[ ]`

Simp family slice 3c (plan row 9.4.8z19; `src/front/tactics/simp-rw.fs`, a port of Mathlib's
`simp_rw`, `Mathlib/Tactic/SimpRw.lean`, of the Mathlib built for Lean 4.35.0).
`by-simp-rw[ ' r1 .. ' rn ]` rewrites with each rule in turn, as `by-rw[ ]` does, but uses
each rule as `simp only` does: everywhere it applies, again and again, also under binders
(`∀ x, ..`, `∃ x, ..`, `fun x => ..`). The steps, on the main goal alone (Lean's `focus`):

1. `simp only` with no rule at the location (it may close the goal or tidy it with `eq_self`
   and `iff_self`), with no error when nothing changes;
2. then for each rule in order, `simp only [r]` at the location (`simp only [← r]` for a rule
   written with `<-`), with every error of `by-simp-only[ ]` (D.10): a rule that changes
   nothing is error 500.

`at[ h ]` (and `at[ h |- ]`, `at[ * ]`) works as `by-simp-only[ ]`'s; each step finds `h` again
in the goal the step before left. Every example below is a theorem of
`tests/front/tactics/simp-rw/simp-rw.lf`, copied whole; `check.py` there checks each one's term
node for node against pinned Lean's twin (`simp-rw.lean`, which copies Mathlib's two
definitions so that it needs no Mathlib; Mathlib's own `simp_rw` gives the same terms):

```console
$ bin/leanforth check --env tests/front/simp-slice.ndjson \
    --elab-data tests/front/simp-slice.elab.ndjson tests/front/tactics/simp-rw/simp-rw.lf
...
sr_order: accepted; axioms: none
```

In mathematics: from q = r and p = q, the claim p ∧ q is first rewritten with q = r (giving
p ∧ r), then with p = q (giving q ∧ r). The order matters: `simp only` with both rules
rewrites until neither applies and gives r ∧ r (`sr_order_only` in the same file):

```text
theorem sr_order
  Prop explicit: p Prop explicit: q Prop explicit: r  q r = explicit: h1  p q = explicit: h2
  q explicit: hq  r explicit: hr
  p q ∧
:= by
  by-simp-rw[ ' h1 ' h2 ]
  ' And.intro ' hq $ ' hr $ by-exact
end sr_order
```

```lean
theorem sr_order (p q r : Prop) (h1 : q = r) (h2 : p = q) (hq : q) (hr : r) : p ∧ q := by
  simp_rw [h1, h2]
  exact And.intro hq hr
```

Under a binder: from ∀ n, (n + 0 = 0 → False) to ∀ n, (n = 0 → False), which `by-rw[ ]`
cannot do (the `n` is bound, and `rw` rewrites no term that mentions a bound variable):

```text
theorem sr_binder_target
  Nat explicit: n  n 0 = False ->  ∀ explicit: h
  Nat explicit: n  n 0 + 0 = False ->  ∀
:= by
  by-simp-rw[ ' Nat.add_zero ]
  by-intro: n
  by-intro: hn
  ' h ' n $ ' hn $ by-exact
end sr_binder_target
```

```lean
theorem sr_binder_target (h : ∀ n : Nat, n = 0 → False) : ∀ n : Nat, n + 0 = 0 → False := by
  simp_rw [Nat.add_zero]
  intro n
  intro hn
  exact h n hn
```

The other twins of the file: a rule right to left (`' h1 <-`), two rules at one hypothesis
(`at[ h ]`), a rule at every hypothesis and the target (`at[ * ]`, `sr_at_star`), a last rule
that closes the goal, and a step that fails under `by-try` (`sr_try`: the whole step is
rolled back, also the rules that had already rewritten).

Errors, each Lean's message (the wrong twins `w-*.lf` and `simp-rw-wrong.lean`): a rule that
changes nothing, at the target or at a hypothesis, 500 "\`simp\` made no progress" (also when
another order would have worked: `simp_rw [h1, h2]` where `h1` finds nothing until `h2` has
run); the goal closed before a rule is used, 90 "No goals to be solved" (Lean's `focus` leaves
no goal for the rule). Lean reports both at the rule, LeanForth at `by-simp-rw[`. `-' NAME` and
`'*` are `simp`'s items, not `simp_rw`'s: 83. Not supported yet (99): every case
`by-simp-only[ ]` does not support, among them a variable's function under a binder
(`∀ n, f (n + 0) = 0`) and a hypothesis with a `∀` in its type that the first `simp only`
leaves as it is (`at[ h ]` with `h : ∀ n, n + 0 = 0 → False`: the check that the type is
unchanged, Lean's `Expr.equal`, is not supported yet for terms with binders); and `config[ ]`.

### D.17 `by-dsimp`, `by-dsimp[ ]`, `by-dsimp-only[ ]`

Simp family slice 4 (plan row 9.4.8z19; `src/front/tactics/dsimp.fs`, `lf-goal-dsimp` of
`src/front/simp/goal.fs` and `lf-dsimp` of `src/front/simp/dsimp.fs`, ports of Lean's
`evalDSimp`, `dsimpGoal` and `dsimpImpl`, `Lean/Elab/Tactic/Simp.lean` and
`Lean/Meta/Tactic/Simp/Main.lean`). `dsimp` simplifies by definitional steps alone: rules that
hold by `rfl` (an `rfl` simp lemma such as `Nat.add_zero : n + 0 = n`), dsimprocs (simprocs
that need no proof, such as `Nat.reduceAdd`, which makes `2 + 3` the numeral `5`), definitions
named to unfold, and Lean's own reductions: beta, a structure's projection of a constructor, a
`match` on a constructor, a raw literal made a numeral. Each step holds by definition, so no
proof is built: the new type simply replaces the old one (the target's proof is the same goal
under `id`; a hypothesis keeps its name).

| LeanForth | Lean | Rules |
| --- | --- | --- |
| `by-dsimp` | `dsimp` | the default simp set's `rfl` lemmas and dsimprocs |
| `by-dsimp[ ' r .. ]` | `dsimp [r, ..]` | those and the rules |
| `by-dsimp-only[ ' r .. ]` | `dsimp only [r, ..]` | the rules alone |

A rule is a theorem, used when it holds by `rfl` (Lean's dsimp skips any other: `dsimp only
[Nat.add_comm]` makes no progress), or a definition, which is unfolded alone, without its
equation lemmas: `' Nat.pred` is `dsimp only [Nat.pred]` (D.12's `simp only [Nat.pred]` uses
the equations). The other items are `by-simp[ ]`'s (D.12), except `'*`, which is no item
(dsimp's syntax has none, as `simp_all`'s, D.18): error 515 "unexpected token '*'; expected
']'", wherever it stands in the brackets. `at[ h ]`, `at[ h |- ]` and `at[ * ]` name the
places as `by-simp-only[ ]`'s do, except for a hypothesis another local depends on, which
LeanForth does not support yet (99, below). At each place, in order (the hypotheses, then the
target):

- a hypothesis that becomes `False` closes the goal (`False.elim`);
- a target that becomes `True` is closed by `True.intro`; a target `a = b` whose sides are
  definitionally equal with reducible definitions alone is closed by `Eq.refl a`, also when
  dsimp changed nothing (`a = a` by `by-dsimp-only[ ]`);
- any other new type replaces the old one.

Nothing changed and no goal closed: error 514 "\`dsimp\` made no progress", as Lean says it.
Every example below is a theorem of `tests/front/tactics/dsimp/dsimp.lf`, copied whole;
`check.py` there checks each one's term node for node against pinned Lean's twin
(`dsimp.lean`), and the wrong twins (`w-*.lf`, `dsimp-wrong.lean`) against Lean's errors:

```console
$ bin/leanforth check --env tests/front/simp-slice.ndjson \
    --elab-data tests/front/simp-slice.elab.ndjson tests/front/tactics/dsimp/dsimp.lf
...
ds_at: accepted; axioms: none
...
ds_unfold: accepted; axioms: none
```

In mathematics: from h : a + 0 = b, prove a = b. Since a + 0 is a by the definition of
addition (n + 0 = n is `Nat.add_zero`, proved by `rfl`), h already says a = b; dsimp rewrites
h's type to a = b without a proof step, and h proves the goal:

```text
theorem ds_at
  Nat explicit: a Nat explicit: b  a 0 + b = explicit: h
  a b =
:= by
  by-dsimp-only[ ' Nat.add_zero ] at[ h ]
  ' h by-exact
end ds_at
```

```lean
theorem ds_at (a b : Nat) (h : a + 0 = b) : a = b := by
  dsimp only [Nat.add_zero] at h
  exact h
```

Unfolding a definition: pred(a + 1) = a, because pred is defined by cases (pred 0 = 0 and
pred (n + 1) = n). dsimp unfolds `Nat.pred` to its `match`, the `match` on a + 1 takes its
second case, and the target becomes a = a, closed by `Eq.refl`:

```text
theorem ds_unfold
  Nat explicit: a
  ' Nat.pred a 1 + $  a  =
:= by
  by-dsimp-only[ ' Nat.pred ]
end ds_unfold
```

```lean
theorem ds_unfold (a : Nat) : Nat.pred (a + 1) = a := by dsimp only [Nat.pred]
```

The other twins of the file: an `Eq` closed by `Eq.refl` with nothing changed, `at[ h |- ]`,
a target changed and then closed by a hypothesis, a hypothesis `False`, a target `True`, a
projection `(a, b).1` reduced to `a`, no eta (`fun x => Nat.succ x` stays, and its sides are
defeq), and the default set's `Nat.reduceAdd` making `x : Fin (2 + 3)` into `x : Fin 5`
(`by-dsimp at[ x ]`, with `by-dsimp[ ' Nat.add_zero ]` the same with a rule).

Errors, each Lean's message: nothing changed and no goal closed, 514 (a rule that holds by
no `rfl`; a target `False` or a hypothesis `q` that stays as it is; `fun x => Nat.succ x =
Nat.pred`, unchanged and not defeq; `x : Fin 5` under `by-dsimp`); a proof that ends after a
change that does not close the goal leaves it open: 89 "unsolved goals" with the goal
(`w-unsolved.lf`, `w-proj.lf`, `w-unfold.lf`); `'*` in brackets, 515 (`w-star.lf`). Not
supported yet (99): a lemma of the default set that the export left out and that could match
(LeanForth cannot know whether it holds by `rfl`): with the simp slice of Init (its default
set holds such lemmas for `=`, `→`, `≤`, `<` and `==`), `by-dsimp at[ h ]` with
`h : a = 2 + 3` (`u-default-eq.lf`; `by-dsimp-only[ ]` is not affected), and so with that
slice plain `by-dsimp` and `by-dsimp[ ' Nat.add_zero ]` on any goal or hypothesis that is an
equation of natural numbers (`4 + 3 = 7` too) answer 99, while `by-dsimp at[ x ]` with
`x : Fin (4 + 3)` is accepted; a hypothesis that
changes while another local depends on it (`x : Fin (n + 0)` and `h : x.val + 0 = 0`,
`by-dsimp-only[ ' Nat.add_zero ] at[ x h ]`: Lean's `replaceLocalDeclDefEq` changes x's
type in place, which LeanForth does not port for that case yet); a `let` (Lean's zeta), a
`let` variable, an annotation node, a beta step whose function an annotation hides, a recursor or
quotient to reduce (a `match` reduces), a class projection (Lean unfolds the instance), an
application of a local function, a rule with a side condition (dsimp's discharger), a term
needing more reduction steps than LeanForth's bound, and `config[ ]`.

### D.18 `by-simp-all`, `by-simp-all[ ]`, `by-simp-all-only[ ]`

Simp family slice 4 (plan row 9.4.8z19; `src/front/tactics/simp-all.fs` and `lf-goal-simp-all`
of `src/front/simp/simp-all.fs`, ports of Lean's `evalSimpAll`, `Lean/Elab/Tactic/Simp.lean`,
and `SimpAll.main`, `Lean/Meta/Tactic/Simp/SimpAll.lean`). `simp_all` simplifies every
hypothesis with all the others and the target with all of them, until nothing changes: each
proposition hypothesis is a rule, and each hypothesis nothing else depends on is simplified in
turn, its own rule left out for its own step.

| LeanForth | Lean | Rules |
| --- | --- | --- |
| `by-simp-all` | `simp_all` | the default simp set and the hypotheses |
| `by-simp-all[ ' r .. ]` | `simp_all [r, ..]` | those and the rules |
| `by-simp-all-only[ ' r .. ]` | `simp_all only [r, ..]` | the rules, `eq_self`, `iff_self` and the hypotheses |

The items are `by-simp[ ]`'s (D.12), with two differences, both Lean's: `-' h` takes a
hypothesis out without `'*` (it is then neither a rule nor simplified), and `'*` is no item
(`simp_all`'s syntax has none): error 515 "unexpected token '*'; expected ']'". There is no
`at[ ]` (453). A round, as Lean's:

- each hypothesis in context order, simplified with the rules as they stand; a hypothesis that
  becomes `False` closes the goal (`False.elim`); one whose type changed gets its new type and
  proof, and its new type replaces its old rule (the next hypotheses use it);
- then the target, closed when it becomes `True`;
- another round while the last one changed something.

At the end every hypothesis that became `True` is removed, and from the first changed
hypothesis on, each one (changed or not) is put back under its name, so the context keeps its
order. Nothing changed and no goal closed: error 509 "simp_all made no progress", as Lean
says it. Every example below is a theorem of `tests/front/tactics/simp-all/simp-all.lf`, copied
whole; `check.py` there checks each one's term node for node against pinned Lean's twin
(`simp-all.lean`), and the wrong twins (`w-*.lf`, `simp-all-wrong.lean`) against Lean's errors:

```console
$ bin/leanforth check --env tests/front/simp-slice.ndjson \
    --elab-data tests/front/simp-slice.elab.ndjson tests/front/tactics/simp-all/simp-all.lf
...
sa_p2: accepted; axioms: propext
...
sa_late: accepted; axioms: propext
...
```

In mathematics: from h1 : a = b and h2 : b = 3, prove a = 3. h2 rewrites h1 to a = 3; h1, now
a = 3, rewrites the target to 3 = 3, which is true:

```text
theorem sa_p2
  Nat explicit: a Nat explicit: b  a b = explicit: h1  b 3 = explicit: h2
  a 3 =
:= by
  by-simp-all-only[ ]
end sa_p2
```

```lean
theorem sa_p2 (a b : Nat) (h1 : a = b) (h2 : b = 3) : a = 3 := by simp_all only
```

The other twins of the file: a hypothesis that closes the target; rules in brackets; a
hypothesis that becomes `False` (`sa_false`), or is `False` from the start; one that becomes
`True` and is removed; two hypotheses that rewrite each other; a hypothesis named in brackets
(`' h`: the same rule as `simp_all`'s own, left out in h's own step); a goal left open and
closed by the next step; the default set with and without rules; a hypothesis that becomes
`False` only in the second round, after the target changed (`sa_late`); a changed
hypothesis whose old rule must no longer be used (`sa_rhs`); and, as in Lean, the rule of a
hypothesis's earlier change kept after it changes again (Lean takes out only the hypothesis's
own rule, `SimpAll.lean:100`): in `sa_stale_close` (h1 : p ∧ a + 0 = b, h2 : b + 0 = c,
target a = c), the rules of h1's first change (p = True and a = b) stay in the set after h1
changes again and are used in the later rounds, with Lean's term node for node.

Errors, each Lean's message: nothing changed and no goal closed, 509 (also when `-' h` takes
out the only rule that would change something); a proof that ends with the goal open leaves
it: 89 "unsolved goals" with the goal, the hypotheses in Lean's order (`w-order.lf`) and one
that became `True` gone (`w-true.lf`), also by such a kept rule (`w-stale.lf`); `'*` in
brackets, 515. Not supported yet (99): what `simp_all`'s contextual simplification adds a
rule for, a binder over a proof (`∀ h : p, ..`) and an arrow between two propositions
(`h : a + 0 = a → p`, `u-arrow.lf`, which Lean accepts); a run still changing something after
1000 rounds (Lean's loop has no bound of its own and stops only at `maxHeartbeats`, which
LeanForth does not count); and every case `by-simp` refuses (D.12): with the simp slice,
`by-simp-all[ ' Nat.add_zero ]` with `h : a + 0 = b` and the goal `b = a` answers 99, which
Lean accepts.

**On all of Init.** `make reference-simp-init` (part of `make daily`) runs Init's 121 one-line
`simp_all` proofs as LeanForth text too, beside `simp`'s (2026-12-05): 118 can be written
(3 cannot). With Init's equation layer (`SIMP_INIT_EQNS=1`) each of the 118 ends in exactly one
way: 96 accepted with pinned Lean's term node for node (none with another term); 15 answer 99
(10 for unification LeanForth does not do yet, 2 for the contextual arrow above, 2 for a lemma
whose recorded keys are not its statement's, Lean's `no_index`, 1 for a congruence not built
yet); and 7 stop at the statement, whose elaboration needs a step not ported yet (D.12). Without
the layer 65 are accepted, 46 answer 99 (33 a lemma the export leaves out, 10 unification, 2
the contextual arrow, 1 congruence) and the same 7 stop at the statement.

---

## E. Vocabulary tools

There are no LeanForth words that list or look up words, names or
namespaces (grepped in `src/author/`, `src/front/` and `src/cli/` on
2026-11-15; none found). What exists:

| Tool | Stack comment | Function |
| --- | --- | --- |
| `EXPRESSION #check` | `( v -- )` | the type of a term, which finds what a name means (section A) |
| `namespace`, `open` | `( -- )` | change which names a short name means |
| `leanforth print --lf EXPORT` | command line | write a Lean export as one LeanForth text, to see the words and names |
| `lf-words`, `lf-locals`, `lf-consts` | Forth wordlists | the search order while a file runs; inspect from Forth (`src/author/groups.fs`) |
| `**` a command that lists words, a namespace's names, or a constant's signature (`Nat.zero #check` printing a signature is error 137) | | not designed as a word yet; signature form in [FE2_TERMS.md §2.2](../design/FE2_TERMS.md) (`#check` with `' NAME`) |

A name is Lean's own: the word `Nat.add_succ` exists for a library constant
when `--env` provides it; a word of that name is made for each name of the
text before its line runs. Errors 1 (unknown name), 26 (unknown namespace)
and 38 (unknown constant) say when a name is not found.

```text
\ tests/front/s1-now.lf
Nat.zero Eq.refl #check
```

```console
$ bin/leanforth print --lf tests/reference/composition.ndjson   # (illustration, not run here)
```

---

## F. File input

### F.1 Glossary

| Command | Function |
| --- | --- |
| `bin/leanforth check --seeds DIR --lean-path DIR FILE.lf` | a text of the [newer form](LF_TEXT.md), which `convert` writes: elaborated by Lean's own front end, every declaration checked with the kernel in a process that ran none of the file's code |
| `bin/leanforth check --old-text FILE.lf` | an older text (`kernel-form`): run it, check every declaration with the kernel, show what each says |
| `... check --env EXPORT FILE.lf` | the library comes from a Lean export |
| `... check --snapshot FILE FILE.lf` | the library from a saved snapshot (development mode, labelled) |
| `... check --elab-data FILE FILE.lf` | the library's elaboration data (instances, eliminators), needed by every natural file |
| `--elab-fuel N` | steps the elaborator may take per declaration (default 100,000,000; out of them is 138, exit 3) |
| `--fuel N` | the kernel's fuel |

### F.2 The commands

`bin/leanforth check --old-text FILE.lf`, or `check` with a library, runs the file in the checker's own Gforth
with only LeanForth's words visible, builds the declarations, and hands
them to the kernel. A file that stops with an error is not checked;
the error is printed with line and column and an exit status (2 not
supported, 4 refused, 3 out of fuel). Exit 0 means that every declaration was
accepted and that none of the text's own rests on another axiom than Lean's
three. A theorem proved with `by-sorry`, from an axiom of the text's own, or
from a library theorem that rests on such an axiom is accepted but reported
NOT PROVED, and the exit is 6. An axiom that the library holds and the text does
not use, as `sorryAx` in most exports, changes the exit only with `--strict-axioms`; a
note says so. A text of only `#check` lines checks nothing, exit 0.
Natural-form files need both `--env` (or `--snapshot`) and `--elab-data`.

```console
$ bin/leanforth check --env tests/front/s1-slice.ndjson \
    --elab-data tests/front/s1-slice.elab.ndjson tests/front/s1-rfl.lf
...
t: accepted; axioms: none
```

```console
$ bin/leanforth check --env tests/front/s2-slice.ndjson \
    --elab-data tests/front/s2-slice.elab.ndjson tests/front/01-zero-add-rw.lf
...
zero_add'': accepted; axioms: none
...
note: the status does not count what is NOT PROVED in the library; with
note: --strict-axioms it does
```

(From [ELABORATION.md](ELABORATION.md), run by `tests/front/check_elab.py`
and `check_s2.py`.) A kernel-form file needs only `--env`:
`bin/leanforth check --env tests/author/init-slice.ndjson tests/author/19-add-zero.lf`
(from [LEANFORTH_SYNTAX.md](LEANFORTH_SYNTAX.md#checking-a-file)).
`**` `import` and `export` lines are not supported (`import` is error 51, `export` error 54);
`section` is designed in FE2 only.

---

## G. Pretty printing

### G.1 Glossary

| Tool | Stack comment / command | Function |
| --- | --- | --- |
| `leanforth print [--name NAME] EXPORT` | command line | check, then print each accepted declaration's proof outline |
| `--detail` | `print` option | every step of the checker's log instead of the outline |
| `--latex` | `print` option | outlines as LaTeX fragments |
| `--statement lean,text,mathematics,leanforth` or `all` | `print` option | which forms of the statement to show |
| `leanforth print --lf EXPORT` | command line | write the export as LeanForth text (first line `kernel-form`) |
| `lf-author-print` | `( fuel -- outcome )` | print the run's declarations as words |
| `lf-print-forth-term`, `lf-print-forth-decl` | `( term fuel -- outcome )`, `( decl fuel -- outcome )` | a term or a declaration as words |
| `lf-outline-latex!` | `( flag -- )` | the outline printer's LaTeX switch |
| `**` printing a natural-form declaration back as natural LeanForth | | the printer writes the kernel form today |

### G.2 The tools

`leanforth print EXPORT` checks the export and prints, for each accepted
declaration, the verdict with its axioms, the statement in the chosen
forms (Lean notation, math text, LaTeX mathematics, LeanForth words) and
an outline in which every line names the checker steps behind it
([PROOF_OUTLINE.md](PROOF_OUTLINE.md), [TERM_PRINTER.md](TERM_PRINTER.md)).
`--latex` writes the outline as LaTeX. The notation table
(`src/present/notation-table.fs`) maps each operator word to the constant
it stands for (`+` to `HAdd.hAdd`, `=` to `Eq`, `≤` to `LE.le`), and the
reader checks the words against it when it loads. The printed words, run
again, give the identical term (`lf-author-print`, tested for every example
file), so printing a file writes its normal form.

```console
$ bin/leanforth print tests/reference/composition.ndjson
```

(Output in [COMMAND_LINE.md](COMMAND_LINE.md#printing-a-readable-proof);
illustration, not run here.)

```text
\ from LEANFORTH_SYNTAX.md "Printing a proof back as words": the printer's normal form
theorem composition
  Prop implicit: A
  Prop implicit: B
  Prop implicit: C
  A B -> explicit: f
  B C -> explicit: g
  A C ->
:=
  A explicit: value g f value $ $ fun
end composition
```

---

## Where words are defined

| Area | Files |
| --- | --- |
| declarations, kernel form, names | `src/author/words.fs`, `declarations.fs`, `namespaces.fs`, `runner.fs` |
| natural form, syntax tree | `src/front/reader.fs`, `syntax.fs` |
| tactics | `src/front/tactic-syntax.fs` (reading), `tactic-run.fs` (runner, `by-sorry`), `tactics/intro.fs`, `exact.fs`, `rfl.fs` (`by-intro:`, `by-exact`, `by-rfl`, on `meta-tactic/goal.fs`), `tactics/rewrite.fs` (`by-rewrite[`, `by-rw[`, on `meta-tactic/rewrite.fs`), `tactics/induction.fs` and `case.fs` (`by-induction`, `by-induction-with`, `by-case:`, on `meta-tactic/elim.fs`, `rename.fs` and `tactic-alts.fs`) |
| elaboration and `#check` | `src/front/elab-*.fs` |
| printing | `src/present/` |
| command line | `src/cli/leanforth.fs`, `check-lf.fs` |
