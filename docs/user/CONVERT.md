# Converting Lean theorems to LeanForth text

`bin/leanforth convert` reads a Lean source file and writes each of its
theorems as LeanForth text (the natural form of
[LANGUAGE_REFERENCE.md](LANGUAGE_REFERENCE.md)), which `bin/leanforth check`
then checks against the library. It needs only Gforth and data files: the
[syntax data](../programming/SYNTAX_DATA.md) of the library (Lean's grammar,
written once by pinned Lean) and the library itself (its export or a
snapshot). Neither Lean nor Python is needed to run it.

```
bin/leanforth convert FILE.lean --syntax SYNTAX.ndjson (--env EXPORT | --snapshot SNAP)
                      [--elab-data ELAB] [-o FILE.lf] [--decl NAME]
```

- `--syntax`: the library's grammar (`scripts/export-syntax.sh OUT - Init` writes Init's);
- `--env` or `--snapshot`: the library the theorems use, which names the constants
  and counts their arguments, as `check` reads LeanForth text;
- `-o FILE.lf`: the text goes there (else to standard output);
- `--decl NAME`: only the theorem with that full name.

## An example in three forms

Mathematics: for natural numbers with a ≤ b, a + (b − a) = b.

Lean (`tests/front/hand/add_sub_of_le.lean`, part):

```lean
theorem hand_add_sub_of_le {a b : Nat} (h : a ≤ b) : a + (b - a) = b := by
  induction a with
  | zero => simp
  | succ a ih => ...
```

LeanForth, as `convert` writes it:

```
theorem hand_add_sub_of_le
  Nat implicit: a Nat implicit: b
  a b ≤ explicit: h
  a b a - + b =
:= by
  a by-induction-with
  | zero =>
    by-simp
  ...
end hand_add_sub_of_le
```

The command and what it says, on one hand file (Init with its equation layer,
as `make reference-hand-init` uses it):

```
$ bin/leanforth convert --syntax init.syntax.ndjson --snapshot init-eqns.lfsn \
    --elab-data init-eqns.elab.ndjson tests/front/hand/le_sub_of_add_le.lean -o out.lf
$ bin/leanforth check --snapshot init-eqns.lfsn --elab-data init-eqns.elab.ndjson out.lf
hand_le_sub_of_add_le: accepted (checked in this run, uses results from the snapshot); axioms: propext
```

## How it converts

Each Lean form (a syntax kind of the grammar) has one row in
`src/convert/forms.fs`: which children are written, in LeanForth's order
(operands first, the word after), and the LeanForth word; forms that need
logic (binders, `have`, `intro`, `induction ... with`, `simp`, `by_cases`)
name a writer. A notation whose macro gives a constant is written as that
constant applied (Init/Notation.lean, Init/Core.lean, Init/GetElem.lean):
`a == b` as `a b BEq.beq`, `&&&` `|||` `^^^` `<<<` `>>>` as `HAnd.hAnd`
`HOr.hOr` `HXor.hXor` `HShiftLeft.hShiftLeft` `HShiftRight.hShiftRight`,
`α ⊕ β` as `Sum`, `-a` as `Neg.neg`, `&&` `||`
`!` as `Bool.and` `Bool.or` `Bool.not` (Lean's aliases `and`, `or`, `not`),
`l[i]!` as `GetElem?.getElem!`, `if c then t else e` as `c t e ite`. The
tactics `t1 <;> t2`, `simp [*]` (`'*`), `by_cases h : p` (`p by-cases: h`)
and `unfold f g at h` (`by-unfold[ ' f ' g ] at[ h ]`) have their LeanForth
words. Where Lean's macro elaborates through `binop%`, `unop%` or
`binrel_no_prop%` (its coercion analysis) the plain application gives the
same term when no coercion is needed; `check`'s comparison with Lean tells
any other case apart. `f ∘ g` has no row: Lean's `Function.comp f g` gives
two of the three explicit arguments LeanForth's count of `Function.comp`
takes.
A name is resolved as Lean's `resolveGlobalName` does (`src/core/resolve-name.fs`,
shared with the authoring words: the namespaces around, innermost first, then
the root and the `open` namespaces); a one-part name that reaches a library
constant through a namespace or an `open` stops ("a short name found through
a namespace (protection unknown)"), since the data does not say which
constants are `protected` or which aliases `export` made, and Lean skips a
protected one there (`open Nat` then `min` is `Min.min`, not `Nat.min`).
A theorem's universes are written in Lean's order (`sortDeclLevelParams`):
the file's `universe` names in scope that it uses, in their order, then its
own `.{u, v}`, then the rest by name. Dot notation on a
local (`h.symm`) is placed as Lean's `addLValArg` places it, from the type the
text gives the local.

The commands are read as Lean elaborates them (`src/convert/command.fs`):

- A theorem's name follows Lean's `mkDeclName`: `theorem A.b` inside
  `namespace P` is `P.A.b`, and its names are resolved in `P.A` (Lean's
  `expandDeclNamespace?` opens it); `theorem _root_.N` is `N`, written outside
  any namespace, its names resolved in `P`.
- Its modifiers: a doc comment and `public` are dropped (the constant's name
  is the same); `protected` is written (`protected theorem P.A.b`);
  attributes are named in a comment line before the theorem (`\ Lean's
  attributes, not written: simp grind`) when the library already holds a
  constant of that full name, so its attributes are the library's; `private`
  (Lean names the constant otherwise) and attributes on a theorem the library
  lacks stop the theorem.
- `set_option linter.X v in` and `set_option doc.verso v in` before a theorem
  are dropped: they change only linting and documentation, not the term. Any
  other `X in` (`attribute [local simp] .. in`, `open .. in`, `variable .. in`,
  another option) stops the theorem, at X.
- An instance binder with no name, `[DecidableEq α]`, is written
  `α DecidableEq instance: inst✝`: Lean names it `inst✝` (with a macro
  scope), a name no Lean text can write, so no name of the text reaches it.
- The binders Lean adds itself (`src/convert/implicit.fs`,
  `src/cli/convert-stored.fs`): a statement that names an unbound `α` or one
  of the file's `variable`s is elaborated by Lean with that name bound (its
  `autoImplicit` retry), so the converter keeps the name and converts again,
  writing the binders of the library's stored statement before the text's
  own: its universes (`universe u_1`), then each binder before the place
  where the text's whole binder list fits the stored binders (each binder's
  kind, and its name where the text gives one; a list that fits in two
  places stops the theorem, for Lean's binders are not known), or, with no
  binder written, up to the last name kept and the instance binders after
  it, each type as natural LeanForth (`u_1 Sort implicit: α`,
  `' α Prop -> explicit: p`, `' α ' a ' b @ Eq`, every binder of a constant
  given with `@`). `theorem foo (h : a = b) : b = a` in a library that
  stores `∀ {α : Sort u_1} {a b : α}, a = b → b = a` becomes

  ```
  theorem foo
    universe u_1
    u_1 Sort implicit: α
    ' α implicit: a
    ' α implicit: b
    ' α ' a ' b @ Eq explicit: h
    ...
  ```

  A kept name the stored binders do not hold (a proof's name, or a stored
  statement whose node lean4export shares with another declaration's, whose
  binder names it carries) and a type the converter cannot write (a lambda,
  a `let`, a dependent arrow, a level built on `0`) stop the theorem at the
  first name kept. A hygienic binder (the type Lean gives an auto-bound
  name, `α✝`, or an unnamed instance) is named `x✝` or `inst✝` and its
  place: no text can name it, and the statement's term does not hold names.
- An instance stops with "an instance declaration" (LeanForth has no word that
  declares one); one with no name is reported as `instance`. Every other
  command (a `def`, an `example`, a `structure`) holds no theorem and converts
  to nothing.

## What is not converted, and why

A theorem the converter cannot write is never guessed: the output has a
comment line in its place and standard error says why, the form and where:

```
\ not converted: hand_ofNat_max_zero: a name that is no local and no constant (identifier max) at 6:41
```

The other theorems of the file are still converted. Causes today: a form with
no row (`decide`, `omega`, `calc`, `match`, `show`, `cases`, term-mode proofs,
`fun _ =>`, a `fun` binder that is a pattern such as `fun ⟨a, b⟩ =>`); a name Lean finds only through an alias (`export`) or decides by
a `protected` mark, which the data does not hold (a short name two namespaces
hold stops the theorem); dot notation on a local whose type the text does not
write; an argument left out that has a default (`optParam`, `autoParam`); an
option such as `(config := ...)`; the modifiers and `X in` commands above.

## Exit status

0 every theorem converted; 2 some not converted; 3 memory ran out; 4 input it
cannot read (no syntax data, no library, a file that is not UTF-8, a parse
error), an `-o FILE` it cannot write, or `--decl` names no theorem.

## Trust

The converter is untrusted, like the parser. Only the kernel accepts a proof:
`check` checks the converted text. A converted text that `check` accepts with
another term than Lean's would be a converter bug; a refusal is always
allowed.

## Measured

`make reference-convert-hand` (2026-12-16): of the six hand-translated proofs
of `tests/front/hand/`, three convert, and each is accepted by `check` with
pinned Lean's statement and term node for node; each one's wrong twin converts
and is refused by both Lean and LeanForth. Three are refused for their stated
reasons: `max`, an alias, and, since batch 1d, `findIdx_le_length` and
`zipIdx` named by their short names inside `namespace List`, whose protection
the data does not hold (after it the third would stop at dot notation on a
local bound by `∃` with no type written). `make reference-convert-init` (2026-12-16) runs the converter on Init's
9,089 theorems proved by a tactic block of two or more steps, shortest first.
Of the first 300: 269 not converted (X), 10 converted and not supported by
`check` (U: 7 an elaboration step, 3 `by-rw[` cases), 15 converted and
accepted with pinned Lean's term node for node (K), 3 different (D), 1
rejected (R), 1 not compared (E). Of all 9,089, 579 convert (slice 1b: 71;
1c before the binders Lean adds: 279). Each slice-1c step on the first 300
and all 9,089: the binders Lean adds, K 8 to 10 and 279 to 404 converted;
the notation and tactic rows and named hygienic binders, K 10 to 15 and 404
to 584; `rwa .. at h` fixed and `∘` left out, 579. The largest causes left:
Lean's `.field` projection on a term (2,201), a name that is no local and no
constant (756: an alias, a name in a proof, or a kept name the stored
binders do not hold), `cases` (409), a named argument
(385), a file whose `open .. in` reaches scoped syntax (376), `private` (189),
list literals (175), `rcases` (154), `xs[i]` (147) and `xs[i]?` (133). About
35 minutes. The first 1,000 (`N=1000`, the same conversions): X 858, U 26,
K 90, D 21, R 3, E 1 (before slice 1c's binders: X 938, U 9, K 42, 10
bugs). Every D's statement is Lean's node for node and its proof another term
or helper (`check`'s tactics, mostly `simp` with Init's whole simp set, which
holds lemmas Lean's file has not yet seen and the theorem itself:
`Lean.Grind.Preorder.lt_irrefl`, `Nat.zero_xor`, `Nat.xor_zero`,
`Nat.div_zero`, `String.map_id`, `Int.le.intro_sub`, `BitVec.shiftLeft_zero`,
`BitVec.sub_neg`, `BitVec.le_total`, `BitVec.neg_zero`, `Rat.le_refl`,
`BitVec.lt_asymm`, `Nat.or_self`, `Nat.xor_self`, `Nat.and_self`,
`BitVec.le_trans`, `BitVec.lt_trans`, `Nat.mul_div_right`, `BitVec.ne_of_lt`,
`Array.mem_push`, `Array.replicate_append_replicate`); the R are
`Option.some_inj` (the same simp set closes the goal `by simp; rfl` leaves
for `rfl`) and `min`, `max` taken through `open Nat` for the protected
`Nat.min`, `Nat.max` (`Int.min_eq_right`, `Int.max_eq_left`); the E is
`List.map_id`, whose name a private theorem of another file shares, so the
harness finds no term of pinned Lean's for it.

## Tests

`make test-convert` (the rows and writers on Init's grammar with a stub
library, every refusal, each slab refused in turn, the command's exit codes
and the library's answers on Init slices, the binders Lean adds on
`tests/convert/stored.lean`'s export); planted faults in
`tests/mutants/faults.d/fconv-1b.toml`, `fconv-1c.toml` and `fconv-1d.toml`;
the name resolver's own tests in `tests/core/resolve-name.fs`.
