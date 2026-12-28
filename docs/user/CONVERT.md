# Converting Lean theorems to LeanForth text

This page is about `convert` with `--syntax`, whose text `bin/leanforth check` reads. Without it, `bin/leanforth convert FILE.lean -o FILE.lf` makes the text of
[LF_TEXT.md](LF_TEXT.md#from-lean-to-leanforth), which `bin/leanforth elab` reads.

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
`l[i]!` and `l[i]?` as `GetElem?.getElem!` and `GetElem?.getElem?`,
`if c then t else e` as `c t e ite`, and since batch 1i `~~~a` `a⁻¹` `a ≍ b`
`f <$> x` `x >>= f` `s ⊆ t` `a != b` `5#3` `l <+: m` `l <:+ m` `l <:+: m`
`a ^^ b` `x[i]'h` `-[n+1]` as `Complement.complement` `Inv.inv` `HEq`
`Functor.map` `Bind.bind` `HasSubset.Subset` `bne` `BitVec.ofNat`
`List.IsPrefix` `List.IsSuffix` `List.IsInfix` `Bool.xor` `GetElem.getElem`
`Int.negSucc` (each row cites its line of Lean's source), `(a, b, c)` as
`a b c Prod.mk Prod.mk` (Lean's `mkPairs`; `()` stops), `{x : T // p}` as
`T explicit: x p fun Subtype` (`_` for no type), and `if h : c then t else e`
as Lean's macro gives it, `c c explicit: h t fun c ¬ explicit: h e fun dite`
(`h` a local in its branch only; `if _ : c` stops). `a • b` has no row: its
macro is `leftact% HSMul.hSMul`, an elaborator no LeanForth word has. The list
`[a, b]` as Lean's macro expands it, `a b List.nil List.cons List.cons`
(a list of 64 elements and commas or more stops: Lean then binds halves
with `let`), and `#[a, b]` as that list's `List.toArray` (batch 1e). The
tactics `t1 <;> t2`, `simp [*]` (`'*`), `by_cases h : p` (`p by-cases: h`)
and `unfold f g at h` (`by-unfold[ ' f ' g ] at[ h ]`) have their LeanForth
words, and since batch 1f prover batch A's: `cases h` (`' h by-cases`),
`cases h with | C x => ..` (`' h by-cases-with | C x => .. by-end`),
`induction n generalizing h` (`n by-induction generalizing[ h ]`, also with
`with`), `generalize e = x` and `generalize h : e = x`, each with `at h` or
`at *` (`e by-generalize: x`, `e by-generalize-eq: h x`, `at[ * ]`), and
`(t; t')` (`by-paren t t' by-end`), and since batch 1h `omega` (`by-omega`;
with a configuration, `omega +splitDisjunctions`, it stops). `at *` is written `at[ * ]` for every
tactic; LeanForth takes it for `generalize` and the simp words only (99,
not supported yet, elsewhere). `cases h : e`, a target that is a term (99
in LeanForth), `using`, several targets and several `generalize` arguments
stop or are refused as before. Since batch 1i these tactics have their
words too, each only where the word is Lean's step:

| Lean | LeanForth | stops |
|---|---|---|
| `rcases e with pat` | `' e by-obtain[ pat ]` (Lean's `obtain pat := e`, the same `RCases.rcases`) | `h : e`, several targets, no `with` |
| `split`, `split at h` | `by-split`, `by-split at[ h ]` | a term, `at *` (99 in `check`), two places (Lean refuses) |
| `ext`, `ext x _` | `by-ext`, `by-ext[ x _ ]` | `ext : n`, a pattern that is no name or `_` (`rfl`, `⟨a, b⟩`) |
| `simpa`, `simpa [..]`, `simpa only [..]`, each with `using e` | `by-simpa`, `by-simpa[`, `by-simpa-only[`; `' e by-simpa-using`, `' e by-simpa-using[`, `' e by-simpa-only-using[` | `simpa?`, `simpa!`, a configuration, a discharger |
| `funext`, `funext x _` | `by-funext`, `by-funext[ x _ ]` | a pattern (`funext (a, b)`) |
| `rename_i x _` | `by-rename-i[ x _ ]` | |
| `case tag x => t`, `next x => t` | `by-case: tag x => t by-end`, `by-next x => t by-end` | `case a \| b` |
| `all_goals t`, `try t` | `by-all-goals t by-end`, `by-try t by-end` | after `try t`, a name `t` binds (Lean keeps it only when `t` succeeds) |
| `infer_instance`, `exists a, b`, `decide`, `show T` | `by-infer-instance`, `by-exists[ a b ]`, `by-decide`, `T by-show` | `decide` with a configuration |
| `replace h : T := e`, `let x : T := e` | `T ' e by-replace: h`, `T ' e by-let: x` | no type |

A name `rename_i`, `case` or `next` gives is a local from then on (in
`case` and `next` until the block's end); `exists` reads the simp set (its
`try trivial` tries `simp`), as do `rcases` and `split`, and `simpa` unless
`only`. A name a tactic binds stays a local where Lean's goal keeps it: after
`( .. )` and `all_goals`, as in Lean; it goes with a block whose goal is
closed (`·`, `case`, `next`, an alternative) and with a `have`'s own `by`,
a term of its own; after `try t`, which Lean keeps only when `t` succeeds,
a use of it stops ("a name a try may have bound"). Before the review of
batch 1i every block dropped its names, so a name `try intro trivial`
bound was taken after it for the library's `trivial`.
Where Lean's macro elaborates through `binop%`, `unop%` or
`binrel_no_prop%` (its coercion analysis) the plain application gives the
same term when no coercion is needed; `check`'s comparison with Lean tells
any other case apart. `f ∘ g` has no row: Lean's `Function.comp f g` gives
two of the three explicit arguments LeanForth's count of `Function.comp`
takes.
A name is resolved as Lean's `resolveGlobalName` does (`src/core/resolve-name.fs`,
shared with the authoring words: the namespaces around, innermost first, then
the root and the `open` namespaces, each with the aliases `export` made); a
one-part name never reaches a `protected` constant through a namespace or an
`open` (`open Nat` then `min` is `Min.min` through `export Min (min)`, not the
protected `Nat.min`). The theorem's own name is no constant in its statement
(since batch 1i), as in Lean, whose environment does not hold it yet: in
`namespace List`, `filterMap f l₁` in `theorem IsSuffix.filterMap`'s statement
is `List.filterMap`, though the library read (Init's, on the yardstick) holds
`List.IsSuffix.filterMap`. In its proof Lean binds the name as a local
(`withAuxDecl`, Elab/MutualDef.lean:366) that the full name and every suffix
of it by whole parts reach (`matchAuxRecDecl?`, ResolveName.lean:497-550):
`trivial` in the proof of `namespace Foo theorem trivial`, `b.c` in that of
`theorem A.b.c`, are recursive calls, which stop ("a name of the theorem
itself (a recursive call)"; review of batch 1i, M1), where the library's
`trivial` was taken before; a binder of the same name shadows it, and
`_root_.N` is no such name. Both come from the elaboration data of format 4.5
(`docs/programming/ELABORATION_DATA.md`, "Format 4.5"); with older data, which
says neither, a one-part name that reaches a library constant through a
namespace or an `open` stops ("a short name found through a namespace
(protection unknown)"), and no alias is found. The opens are Lean's
`OpenDecl`s (`Elab/Open.lean`): `open X hiding a` opens `X` but `a`; `open X
(a)` gives `X.a` for `a` (and `X.a.b` for `a.b`), `open X renaming a → b`
`X.a` for `b`; a name hidden or opened that is no constant of `X` stops at the
first name resolved through the opens ("an open naming no constant of its
namespace"), where Lean's `open` itself fails. The namespace an `open X`
names is found as Lean's `resolveNamespace` finds it (since batch 1f;
`rn-namespace` in `src/core/resolve-name.fs`, shared with the authoring
words): inside `namespace N`, `N.X` (and so on outwards) before `X`, then
`O.X` for every plain `open O` before it that does not hide `X`. A namespace
is what Lean registers: a prefix of a library constant's name (of a private
constant's name without its `_private.M.0`), unless the name's last part
starts with `_`, and the current namespace with those around it. An `open`
that names no namespace, or two where Lean takes one (`hiding`, `renaming`),
opens nothing, as Lean's fails, and since Lean's failure is an error that
rejects the file, each theorem after it in its scope stops ("an open Lean
refuses (no namespace, or several where it takes one)", since batch 1g:
`namespace Lean` `open Omega` `open Int hiding ..` is Lean's "ambiguous
namespace `Int`", Elab/Open.lean:99); `open scoped X` activates `X`'s scoped
syntax and opens no names, as in Lean. Not seen: a namespace that only
`namespace` commands make, which Lean also counts (an `open` of it then
stops where Lean's succeeds). On the Init yardstick the library holds the
file's own later declarations too, so a namespace they make counts before
its first declaration (`open Nat` inside `namespace Nat` is `Nat.Nat` once
any `Nat.Nat.x` exists).
Names are written so that `check`'s reader, which re-reads each in the
namespace around the theorem with no opens (`lfa-resolve`,
`src/author/namespaces.fs`), takes the constant Lean took (re-check of batch
1i, H1): `_root_.F` where it would take another (`_root_.trivial` inside
`namespace P4` of a file that declared `P4.trivial`, `_root_.and_comm` inside
`namespace Bool`), else `F` as resolved (`le_succ_of_le` through `open Nat` is
`Nat.le_succ_of_le`), and the same for the constants a notation writes
(`_root_.Prod.mk` for `(a, b)` inside `namespace N` of a file whose theorem
`N.Prod.mk` converted; re-check 2). The converter keeps, as it goes, what each
command puts in Lean's scope that the library does not hold (re-check 2 of
batch 1i, H1; `src/convert/command.fs`):
- a declaration (theorem, def, abbrev, opaque, axiom, instance, inductive,
  class inductive, structure or class): its full name `D`, with its
  protection, and `D` as a span, since Lean may hold any `D.x` it makes (a
  constructor, a field, a recursor, an equation, a `where`'s or a
  termination's own). A short name that may reach a span through a namespace
  stops ("a short name found through a namespace (protection unknown)"): inside
  `namespace P5` after `inductive P5 | trivial` even `True` stops, as `P5.True`
  might be one; a name reaching `D` itself is resolved with its known
  protection;
- an `example`, and a command that declares no name (`namespace`, `section`,
  `end`, `open`, `universe`, `variable`, `include`, `omit`, `set_option`,
  `#check`, `#eval`, `#print`, `#reduce`, `#synth`, `#guard`, module
  and declaration docs, `assert_not_exists`, `recommended_spelling`, an
  `attribute` of the kinds below): nothing;
- anything else loses the file's names, and each later theorem the library
  does not hold stops ("a command before it that may declare names the
  converter does not keep"): a `mutual` block, every instance (Lean
  resolves instances with the file's own: re-check 3 H2; one with no name
  also gets a name Lean makes), `attribute [instance]` and
  `[default_instance]`, a `deriving` clause or command, an attribute that may
  make a declaration (`ext`'s `x_iff`, any but simp, grind, specialize,
  extern, export, norm_cast, class, recursor,
  deprecated, coe and the plain inline, reducible, irreducible, csimp,
  match_pattern, the eliminators, elab_as_elim, refl and symm), `export`,
  `initialize`, a simproc, `gen_injective_theorems%`, `run_cmd`, `#guard_msgs
  in`, an unknown command, a name over 255 bytes or no memory. A command that
  declares syntax already stops the whole file. On a library that holds the
  file (Init's yardstick) this costs nothing: a theorem the library holds
  never stops for it.
A `variable` instance binder (`variable [BEq α]`, `[inst : C α]`) in scope
stops a theorem the library does not hold ("a variable's instance binder the
text does not carry", re-check 3 H1): Lean includes it, the text's statement
does not. A theorem the library holds is written from its stored type, which
carries it (named as Lean names it, `inst✝` for an anonymous one), and is
compared with it. Nothing after `#exit` is converted, as Lean elaborates
nothing after it.
A theorem that names a declaration of the file the text does not hold (one
the converter stopped, a definition, a constructor) stops ("a declaration of
the file the text does not hold"), where `check` would refuse the whole file.
A theorem's universes are written in Lean's order (`sortDeclLevelParams`):
the file's `universe` names in scope that it uses, in their order, then its
own `.{u, v}`, then the rest by name. Dot notation (`h.symm`, `h.1`,
`(xs.push x).size`, `Nat.pos_iff_ne_zero.2 h`; `src/convert/dot.fs`, since
batch 1e) is resolved as Lean's `elabAppLValsAux` resolves it: the constant
`C` heading the term's type (a local's type as the text writes it or its
`have`'s value, a constant or dot notation applied to exactly its explicit
arguments, a parenthesis, an ascription's type), then for `.k` the
projection of `C`'s field `k`, for `.f` `C`'s own field `f`, else the
constant `C.f` found by `resolveGlobalName` outside every namespace; the term
goes at the place of the first binder whose type Lean matches with `C`
(`addLValArg`, `typeMatchesBaseName`): headed by `C`, or by a reducible or
instance-reducible definition (as the elaboration data says) that unfolds to
`C` (since batch 1f, followed on the head alone: `Poly.denote' (ctx :
Context) (p : Poly)` passes `ctx`, for the abbreviation `Context` is
`RArray Int`). That binder must be explicit: an implicit one, which Lean
fills by name (`(n := x)`), stops ("dot notation Lean passes by a binder's
name"), as does a binder before it whose type Lean might match otherwise
than that walk shows: a class's field (`a < b`, which unfolds through its
instance), a recursor, a matcher or a let on the way, a smart unfolding,
and any definition when there is no elaboration data.
The fields come from the elaboration data's projection records; whether a
structure has a parent, whose fields Lean's `findField?` also searches, from
format 4.5's subobject tags. The theorem stops where Lean would need more: a
type the text does not show (`(f x).1` for a local `f`, a `fun`, a type
that is a variable), a class's field, a field that is not the structure's
own when the structure has a parent (or the data, older than 4.5, does not
say), the theorem itself (Lean's local recursive call), no constant `C.f`
(Lean then unfolds `C` or searches its parents), and, without elaboration
data, any structure-like type (one constructor, no indices, not recursive).
A named argument (`Eq.symm (h := h)`; `src/convert/named.fs`,
since batch 1h) is placed as Lean's `elabAppArgs` places it
(`Elab/App.lean`, 820-946), and the application is written with every binder
given, `_ _ _ h @ Eq.symm`, arguments past the binders each with `$`.
The function's binders in order: one the named argument names (Lean's binder
name, from format 4.5's `binder_names`) takes its value, once; an implicit or
instance binder is `_`, a strict-implicit one `_` while arguments remain; an
explicit one takes the next positional argument, or, when none is left, `_`
if a named argument left names a later binder whose type mentions it
(`findNamedArgDependsOn?`, the type cleaned of `optParam` and its kin as
Lean's `cleanupAnnotations` does). Elsewhere it stops, as the table shows:

| Lean | Stop |
|---|---|
| an explicit binder left out with nothing depending on it (Lean eta-expands, `fun x => f x ..`) | a named argument Lean eta-expands for |
| an explicit binder left out that has a default, or a later one has | an argument left out that has a default |
| binders after the last argument (Lean leaves them; `@` takes all) | binders left after the named arguments (@ takes them all) |
| a name no binder has | a named argument no binder takes |
| a recursor, `casesOn`, `recOn`, `brecOn`, `@[elab_as_elim]` (`shouldElabAsElim`, 1322) | a named argument to an eliminator |
| data older than 4.5 (no Lean binder names) | a named argument without Lean's binder names |
| a local, `@f`, `(f)` as the function | a named argument to no constant |
| a binder type with a `let`, `mdata` or a projection, or fewer binders than `@` takes | a named argument the converter cannot place |
| binders the function's result unfolds to (`fTypeIsForall`, 238-249: Lean fills an implicit one, `@` does not), so any conclusion but a sort or an inductive type applied: a definition (`Subrelation`, `≤`, `¬`), a bound variable | a named argument to a function whose result may unfold to binders |

`@` blocks Lean's implicit lambda, as Lean's own `@f` does, where Lean opens
one for `f (x := e)`: against a goal such as `∀ {n : Nat}, n = n`,
`exact Eq.refl (a := _)` is accepted by Lean and refused by `check` (error
96, the term's type is not the goal's), never accepted with another term,
since a sort or an inductive type applied is never a pi.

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
- An attribute a scope sets for itself (`attribute [local simp] a`,
  `attribute [-simp] a`, `local instance`, a theorem's own `@[local ..]` or
  `@[scoped ..]`) changes what each later theorem in that scope elaborates
  with, and no LeanForth word sets one: those theorems stop ("an attribute
  set for the scope alone (attribute [local ..])", since batch 1g), until the
  scope's `end`. The theorem that sets one, and a global attribute, do not.
  Init/Grind/Ring/Basic.lean:151's `attribute [local instance]
  Semiring.natCast Ring.intCast` (inside `namespace Lean.Grind`) gives `(x :
  α)` the coercion of a `Semiring α`, which `check` without it does not find
  (batch 1f's R). Since batch 1h a simp or grind attribute set so (`attribute
  [local simp] a`, `attribute [-simp] a`, `@[local simp]`, `@[scoped simp]`,
  `@[local grind =]`) stops only a step that reads Lean's simp set ("a simp
  attribute set for the scope alone (attribute [local simp] ..)", at that
  step): `simp`, `simp_all` and `dsimp` without `only` (Lean's
  mkSimpContext takes no set with `only`, Elab/Tactic/Simp.lean:564-568),
  `trivial` (its macro tries `simp` and `contradiction`), and the steps that
  reach Lean's `Cases.unifyEqs?`, whose acyclicity check runs `simp` with the
  whole set (Meta/Tactic/Cases.lean:236, Acyclic.lean:47): `cases`,
  `induction`, `obtain`, `rintro`, `contradiction`. The rows mark them `%3`
  (unless child 3, `only`, is there) or `%-` (`src/convert/forms.fs`). `rfl`,
  `rw`, `exact`, `omega`, `unfold` and the others read no such set. Any other
  attribute set so, an instance or a transparency (`[local irreducible]`)
  above all, still stops every theorem in the scope, and replaces a simp one.
  Since batch 1i a plain `attribute [local simp] a b` or `attribute [-simp]
  a` (one attribute, no `←`, `↓` or priority, not `scoped`) goes into the
  brackets of `simp`, `simp_all` and `simpa` without `only` instead, first,
  in the order the scope set them: `simp [c]` after `attribute [local simp]
  a` and `attribute [-simp] b` is `by-simp[ ' _root_.a -' _root_.b ' c ]`,
  the entries Lean's attribute adds (`mkSimpTheoremsFromConst`; its argument
  `a` or `-b` adds and erases the same, Elab/Tactic/Simp.lean:436-455). Lean
  fixes the constant when the attribute runs, so each name is resolved
  there, in that namespace with those opens, and written in full after
  `_root_.`, which no later namespace, declaration prefix (`theorem
  Bool.t`) or local of the same name (a binder `(a : ..)`) captures: in
  `section attribute [local simp] and_left_comm namespace Bool theorem t ..
  := by simp end Bool end` the lemma stays the root `and_left_comm`, not
  `Bool.and_left_comm`, as in Lean (review of batch 1i, H1). A name with no
  constant where the attribute stands stops the steps that read the set,
  as Lean's unknown constant fails the attribute. Lean puts `a` in the set at
  the attribute, before what the file declares after it; the argument comes
  after the whole set, so where two lemmas of one priority rewrite the same
  term Lean may try them in another order: `check`'s comparison with Lean
  shows such a case as a different term (a D on the yardstick), never as
  the same. The other steps that read the set, `dsimp` among them, still
  stop; so does any step after a theorem's own `@[local simp]`.
- `set_option linter.X v in` and `set_option doc.verso v in` before a theorem
  are dropped: they change only linting and documentation, not the term. Any
  other `X in` (`attribute [local simp] .. in`, `open .. in`, `variable .. in`,
  another option) stops the theorem, at X. Since batch 1h an `open X in`
  whose X has scoped syntax no longer stops the rest of its file: the parser
  reads what follows `in` with that syntax active, as Lean's `withOpen` does
  (docs/user/PARSE.md).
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

  A binder's name is Lean's: the export's, or, where lean4export writes another
  theorem's names for a node it shares, format 4.5's `binder_names` (with older
  data such a binder carries the other theorem's name). A kept name the stored
  binders do not hold (a proof's name, or such a shared node's) and a type the converter cannot write (a lambda,
  a `let`, a dependent arrow, a level built on `0`) stop the theorem at the
  first name kept. A hygienic binder (the type Lean gives an auto-bound
  name, `α✝`, or an unnamed instance) is named `x✝` or `inst✝` and its
  place: no text can name it, and the statement's term does not hold names.

  In a theorem of two universes or more, a stored universe `u_1`, `u_2`, ...
  that neither the text nor a `universe` in scope names was a level
  metavariable while Lean elaborated (since batch 1g): an auto-bound binder
  is `{α : ?T}` (`withAutoBoundImplicit`, Elab/Term/TermElabM.lean:2000-2003),
  its universes named only once the statement is elaborated
  (`levelMVarToParam`, MetavarContext.lean:1462-1479), and until then
  `Level.normalize` orders a `max` of metavariables by when they were made
  (Level.lean:293; a constant's are made last first, Meta/Basic.lean:929-931),
  not by name as it orders parameters (Level.lean:286). `theorem
  Sum.swap_swap (x : α ⊕ β)` is stored with Eq's universe
  `max (succ u_2) (succ u_1)`; written with `universe u_1 u_2` it would be
  `max (succ u_1) (succ u_2)` (batch 1f's D). So such a binder is written
  `_ implicit: α`, its universe not declared, and `check`'s elaborator makes
  and names the metavariables as Lean does:

  ```
  theorem au
    _ implicit: α
    _ implicit: β
    ' α ' β PSum explicit: x
    x x =
  ...
  ```

  Since batch 1h this holds for every such binder whose type holds such a
  universe in a sort the converter would write, not only a sort: `OptionT`'s
  `m : Type u_1 → Type u_2` (in `OptionT.ext`) is `_ implicit: m` too.
  A section variable's binder (Lean elaborates it from the variable's own
  text, which the library does not keep) and a hygienic binder with such a
  universe stop ("a universe Lean leaves to elaboration"); with one universe
  no order can differ, and it is declared as before.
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
no row (`calc`, `match`, `congr`, `ext1`, term-mode proofs,
`fun _ =>`, a `fun` binder that is a pattern such as `fun ⟨a, b⟩ =>`); with
data older than format 4.5, a name Lean finds only through an alias (`export`)
or decides by a `protected` mark; a short name two namespaces hold, which Lean
decides by the expected type; dot notation on a term whose type the text does not
show, and the other dot notation stops above; an argument left out that has a default (`optParam`, `autoParam`); an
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

**Latest (2026-12-18, batch 1i).** `make reference-convert-init N=1000 JOBS=3`
(exit 0, 55 minutes): of the first 1,000 of Init's 9,089 theorems, K 245
(pinned Lean's term node for node), S 98 (as pinned Lean on the same library),
U 161 (converted, `check` stops: not supported yet), X 495 not converted, and
no D, R or E; 2,049 of the 9,089 convert. `make reference-convert-hand` (exit
0): 24 of the 29 hand proofs convert and equal pinned Lean's terms, their wrong
twins are refused by both, and each of the 19 wrong texts of
`tests/convert/wrong` is refused by Lean and stopped or refused by LeanForth.
The paragraphs below are the earlier measurements.

`make reference-convert-hand` (2026-12-16): of the six hand-translated proofs
of `tests/front/hand/`, with format-4.5 data (`HAND_ELAB=`, batch 1e) five
convert, and each is accepted by `check` with pinned Lean's statement and term
node for node; each one's wrong twin converts and is refused by both Lean and
LeanForth. `zipIdx_eq_append_iff` stops for its stated reason: dot notation on
`l₁'`, a local bound by `∃` with no type written. With older data three
convert: `max`, an alias, and `findIdx_le_length` and `zipIdx`, named by their
short names inside `namespace List`, stop as the data does not say what is
protected.

`make reference-convert-init N=1000 JOBS=2` (2026-12-16, batch 1d, exit 0,
71 minutes on a shared machine) runs the converter on Init's 9,089 theorems
proved by a tactic block of two or more steps, shortest first, and checks the
first 1,000: X 946 not converted, U 5 converted and not supported by `check`
(`by-rw[`, `by-intro:`, `by-simp` and `by-simp[` cases), K 42 accepted with
pinned Lean's term node for node, S 6 as pinned Lean on the same library (5
with the library as Lean had it before the theorem, `check --simp-hide`; 1,
`String.map_id`, as Lean's own run of the text on the whole of Init), no D, R
or E. Per step: slice 1c's head X 858, U 26, K 90, D 21, R 3, E 1; the S
class and `List.map_id` found by its private name, X 858, U 27, K 91, S 21,
R 2; the protection stop, X 946, U 5, K 42, S 6. That stop (a short name found
through a namespace or an `open`, whose constant Lean skips if it is
protected, a mark the data does not hold) is the cause of 328 of the first
1,000 and the first stop of 853 of all 9,089, so 247 of all 9,089 convert
(slice 1b 71, slice 1c 579). The largest causes over all 9,089: Lean's
`.field` projection on a term (1,815), a name that is no local and no
constant (433), a file whose `open .. in` reaches scoped syntax (376), the
protection stop's names `Slice` (271), `Iterator` (236), `Context` (195) and
`UpwardEnumerable` (151), `private` (189), `cases` (163) and a file that
declares syntax (126).

Batch 1e (2026-12-17; the same command with `HAND_ELAB=` Init's format-4.5
data, `JOBS=3`, exit 0, 49 minutes): of the first 1,000, X 829, U 37 (the
largest causes `check`'s elaboration step, error 139, 11, and `by-rw[`,
`by-simp[` and `by-simp-only[` cases), K 103, S 30, no D, R or E; of all
9,089, 799 convert. The protection stop is gone; the largest causes now: dot
notation on a term whose type the text does not show (929; `(f x).1` and
the like, where Lean's elaborator gives the type), `cases` (706), a named
argument `(x := e)` (406), `open .. in` with scoped syntax (376), `rcases`
(328), a name that is no local and no constant (288), `split` (245),
`xs[i]` (208, whose proof is `get_elem_tactic`'s), a `by` block as a term
(197) and `private` (189).

Batch 1f (2026-12-17; the same command, `JOBS=3`, 59 minutes, exit 2): of
the first 1,000, X 601, U 121, K 218, S 56, D 2, R 1, E 0; of all 9,089,
1,415 convert (main's head the same day: X 829, U 33, K 104, S 33, 750). The
three are bugs that the run found, each in a theorem that now converts:
`Sum.swap_swap` and `Prod.swap_inj` (D) give Eq's universe as
`max (succ u_1) (succ u_2)` where Lean gives `max (succ u_2) (succ u_1)`
(the universes are auto-bound in Lean's text, level metavariables while it
elaborates, and the converted text names them); in
`Lean.Grind.IsCharP.natCast_eq_zero_iff` (R) `check` refuses the
proof after `rw [← ofNat_eq_natCast]` with error 221. With the same data,
`make reference-convert-hand` converts 11 of the 13 hand proofs, each K.
The largest causes now: dot notation on a term (938), a named argument
(437), `open .. in` with scoped syntax (376), `rcases` (329), `split`
(273), a `by` block as a term (216), `xs[i]` (208), `private` (195), a
name that is no local and no constant (180) and `ext` (154).

Batch 1g (2026-12-17; the same command, `JOBS=3`, 52 minutes, exit 0): of
the first 1,000, X 664, U 103, K 191, S 41, no D, R or E; of all 9,089,
1,120 convert. The three are fixed: `Sum.swap_swap` and `Prod.swap_inj`
write their auto-bound binders `_` and check with Lean's term, and
`Lean.Grind.IsCharP.natCast_eq_zero_iff` stops, with the other theorems
under a scope's own attribute. That stop is now the largest cause (1,377,
in 34 files of Init with `attribute [local ..]` or a local instance),
before dot notation on a term (807), `open .. in` with scoped syntax (376),
a named argument (365), `rcases` (280), a universe Lean leaves to
elaboration (261: a hidden or `variable` binder of such a universe, or an
auto-bound one whose type is no sort, as `m : Type u_1 → Type u_2`),
`split` (195), `xs[i]` (187), a `by` block as a term (173) and `private`
(131).

A known gap of batch 1i, not yet measured (re-check of its fix round,
2026-12-18): a scope's local simp lemma that is an `Iff` gets a helper of
the proof's own name (`T._simp_1_1`) where Lean's term has the lemma's own
(`and_left_comm._simp_1`); the types are equal, so such a theorem counts
as D, the class of helper names the yardstick already has.

## Tests

`make test-convert` (the rows and writers on Init's grammar with a stub
library, every refusal, each slab refused in turn, the command's exit codes
and the library's answers on Init slices, the binders Lean adds on
`tests/convert/stored.lean`'s export); planted faults in
`tests/mutants/faults.d/fconv-1b.toml` to `fconv-1i.toml` (batch 1i's: the
new tactic rows, the notation writers, the scope's simp lemmas);
the name resolver's own tests in `tests/core/resolve-name.fs`. The
converter's wrong texts, `tests/convert/wrong/*.lean` (review of batch 1i:
rcases, simpa, case, next, replace, let, exists and three scope simp
lemmas, one Lean text each that pinned Lean refuses), run in `make
reference-convert-hand`: each converts, and `check` refuses the result with
the error `tests/convert/check_convert_hand.py`'s `WRONG_ONLY` gives (222,
517, 96, 89 and 500); LeanForth must never accept what Lean refuses.
