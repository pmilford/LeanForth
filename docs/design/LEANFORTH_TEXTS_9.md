# LeanForth text, the package for batch 9 (design, 2026-12-31)

Four things in one branch, `tr-texts-9`: one rule for names that hide the library's; the words for commands that define grammar, and what else still keeps commands in Lean text; `check FILE.lf` by the new reader; and, as a design only, an English line for each step of a proof.
(M) is measured, (E) an estimate. The LeanForth texts on this page were written by hand; no reader has read the new words yet.

**The owner's answers** ([2026-12-31](../project/OWNER_DECISIONS.md#six-new-spellings-of-leanforth-text-and-a-class-of---compare-for-made-up-numbers-in-names-2026-12-31)): yes to the five new spellings of section 2, marked **new**, and to the changed one; the others there he approved on 2026-12-30. Section 3's question: the older reader stays until the four conditions are met.

## 1. Names: what a text binds hides the library's

**The rule, one for the whole language:** a name that something in the file has bound takes no values, from there to the end of what it was bound in. Its value of 5 is `f 5 $`; `5 f` is refused.

Kept today: names of headers, `var:`, `let:`, `do-let`, patterns, and of Lean text among actions. Not kept, or wrongly:

| | Today | With the rule |
| --- | --- | --- |
| A name of `variable` | <code>variable Nat Nat → explicit: dbl end variable</code>, then `5 dbl` reads as the library's function and means the variable: *accepted, with another meaning* | `5 dbl` is refused; `convert` writes `dbl 5 $` |
| A name in the *type* of a pattern | behind <code>&#124; y List Nat $ : some =></code> the usual `Nat List` is refused: a false refusal | the type binds nothing |
| `have := succ n` in Lean text among actions | `n succ` behind it is refused, though nothing is called succ: a false refusal | what stands behind `:=` is no name that `have` gives |

*How.* `variable?` (`read.fs`) is the one question that reader and writer ask, and the comparison reads with the same reader. The file's names now stand in its list below the command's own (`src/text/scopes.fs`), so what hides those hides these.
They are taken from **Lean's tree** of each command, not from our words: a `variable` adds the names of its binders, `section` and `namespace` begin a level, `end` drops one for each part of its name. So it is right also when that command is Lean text, and `convert` and `elab` have the same list.
*What stays:* a macro of the file whose result is a `variable` command is not seen; the report of `elab` names a variable that a statement uses and its header does not declare, as today.
Tests: each row above in reader and writer, sections in sections, `end A.B`, a variable declared again, `variable` in Lean text, `variable .. in`; planted faults for the level, the type and the `:=`.

## 2. What still keeps commands in Lean text

### The count

The 465 program files (`Mathlib/Tactic`, `Lean`, `Util`, `Testing`, `Deprecated`), converted on 2026-12-31: 7,219 of 8,551 commands translated, 534 mixed, 798 still Lean (code 4f741e30c; the next commit gave 14 of the 798 back to mixed). 1,195 of the 1,332 with Lean text could be matched with Lean's own trees (M). *Alone*: nothing else stops the command.

| What stops it | Alone | With others | In this package |
| --- | ---: | ---: | --- |
| a quotation `` `(...) `` | 215 | 250 | yes |
| the pattern of `macro`, `elab`, `syntax` | 0 | 247 | yes |
| `elab`, `elab_rules` | 1 | 232 | yes |
| `initialize` | 167 | 27 | yes |
| functions behind `where`; `let rec` | 93 | 34 | `where` yes, `let rec` no |
| `macro`, `macro_rules` | 0 | 83 | yes |
| `if let` as a value | 24 | 16 | yes |
| `match (dependent := true)` | 22 | 7 | yes |
| `mutual` | 21 | 6 | no |
| `try` outside of `do` | 19 | 7 | yes |
| `match_expr`, `let_expr` | 17 | 8 | no |
| JSX and JSON | 19 | 12 | no |
| `simproc` | 18 | 2 | yes |
| `leading_parser` | 11 | 6 | no |
| `unsafe` as a value (uses, not commands) | 20 | | yes |
| nothing: all kinds have words | 105 | | the repairs below |

Of the 449 matched commands with a quotation, 304 have something in it for which there is no word, mostly a tactic that this file defines: these need the picture `` `[[ ... ]] `` (approved; counted by itself, never as translated).

**What it brings (E, from the same matched commands).** All of the *yes* rows together put 731 more commands in words, and 294 in words with a picture. That would be 7,950 of 8,551 (93 %) in words, about 20 of them with a `let rec` that is left out here, and 3.4 % beside it with a picture. I expect **91 to 93 % in words**: some commands will stay Lean text though all their parts have words, as 105 do now, and repairs bring others back. (Pieces A and B ended 3 and 4 points above their figure, through repairs.) `mutual`, `match_expr`, JSX, JSON and `leading_parser` would add 93 more, about 1 %.

**The mathematics.** 1,471 texts of the finished sections still have Lean text, 3,970 parts (M; converted before the words for programs, so some of it is gone). By their first words, a text search and so only a size: 945 steps of tactics; 161 with `do`; 161 quotations; 112 commands of grammar; 54 `irreducible_def`; 53 `grind_pattern`; some 300 uses of signs that stand directly behind a value, `X⟦a⟧`.
A sample of 90 of these files, converted again with batch 8's code (M): of 5,370 commands 5,209 translated (97.0 %), 134 mixed, 27 still Lean. In the 50 files whose texts were looked at one by one 181 Lean parts are left: about 50 are `X⟦a⟧`, a sign directly behind a value; 31 are the default value `intros; rfl` of a structure's field; about 10 are matrices `!![ ]`; 27 are whole commands. So `X⟦a⟧` is worth a repair, by the rule for patterns, and no step of a tactic is worth a word of its own now.

### The words

Approved on 2026-12-30, now to be built:

| LeanForth | Lean |
| --- | --- |
| `` `( v ) ``, `` `(tactic\| steps ) `` | `` `(t) ``, `` `(tactic\| t) `` |
| `` `[[ tactic\| ... ]] `` | the same in Lean's order: a picture |
| `macro PATTERN := v end macro` | `macro PATTERN => v` |
| `elab PATTERN := v end elab` | `elab PATTERN => v` |
| <code>macro_rules &#124; q => v end macro_rules</code>, the same with `elab_rules` | <code>macro_rules &#124; q => v</code> |
| `simproc_decl f  p := v end f` | `simproc_decl f (p) := v` |
| `initialize f T ← e do-run end f` | `initialize f : T ← e` |
| `where-def f ... := v end f` | a function behind `where` |

New, approved on 2026-12-31:

| | LeanForth | Lean | Why so |
| --- | --- | --- | --- |
| **new 1** | `e if:[ p ] a b then-else` | `if let p := e then a else b`, a value | `c if: h a b then-else` is there already and names the proof; `if:[ ]` names the parts. `if-let[ ]` cannot serve: it is an action, and the reader could not tell the two apart |
| **new 2** | <code>x match-dependent &#124; p => .. end match</code> | <code>match (dependent := true) x with &#124; p => ..</code> | as `match-with`; the setting is in the word |
| **new 3** | `try[ s catch: e t ]try` | `try s catch e => t`, a value | `try .. end try` is an action; the brackets make a value of it, as `do[ ]do` |
| **new 4** | `v unsafe_` | `unsafe v` | as `return_` and `panic!_`: `_` takes the value before it |
| **new 5** | `termination-by-structural n`, `termination-by-structural[ x ] x` | `termination_by structural n`, `.. structural x => x` | as `termination-by` |
| **changed** | `initialize _  e do-run end initialize` | `initialize e` | approved without the `_`. The reader could then not tell a name from the first value; `instance _` says "without a name" in the same way |

No new word: a structure in a pattern is written as the value is, `d do-let:= struct[ field tries field root ]` for `let { tries, root } := d`, also behind `var:` and `|`.

### Three real pieces for each

Parts of commands of Mathlib, Lean first.

**Quotations.** `CancelDenoms/Core`, `ExistsI`, `ClickSuggestions/Unfold`
```text
synthesizeUsingTactic' type (← `(tactic| norm_num))     type `(tactic| by-norm_num ) ←_ synthesizeUsingTactic'
`(tactic| refine ⟨$es,*, ?_⟩)                           `(tactic| << $es,* ?_ >> by-refine )
`(show $e = $eNew from $(mkIdent `rfl))                 `[[ term| show $e = $eNew from $(mkIdent `rfl) ]]   (a picture with a program: mixed)
```
**`macro`.** `Abel`, `ComputeDegree`, `ExistsI`
```text
macro "abel!" : tactic => `(tactic| abel !)             macro "abel!" : tactic := `[[ tactic| abel ! ]] end macro
macro "compute_degree!" : tactic                        macro "compute_degree!" : tactic
  => `(tactic| compute_degree !)                          := `[[ tactic| compute_degree ! ]] end macro
macro "existsi " es:term,+ : tactic =>                  macro "existsi " es:term,+ : tactic
  `(tactic| refine ⟨$es,*, ?_⟩)                           := `(tactic| << $es,* ?_ >> by-refine ) end macro
```
**`elab`.** `Basic`, `ApplyWith`, `ByCases`
```text
elab (name := clearAuxDecl) "clear_aux_decl"            elab (name := clearAuxDecl) "clear_aux_decl"
  : tactic => withMainContext do                          : tactic := do[
  let mut g ← getMainGoal                                 getMainGoal do-mut← g
  for ldec in ← getLCtx do                                getLCtx ←_ for: ldec
    if ldec.isAuxDecl then                                  ldec.isAuxDecl if
      g ← g.tryClear ldec.fvarId                              g.tryClear ldec.fvarId $ do-to← g  then
  replaceMainGoal [g]                                     end for
                                                          [ g ] replaceMainGoal do-run
                                                        ]do withMainContext end elab

elab (name := applyWith) "apply" cfg:manyConfig         elab (name := applyWith) "apply" cfg:manyConfig
    ppSpace e:term : tactic => do                         ppSpace e:term : tactic := do[
  let cfg ← elabApplyConfig cfg                           cfg elabApplyConfig do-let← cfg
  evalApplyLikeTactic (·.apply · cfg) e                   lean[ (·.apply · cfg) ]lean e evalApplyLikeTactic do-run
                                                        ]do end elab

local elab "try_push_neg_at" cfg:optConfig h:ident      local elab "try_push_neg_at" cfg:optConfig h:ident
  : tactic => do ..                                       : tactic := do[ .. ]do end elab
```
**`macro_rules`, `simproc_decl`.** `Bound`, `WithoutCDot`; `NormMatMul`, `NormRank`, `NormDet`
```text
macro_rules | `(without_cdot($e)) =>                    macro_rules | `[[ term| without_cdot($e) ]] =>
  `(without_cdot_impl($e))                                `[[ term| without_cdot_impl($e) ]] end macro_rules
macro_rules | `(tactic| bound%$tk [$[$ts],*]) => do ..  macro_rules | `[[ tactic| bound%$tk [$[$ts],*] ]] => do[ .. ]do end macro_rules
simproc_decl norm_rank (Matrix.rank _) := fun e => ..   simproc_decl norm_rank  _ Matrix.rank :=  var: e .. fun  end norm_rank
simproc_decl norm_det (Matrix.det _) := fun e => ..     simproc_decl norm_det  _ Matrix.det :=  var: e .. fun  end norm_det
```
**`initialize`.** `FieldSimp/Attr`, `ReduceModChar/Ext`, `FastInstance`
```text
initialize fieldSimpExt : Simp.SimprocExtension         initialize fieldSimpExt  Simp.SimprocExtension
  ← Simp.registerSimprocAttr `field "Attr.." none         ← `field "Attr.." none Simp.registerSimprocAttr do-run end fieldSimpExt
initialize reduceModCharExt : SimpExtension ←           initialize reduceModCharExt  SimpExtension
  registerSimpAttr `reduce_mod_char "lemmas .."           ← `reduce_mod_char "lemmas .." registerSimpAttr do-run end reduceModCharExt
initialize registerTraceClass `Elab.fast_instance       initialize _  `Elab.fast_instance registerTraceClass do-run end initialize
```
**`where-def`.** `UnsetOption`, `Linarith/Verification`, `TypeStar`
```text
where unsetOption (optionName : Name) : m Options :=    where-def unsetOption  Name explicit: optionName  m Options $
  return (← getOptions).erase optionName                := getOptions ←_ .erase optionName $ return_ end unsetOption
where go (p : Q($α)) : List Q($α) → Q($α)               where-def go  Q( $α ) explicit: p  Q( $α ) List Q( $α ) →
  | [] => p                                               | [ ] => p
  | [q] => q($p + $q)                                     | [ q ] => q( $p $q + )
  | q::t => go q($p + $q) t                               | q t :: => go q( $p $q + ) $ t $  end go
where go n : Name := let u := .. if .. then             where-def go  explicit: n  Name  := .. end go
  go (n+1) else u
```
(The last has a variable without a type or parentheses. How such a header is spelled today is to be looked up before it is built.)

**new 1, `if:[ ]`.** `CasesM`, `Lean/Elab/InfoTree`, `Explode/Datatypes`
```text
if let .const n .. := ty.headBeta.getAppFn              ty.headBeta.getAppFn if:[ ' .const n $ .. ]
  then heads.contains n else false                        heads.contains n $  false  then-else
if let some decl := ctx.parentDecl?                     ctx.parentDecl? if:[ decl some ]
  then decl :: decls else decls                           decl decls ::  decls  then-else
if let some entry' := entries.find? expr                entries.find? expr $ if:[ entry' some ]
  then (entry', entries) else ..                          tuple[ entry' entries ]  ..  then-else
```
**new 2, `match-dependent`.** `FieldSimp/Lemmas` twice, `Positivity/Basic`
```text
match (dependent := true) g with                        g match-dependent
| .plus => pure q(rfl)                                    | .plus => q( rfl ) pure do-run
| .minus _ => assumeInstancesCommute; pure q(..)          | ' .minus _ $ => do-assumeInstancesCommute  q( .. ) pure do-run  end match
match (dependent := true) g₁, g₂ with                   g₁ g₂ match-dependent
| .plus, .plus => pure ⟨.plus, q(rfl)⟩ ..                 | .plus , .plus => << .plus q( rfl ) >> pure do-run ..  end match
match (dependent := true) ra with                       ra match-dependent
| .positive pa => ..                                      | ' .positive pa $ => ..  end match
```
**new 3, `try[ ]try`.** `Util/AtomM`, `Linarith/NNRealPreprocessor`, `Linarith/Preprocessing`
```text
try isDefEq a b catch _ => pure false                   try[ a b isDefEq do-run  catch: _  false pure do-run ]try
try commitIfNoEx (mkAppM ``NNReal.coe_nonneg #[e])      try[ ``NNReal.coe_nonneg #[ e ] mkAppM commitIfNoEx do-run
catch e => do trace[linarith] ".. {e.toMessageData}"      catch: e  do-block e.toMessageData do-trace[ linarith ] ".. {_}"
  return none                                               none do-return end do-block ]try
try commitIfNoEx (mkAppM ``natCast_nonneg #[target, e]) try[ ``natCast_nonneg #[ target e ] mkAppM commitIfNoEx do-run
catch e => do ..                                          catch: e  do-block .. end do-block ]try
```
**new 4, `unsafe_`.** `Inclusion/Core/Core`, `GCongr/ForwardAttr`, `FindSyntax`
```text
unsafe evalExpr IntervalBool (mkConst ``IntervalBool) x IntervalBool ``IntervalBool mkConst x evalExpr unsafe_
unsafe env.evalConstCheck ForwardExt opts ``ForwardExt n  env.evalConstCheck ForwardExt $ opts $ ``ForwardExt $ n $ unsafe_
let descr ← unsafe evalConst ParserDescr declName       ParserDescr declName evalConst unsafe_ do-let← descr
```
**new 5, `termination-by-structural`.** `Valuation.satisfies`, `Valuation.mk`, `Ring/Common`
```text
termination_by structural ps => ps                      termination-by-structural[ ps ] ps      (the first two)
termination_by structural a                             termination-by-structural a
```

### What stays Lean text, and why

- `mutual` (27 commands): the reader has one record for one command, and here the second name is unknown while the first is read.
- `let rec` as an action (about 20), `match_expr` and `let_expr` (25): an order of their own for few commands.
- JSX, JSON (31) and `leading_parser` (17): little languages of their own.

Each command that defines grammar calls `act+` in the reader, so the report names it under "Can change what the words after it mean", as `syntax` does today.
**Made-up names:** `macro`, `elab` and `initialize` make constants with a number in their name that comes from the place in the text, so `--compare` gives status 7 for such a text. The narrow class of [LEANFORTH_PROGRAMS.md, section 11](LEANFORTH_PROGRAMS.md#11-what-branch-a-built-2026-12-30) is approved and is built here, with a review of its own.

## 3. `check FILE.lf` by the new reader

`bin/leanforth check FILE.lf` becomes the [final run](../user/ELAB.md#the-final-run) of the text: Lean's own front end reads it, a process that ran none of the file's code checks what it declares, and the report and the exit status are those of `elab --final`. So the word `check` keeps its promise on a stranger's file. `check` of an export or a snapshot does not change.

The old reader is `src/front` (41,168 lines), `src/syntax` (1,718) and the old `convert` (1,791), with `check FILE.lf --env EXPORT`, `parse` and `convert --syntax`. The [approved design](LEANFORTH_TEXT.md) lets them go on four conditions:

| Condition | State |
| --- | --- |
| (a) `elab` accepts the 2,049 theorems of the old `convert` | to be run in this package |
| (b) seeds and module files can be had without Lean | **not met**: the seeds are made without a program of Lean's, but from Lean's module files; of those LeanForth itself has made the first 50 of Init |
| (c) the explained steps come from the new way | **not met**: section 4 is a design |
| (d) safe on a stranger's file | met by the final run |

What a user would lose with them: a check of a LeanForth text with nothing but Gforth and this repository, in seconds. The new way needs the seeds (208 MB), Lean's module files and about 1 GB of memory.

**So this package builds the new way and does not delete the old one.** The texts under `tests/front` and `tests/author` are run the new way, and each that gives another verdict is listed. The old way stays reachable under the options that only it has (`--env`, `--elab-data`), until (b) and (c) are met.

It costs upkeep and test time; deleting it now would take away the only check of a LeanForth text that needs nothing of Lean's.

## 4. An English line for each step (design)

The owner's wish of 2026-11-12: each line of a printed proof says how it follows from the one before. `bin/leanforth elab --explain FILE.lf` (and `convert --explain -o FILE.lf`) gives:

```text
  n by-induction-with            \: by induction on n: two cases
  | zero =>  by-rfl              \: 0 + 0 = 0: both sides compute to the same value
  | succ k ih =>                 \: given ih : 0 + k = k, show 0 + (k + 1) = k + 1
    by-rw[ ' Nat.add_succ ih ]   \: rewritten by Nat.add_succ, then by ih; nothing is left to show
  by-end
```

- **Where it comes from.** Lean's elaborator records for each step the goals before and after it (`TacticInfo` of its info trees), with the place of the step in the text. The reader already knows which word stands for each place. Nothing is worked out again, and nothing is guessed.
- **The sentence** is one row of a table for each step word: a text with holes for the names in the step, the new hypotheses and the goal that is left. Three parts, each left out when empty: *what was done* (the row), *what is new* (hypotheses that the goals after have and those before had not), *what is left to show* (the first goal after; "nothing is left to show" when there is none).
- **A step without a row** has a sentence that is always true: "by `gcongr`; left to show: ...".
- **What may be said.** Only what the record shows. `simp` says "simplified", and names the lemmas only where the step does; "obviously" and reasons of our own are never written. The page says that the lines are made by a program from Lean's record, and that the kernel's verdict does not rest on them. They are written only for a declaration that the kernel accepted.
- **Proofs without steps** (terms) get a line for each library theorem that is applied, with its statement at these arguments (`TermInfo`).
- `\:` begins such a line. It is a comment to the reader and belongs to the tool: a new run replaces these lines and leaves your own comments alone.
- **To find out first**, before a line of it is built: whether the run that LeanForth makes keeps the info trees, and what they cost in memory on a Mathlib file.
- **Slices:** (1) one line for each step with the general sentence, on the ten hand-written texts, (E) 250 lines; (2) rows for the 37 steps that are 90 % of Mathlib's uses, 300 lines; (3) term proofs, 150 lines. Done when every step of those ten texts has a true line, read by somebody else than who wrote the table.

## 5. Order of work

1. Section 1 with its tests. 2. Section 3 beside the old way, and the lists of verdicts. Neither waits for an answer.
3. Of section 2 the approved words: quotations, `macro`, `elab`, their rules, `initialize` with a name, `where-def`, structures in patterns. 4. The new spellings, and the class of `--compare`.
5. All 465 files converted in one run on batch 8's code, when the PC is free, and again at the end of the package; one Forth review and one of the meaning for the whole.

(E) 900 to 1,400 lines of Forth and about twice that in tests, by what pieces A and B took. Nothing in the kernel or the importer changes; `--compare` gets one class.
