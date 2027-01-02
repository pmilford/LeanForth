# LeanForth text, the package for batch 9 (design, 2026-12-31)

Four things in one branch, `tr-texts-9`: one rule for names that hide the library's; the words for commands that define grammar, and what else still keeps commands in Lean text; `check FILE.lf` by the new reader; and, as a design only, an English line for each step of a proof.
(M) is measured, (E) an estimate. The LeanForth texts on this page were written by hand, before the words were built; what was built, and where it differs, stands at the end of section 2.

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

No new word: a structure in a pattern is written as the value is, `d do-let:= struct[ field tries field root ]` for `let { tries, root } := d`, also behind `var:` and `|`. (For a day each field had to be written in full, since Lean can read such a name as a constructor; now Lean is asked, next paragraph.) **The owner has not been asked for this yet:** no words of his were found; it is a question of batch ten's approvals, and not answered yet.

**Names are asked of Lean** (2026-12-31, after six looks of the trust review, each with one more case of the same kind). The reader notes for each name who gives it and who uses it (`src/text/read.fs`, `bound-by`); when Lean has accepted the command, `src/text/recorded.fs` goes over Lean's info trees (`Command.State.infoState`, with the proofs made beside it) and looks for the two contradictions that [LF_TEXT](../user/LF_TEXT.md#every-name-that-a-text-gives-is-asked-of-lean) has. The records are there in every run; no Lean code runs again. Points of judgement:

- *Not "each name must be recorded".* Lean elaborates neither the untried alternatives of `first`, nor steps without a goal, nor quotations, and steps of libraries can keep silent. So what is missing in the record proves nothing, and only a contradiction is refused.
- *By the variable, not by the place* (`src/text/older.fs`). Until the fourth look the question was whether Lean had anything at the place of the giving and of the use, all readings of a place added up. Lean reads a place once for each goal (behind `<;>`, in `by-all-goals`) and once for each pattern of `| p | q =>`: given in one and lost in the other, nothing was refused, and a list of silent steps and the reader's guess whether an older name was there filled the gaps. Now each record is asked about by itself, by Lean's id of the variable: the one that Lean has at a use is wrong if it is not also at the name that the text gives, and if it was there, by the same name, in the last context that Lean recorded up to the word that gives the name. For a step that is the context of its goals before it; for a term its own. So a silent step needs no list (what it gives was not there before), a renamed variable is none of that name, and an older variable is found wherever it comes from: the header, a `variable`, a name that Lean bound by itself, a macro of the file, `tactic.hygienic false`. (Two cases inside of proofs are left: the next point and the one after it.)
- *A variable that Lean renews.* Where a match takes apart a value on which the type of an older variable depends, Lean takes that variable away and gives it back under another id (`i` of `Fin n` under `match[ n .. |`), and says so in the info trees: `FVarAliasInfo`, the new id and the old one, also for `induction`, `cases`, `replace` and `generalize`. So the ids that a variable had are asked about too, the newest first, up to the first one that Lean has at the name that the text gives, which is then the word's, or that was there before the word, which is then an older one. Of two records for one id the first counts, that of the variable's making: `cases` on an equation x = y writes one more, in which the variable that stays is the id and the one that goes is the earlier one. So the records can name each other in a ring, and the walk asks no more often than there are records. Without the stop at the name the parameters of a class would be refused (`Order/Hom/Bounded`), for Lean renews those as well. `rcases` and `subst` renew without saying so: with a name too many in a pattern, an older variable of that name passes there for the new one (F2 of the fifth look). It is possible only behind steps, never in a statement, and the user's page names it.
- *A variable that a program changes.* `x do-to:= v` gives no new name: there and behind it x is the variable of `x do-mut:=`. Lean has a new id for each value and an alias to the first one. (When `do-to:=` counted as giving the name, the question about renewed variables refused two programs of Mathlib, rightly written.)
- *A constant* at a use or a giving is wrong in any reading. For `h.symm` Lean records the constant `Eq.symm` at the whole name, and h by itself below it; where h is not below it the whole is the constant's name.
- *A name for one goal only.* In `h by-rcases[ h1 | h' ]` the name h1 is for the first goal. Where a name does not stand in every alternative, an older variable of that name is right in the other goals, so it is refused only if Lean gave the name in no goal (`binding-some`, `seen-met`). Not seen is then: one of several goals loses the name, another one has it, and the pattern has it in one alternative only. No statement can have this, since only the patterns of steps are so excused; the user's page names it.
- *A name that a step takes away* (`by-clear`, `by-subst`, `by-revert`, and a variable that is taken apart) is free for an older one behind it. What `rfl` in a pattern takes away the reader cannot tell: see `Paracompact` below.
- *The names behind `with[` are given by the step*, not by the word `with[`: `by-split-ifs at[ h ] with[ p q ]` reads `h` again when it has given p (found with `Mathlib/Basic/Sign/Defs`).
- *Two kinds of context are passed over:* one that begins at the same byte as the one around it, and what Lean's own steps say of a part (`| refl =>`, `case h =>`), which they say when its names are given.
- *Measured* (2026-12-31). 129 files of Mathlib (programs and mathematics, 2,896 commands), converted with this code and read with `elab --trust-imports`: none refused for a name. Before that, 22 of 87 older texts were refused wrongly, and each kind was repaired: a constructor in the namespace of the declaration itself (`def A.f`), names quoted in a pattern, `rfl` of `by-rintro:`, names that only a Lean text has, `let some b := e | other` in one, a type's index in a pattern, silent steps, a name twice behind `with[`. The four largest files, twice each with and without the question: 109 s and 109 s in all, the same memory (1.6 to 4.1 GB).
- *Measured again, with the question by variables* (2026-12-31). 251 files of Mathlib read on one commit with the code of these answers, 152 of them those of the looks before and 99 new ones with `induction .. with`, `extends`, `<;>` or many patterns: 249 accepted on trust (`--trust-imports`); `RingTheory/WittVector/MulP` stops in the checker as before, with no name refused; `Topology/EMetricSpace/Paracompact` is refused, and was accepted before. There `rfl` in a pattern takes the i of the fact `Hgt` away, and the i behind it is for Lean an older one, from around the fact: the text, as Mathlib's own, reads as if it were the fact's. With another name for the fact's i the file is accepted. Read again on 2027-01-01 with the question about renewed variables: two programs more were refused, wrongly; with the repair (*a variable that a program changes*, above) the 26 files that have `do-to` are all accepted, and the others had their old answers.
- *What is not refused.* A variable that came after the word of the text, by the same name. Lean's own `this` of a later `by-have:= _` is one, and a name that Lean text in between gives: there the newest counts, as everywhere. So a step that gives a name without telling (a macro of the file without hygiene) hides one that a word gave before it, and the text does not say so; the macro stands in the file as Lean text.
- *Only in commands without an error of Lean's.* The others are refused anyway, and Lean's record of them stops somewhere.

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

### What was built (2026-12-31)

Every row marked *yes* in the count, with the spellings above: src/text/{quotations,quotation-words,grammar,grammar-words,own-kinds,patterns,same}.fs are the files that grew most. The words are in [LF_PROGRAMS.md](../user/LF_PROGRAMS.md).

- **Pictures are counted by themselves.** The report of `convert` has four numbers: translated, with a picture, mixed, still Lean. A command with a picture is never called translated.
- **The class of `--compare`** for made-up numbers is built with the owner's five conditions. Three things stay *different* though nothing is wrong with them; [ELAB.md](../user/ELAB.md) names them. One is met in Mathlib: an `initialize` whose program uses a `match` of an earlier `initialize` (`Mathlib/Tactic/CrossRefAttribute.lean`).
- **Left as Lean text** besides the list above: `simproc` with `↓` or `[simp]` before its name.
- **The figure** for the 465 files with this code (2027-01-01): of 8,551 commands 7,802 (91.2 %) are translated, 282 written with a picture, 380 mixed, 87 still Lean; 200 files in full.

## 3. `check FILE.lf` by the new reader

`bin/leanforth check FILE.lf` becomes the [final run](../user/ELAB.md#the-final-run) of the text: Lean's own front end reads it, a process that ran none of the file's code checks what it declares, and the report and the exit status are those of `elab --final`. So the word `check` keeps its promise on a stranger's file. `check` of an export or a snapshot does not change.

The old reader is `src/front` (41,168 lines), `src/syntax` (1,718) and the old `convert` (1,791), with `check FILE.lf --env EXPORT`, `parse` and `convert --syntax`. The [approved design](LEANFORTH_TEXT.md) lets them go on four conditions:

| Condition | State |
| --- | --- |
| (a) `elab` accepts the 2,049 theorems of the old `convert` | open; to be run before anything is deleted |
| (b) seeds and module files can be had without Lean | **not met**: the seeds are made without a program of Lean's, but from Lean's module files; of those LeanForth itself has made the first 50 of Init |
| (c) the explained steps come from the new way | **not met**: section 4 is a design |
| (d) safe on a stranger's file | met by the final run |

What a user would lose with them: a check of a LeanForth text with nothing but Gforth and this repository, in seconds. The new way needs the seeds (208 MB), Lean's module files and about 1 GB of memory.

**So this package builds the new way and does not delete the old one.** The texts under `tests/front` and `tests/author` are run the new way, and each that gives another verdict is listed. The old way stays reachable by `--old-text` and by the options that only it has (`--env`, `--snapshot`, `--elab-data`), until (b) and (c) are met.

**After the trust review (2026-12-31):** the command line chooses the reader, never the file; as first built, a text whose first word is `kernel-form` chose the older one, whose report shows less. That report now says in its first line which reader it is, shows what each declaration of the text says, and gives status 6 for an axiom of the text's own. And `check` is made a final run by the same word as `--final` (`final-run!` in `src/cli/elab.fs`): before, it lacked the strict counting, so a text with `sorry` ended with status 0. `elab_text.py` holds seven contents (among them `sorry`, an own axiom, an own `False`) by `check`, by `elab --final` and by `elab --final` of the Lean file: one status and one report.

**The old texts read the new way** (M, 2026-12-31, code 55c8287c7, `elab --all` over the 702 texts below `tests/front`): 210 accepted, 492 not. By what the texts are for, as their names say (`w-`, `wrong`: must be refused; `u-`: the old way does not support it):

| Text | Accepted | Refused |
| --- | --- | --- |
| must be refused | 2 | 357 |
| not supported the old way | 20 | 31 |
| the others | 188 | 106 |

- **No wrong text is accepted for what it does not say.** The two: `06-sorry`, which rests on `sorryAx` and is reported so, and `universes/w-numeral-type`, where `2 Type` is Lean's `Type 2`, which the old way does not have.
- *86 right texts are refused for their words*: the old language has no `end NAME`, takes two statements in a row, or has steps of other names. They are not translated; their theorems are Lean's, and the converter writes those anew: `hand/add_lt_of_lt_sub`, `hand/countp_replicate`, `hand/filter_cons`, `hand/findidx_lt_length`, `hand/getelem_take`, `hand/insert_succ`, `hand/insert_zero`, `hand/le_iff_toBitVec32_le`, `hand/le_sub_of_add_le`, `hand/length_cons`, `hand/length_set`, `hand/sub_one_mul`, `hand/zipidx_eq_append_iff`, `s1-check`, `s1-now`, `s2-lambda-impl`, `s2-lambda-strict`, `simp-init-cases/coe_flatmap_nil`, `simp-init-cases/coe_outparam`, `simp-init-cases/dep_local`, `simp-init-cases/lam_foldl`, `simp-init-cases/lam_head`, `ascription/as-strings`, `batch-a/close`, `batch-a/goals`, `batch-b/have`, `batch-c/cases-classical`, `batch-c/cases`, `batch-c/contra`, `batch-c/exacts`, `batch-d/change-at`, `batch-d/rw-at`, `batch-d/rwa-at`, `batch-e/names`, `batch-e/x-intro-rfl`, `batch-f/anon`, `batch-f/exists`, `batch-f/lines`, `batch-g/rcases`, `batch-h/rintro`, `batch-h2/by-contra`, `batch-small-1/funext`, `batch-small-1/generalize`, `batch-small-1/infer`, `batch-small-1/rename`, `batch-small-1b/iterate`, `batch-small-2/calc`, `batch-small-2/getelem-exact`, `batch-small-2/with-reducible`, `binders/bd-default-instance`, `binders/bd-fn`, `binders/bd-forall`, `binders/bd-fun`, `blocks-1/brace-errors`, `blocks-1/have-by`, `blocks-1/x-have-by-name`, `blocks-2/and-then`, `blocks-2/then-errors`, `blocks-3/recover`, `decide/c-sy-check`, `decide/dc-ascii-init`, `decide/dc-ascii`, `decide/sy-vars-init`, `decide/sy-vars`, `decide/x-dc-value`, `dsimp/dsimp`, `local-instances/li-tactics`, `name-args/names`, `omega/cases`, `prover-a/more`, `prover-vec/vec`, `simp-2/simp-at`, `simp-4/brackets`, `simp-5/simp-5`, `simp-rw/simp-rw`, `simpa/hint`, `unfold/unfold`, `unfold/x-not-const`, `unfold/x-symm`, `universes/un-instantiated`, `universes/un-level-operands`, `universes/un-levels`, `universes/un-names`, `universes/un-prod-args`, `universes/un-sorts`, `three`.
- *20 more are refused by Lean itself*, with its own message: most are there to be refused, though their names do not say so; `07-intro-exact`, `08-rfl`, `mf-real-rfl`, `refl-data/r_le`, `refl-data/r_lt`, `batch-b/x-hv-mvar`, `batch-c/x-bc-type`, `batch-c/x-sy-le`, `batch-d/x-at-const`, `batch-d/x-rfl-le`, `batch-e/x-arg-hole`, `batch-f/x-anon-arg`, `batch-f/x-anon-leaf`, `batch-f/x-anon-pi`, `batch-g/x-indexed`, `batch-g/x-not-inductive`, `batch-g/x-rfl`, `batch-h/subst-errors`, `batch-h2/x-indexed`, `omega/x-cex`.

The 2,049 theorems of condition (a) are still to be run; that belongs to the day when (b) and (c) are met, since nothing is deleted before.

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
3. Of section 2 the approved words: quotations, `macro`, `elab`, their rules, `initialize` with a name, `where-def`; and structures in patterns (approved by the owner on 2027-01-01 with the other forms of the texts, [decision](../project/OWNER_DECISIONS.md)). 4. The new spellings, and the class of `--compare`.
5. All 465 files converted in one run on batch 8's code, when the PC is free, and again at the end of the package; one Forth review and one of the meaning for the whole.

(E) 900 to 1,400 lines of Forth and about twice that in tests, by what pieces A and B took. Nothing in the kernel or the importer changes; `--compare` gets one class.
