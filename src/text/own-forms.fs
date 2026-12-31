\ The forms of Lean's grammar in which the reader writes signs of its own accord, such as
\ the : and the , of ∃ x : T, p: which words stand for them, no text says. Untrusted: a
\ form that is missing here makes `convert` leave a command as Lean text, and a text
\ refused.
\
\ A notation of a file can have a sign of Lean's too. `s with p` can be a value of one:
\ then ∑ x ∈ s with p, f x is another sum than the words say. Lean gives each notation a
\ name of its own, the kind of its nodes: so piece.fs asks of each such sign whether the
\ node that has it is one of these (`form-told`, `misplaced?`).
\
\   own-form? ( kind -- flag )   \ a Name, borrowed: a form of this table, of a module of
\       Lean's or of a library here, or built into Lean's parser. A notation that a file
\       gives the whole name of such a form is none: the file has declared it.
\   forms: PREFIX NAME ..        \ a line of the table; - for no prefix
\
\ Example:  within `asking`,  stx 1 ctor-get own-form?   \ of ( a ) : true
\
\ State: none; the table is constant after loading. Cost: one scan of the table's last
\ names for each node, and for a hit two look-ups in the environment.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ./ask.fs
require ../lib/name-table.fs
require ../rt/array.fs
require ../bridge/add-decl.fs

bridge-open
import: form-module Lean.Environment.getModuleIdxFor? ( env name -- option )
import: form-header Lean.Environment.header ( env -- header )
text-open
lf-text-private set-current
name-table: own-forms
: forms: ( "prefix" "names" -- )
  parse-name begin parse-name dup while own-forms name-entry 2dup counted, repeat
  2drop 2drop ;
forms: - antiquotNestedExpr choice tacticBy_cases_:_ termDepIfThenElse term[_] term__[_]
forms: - term{_:_//_} term{_} termΣ'_,_ termΣ_,_ term∃_,_
forms: AddMonoidAlgebra term__[_]
forms: AddSubgroup torsionByStx
forms: Batteries.ExtendedBinder extBinder extBinderParenthesized
forms: Batteries.Tactic congrConfigWith exacts seq_focus
forms: Batteries.Tactic.Alias alias aliasLR
forms: BigOperators BigOpWith bigOpBinder
forms: Lean binderPred<_ binderPred>_ binderPred∈_ binderPred∉_ binderPred≠_ binderPred≤_
forms: Lean binderPred≥_ binderPred⊂_ binderPred⊃_ binderPred⊆_ binderPred⊇_
forms: Lean bracketedExplicitBinders calc calcFirstStep calcStep calcSteps calcTactic
forms: Lean cdotTk term∀__,_ term∃__,_
forms: Lean.Elab.Tactic.Ext ext
forms: Lean.Parser.Attr grindEq
forms: Lean.Parser.Command abbrev assertNotExists attribute ctor declModifiers declSig
forms: Lean.Parser.Command declValEqns declValSimple definition deprecated_module example
forms: Lean.Parser.Command export extends grindPattern in inductive
forms: Lean.Parser.Command initialize_simps_projections instance mixfix namedPrio notation
forms: Lean.Parser.Command open openHiding openOnly openScoped optDeclSig optDeriving
forms: Lean.Parser.Command recommended_spelling sectionHeader structCtor
forms: Lean.Parser.Command structExplicitBinder structFields structImplicitBinder
forms: Lean.Parser.Command structInstBinder structSimpleBinder structure theorem universe
forms: Lean.Parser.Command whereStructInst
forms: Lean.Parser.Level hole imax max paren
forms: Lean.Parser.Tactic case cases change classical discharger dsimp elimTarget exact
forms: Lean.Parser.Tactic first generalizeArg grind induction inductionAlt inductionAltLHS
forms: Lean.Parser.Tactic inductionAlts injection intro location match obtain paren rcases
forms: Lean.Parser.Tactic rcasesPatLo rcasesPatMed rename replace rintro rwRule rwRuleSeq
forms: Lean.Parser.Tactic rwaAt simp simpAll simpArgs simpErase simpLemma simpPre simpStar
forms: Lean.Parser.Tactic simpa simpaArgsRest simpaUsingBang simpaUsingBangArgsRest
forms: Lean.Parser.Tactic solveByElim tacDepIfThenElse tacIfThenElse tacticHave__
forms: Lean.Parser.Tactic tacticLet__ tacticSeq tacticSeq1Indented tacticSeqBracketed
forms: Lean.Parser.Tactic tacticSuffices_ tactic_<;>_ valConfigItem
forms: Lean.Parser.Tactic.Conv conv convSeq convSeq1Indented convSeqBracketed enter
forms: Lean.Parser.Tactic.SolveByElim args erase star
forms: Lean.Parser.Tactic.rcasesPat explicit paren tuple
forms: Lean.Parser.Term anonymousCtor attributes basicFun binderDefault binderTactic
forms: Lean.Parser.Term byTactic byTactic' cdot depArrow explicit explicitBinder forall
forms: Lean.Parser.Term fromTerm fun have haveI hole hygienicLParen implicitBinder
forms: Lean.Parser.Term inferInstanceAs instBinder let letDecl letEqnsDecl letI letIdDecl
forms: Lean.Parser.Term letPatDecl match matchAlt matchAlts matchAltsWhereDecls matchDiscr
forms: Lean.Parser.Term namedArgument paren pipeProj show sorry strictImplicitBinder
forms: Lean.Parser.Term structInst structInstField structInstFieldDef structInstFieldEqns
forms: Lean.Parser.Term structInstFields suffices sufficesDecl syntheticHole tuple
forms: Lean.Parser.Term typeAscription typeSpec
forms: Lean.Parser.Termination decreasingBy terminationBy
forms: Mathlib.Meta macroPattSetBuilder setBuilder term{_|_}_1
forms: Mathlib.Meta.SetNotationForOrder binderPred⊂_ binderPred⊃_ binderPred⊆_
forms: Mathlib.Meta.SetNotationForOrder binderPred⊇_
forms: Mathlib.Notation term∃!_,_ term∃!__,_
forms: Mathlib.Notation3 notation3
forms: Mathlib.Tactic algebraizeTermSeq applyFun convert convert! convertTo convert_to!
forms: Mathlib.Tactic dsimpPercent lift linarithArgsRest scopedNS setArgsRest setTactic
forms: Mathlib.Tactic splitIfs wlog wlog!
forms: Mathlib.Tactic.ByCases byCases!
forms: Mathlib.Tactic.Conv convLHS convRHS
forms: Matrix vecNotation
forms: MonoidAlgebra term__[_]
forms: PiNotation piNotation termΠ__,_
forms: ProbabilityTheory term__[_]
forms: term.pseudo antiquot
forms: token disch discharger →
\ (Not Mathlib's term{_|_}: its { ( a , b ) | a < b } is the set of these pairs for some
\ a < b, not that of the pairs with a < b. Our words say term{_|_}_1.)
\ (Two words of a grammar have the same last name, Term.paren and Level.paren.)
: prefix-is? ( name c-addr u -- flag )
  2dup s" -" lfa-token= if 2drop scalar? else name-is? then ;
: form-is? ( kind entry -- kind flag )
  {: kind entry :}  kind name-last string-text entry name-entry-name lfa-token= if
    kind 0 ctor-get entry name-entry-data count prefix-is? else false then
  kind swap ;
: in-table? ( kind -- flag )
  dup ends-in-text? if own-forms ['] form-is? name-table-seek nip 0<> else
  drop false then ;

\ ---- Where a kind was declared.
name-table: libraries
libraries these-names Init Std Lean Mathlib Batteries
: root-text ( name -- c-addr u )
  begin dup name-pre dup scalar? 0= while nip repeat drop name-last string-text ;
: library-module? ( n -- flag )
  asked-env form-header {: header :}
  header header-modules swap array-get-core 0 ctor-get 0 ctor-get root-text
  libraries name-table-find 0<>  header dec ;
: declared? ( name -- flag )
  counted asked-env counted swap 0 constant-found option-take dup if dec true then ;
: of-library? ( kind -- flag )   \ or of no declaration at all
  dup asked-env swap form-module option-take ?dup if
    nip unbox library-module? else declared? 0= then ;
lf-text set-current
: own-form? ( kind -- flag )
  dup in-table? 0= if drop false exit then
  ak ak-context @ dup if object? then if of-library? else drop true then ;
text-close
bridge-close
base !   \ the BASE this file was loaded with
