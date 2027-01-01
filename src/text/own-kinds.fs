\ Which nodes of Lean's tree are forms of Lean or of a library that has words here. Lean
\ calls each form by a name, the kind of its nodes: Lean.Parser.Term.fun. A file can call
\ one of its own Mine.fun, or Lean.Parser.Term.fun if no module of Lean's that has it is
\ imported, and mean something else by it. So one word answers for all tables that write
\ a tree as words (words.fs): it asks for the whole name and for the module that declares
\ it. Untrusted: a wrong answer here leaves a command as Lean text, or writes and accepts
\ one whose words tell of another form.
\
\   own-form? ( kind -- flag )   \ a Name, borrowed: it stands below with its whole name,
\       and library-kind? is true of it
\   library-kind? ( kind -- flag )   \ a module of Lean's or of a library below declares
\       it, or no module does and Lean's parser has it from the start. A module is known
\       by its folder: that of Mathlib has Mathlib/Init.olean, and a Mathlib.Mine beside
\       your own files has not. (A module that you add to a copy of Mathlib's folder is
\       taken for Mathlib's.)
\   forms: PREFIX NAME ..   \ a line of the table; - for no prefix
\
\ Example:  within `asking`,  stx 1 ctor-get own-form?   \ of ( a ) : true
\
\ State: one record in the task's context, fo: which libraries' folders were looked at.
\ Cost: a scan of the table for a kind with a last name in it, and two look-ups in the
\ environment.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ./ask.fs
require ../lib/name-table.fs
require ../rt/array.fs
require ../bridge/add-decl.fs
require ../bridge/module-parts.fs
require ../bridge/text-imports.fs

bridge-open
text-open
lf-text-private set-current
name-table: own-forms
: forms: ( "prefix" "names" -- )
  parse-name begin parse-name dup while own-forms name-entry 2dup counted, repeat
  2drop 2drop ;
forms: - DistribMulActionHomIdLocal≺ DistribMulActionHomLocal≺ MulActionHomIdLocal≺
forms: - MulActionHomLocal≺ MulDistribMulActionHomIdLocal≺ MulDistribMulActionHomLocal≺
forms: - MulSemiringActionHomIdLocal≺ MulSemiringActionHomLocal≺ adaptationNoteCmd
forms: - boolIfThenElse char choice coeFunNotation coeNotation coeSortNotation group
forms: - hygieneInfo interpolatedStrKind lemma null num rawNatLit scientific str
forms: - prioDefault prioHigh prioLow prioMid
forms: - tacticBy_cases_:_ tacticFunext___ term#[_,] termDepIfThenElse termIfLet
forms: - termIfThenElse
forms: - termS!_ term[_] term__[_] term__[_]_! term__[_]_? term{_:_//_} term{_}
forms: - term|___| term¬_ termΣ'_,_ termΣ_,_ term∃_,_
forms: AddMonoidAlgebra term__[_]
forms: Batteries.ExtendedBinder extBinderCollection extBinders
forms: Batteries.Tactic byContra congrConfigWith exacts seq_focus tacticOn_goal_=>_
forms: Batteries.Tactic.Alias alias aliasLR
forms: BigOperators BigOpWith bigOpBinderCollection bigOpBinders bigexpect bigprod
forms: BigOperators bigsum
forms: Filter eventuallyEqStx eventuallyLEStx
forms: Function term_On_
forms: HahnSeries term__⟦_⟧
forms: IntermediateField term_⟮_,,⟯
forms: Lean binderIdent binderPred<_ binderPred>_ binderPred∈_ binderPred∉_ binderPred≠_
forms: Lean binderPred≤_ binderPred≥_ binderPred⊂_ binderPred⊃_ binderPred⊆_
forms: Lean binderPred⊇_ bracketedExplicitBinders calc calcTactic cdot doElemTrace[_]__
forms: Lean explicitBinders modCast termM!_ termThrowErrorAt____ termThrowError__
forms: Lean term_Matches_| term∀__,_ term∃__,_ unbracketedExplicitBinders
forms: Lean.Elab.Tactic clearExceptTactic
forms: Lean.Elab.Tactic.Ext ext tacticExt1___
forms: Lean.Elab.Term termSort* termType*
forms: Lean.Option registerOption
forms: Lean.Parser command_Dsimproc_decl_(_):=_ command_Simproc_decl_(_):=_
forms: Lean.Parser command__Dsimproc__[_]_(_):=_ command__Simproc__[_]_(_):=_
forms: Lean.Parser.Command abbrev addDocString assertNotExists assertNotImported
forms: Lean.Parser.Command attribute declModifiers declValEqns declValSimple declaration
forms: Lean.Parser.Command definition deprecated_module docComment end eoi eraseAttr
forms: Lean.Parser.Command elab elab_rules elabTail macro macroArg
forms: Lean.Parser.Command macroRhs macroTail macro_rules quot
forms: Lean.Parser.Command example exit export grindPattern in include inductive
forms: Lean.Parser.Command initialize initializeKeyword
forms: Lean.Parser.Command initialize_simps_projections instance mixfix moduleDoc
forms: Lean.Parser.Command namespace notation omit opaque open openHiding openOnly
forms: Lean.Parser.Command openScoped openSimple optDeriving recommended_spelling
forms: Lean.Parser.Command section set_option structCtor structExplicitBinder
forms: Lean.Parser.Command structImplicitBinder structInstBinder structSimpleBinder
forms: Lean.Parser.Command structure syntax syntaxAbbrev theorem universe variable
forms: Lean.Parser.Command whereStructInst
forms: Lean.Parser.Level addLit hole max paren
forms: Lean.Parser.Tactic allGoals anyGoals case cases classical clear configItem delta
forms: Lean.Parser.Tactic discharger failIfSuccess first focus generalize grindErase
forms: Lean.Parser.Tactic grindLemma grindParam induction intro intros location
forms: Lean.Parser.Tactic locationHyp locationType match negConfigItem obtain open
forms: Lean.Parser.Tactic optConfig paren posConfigItem rcases rcasesPatLo rcasesPatMed
forms: Lean.Parser.Tactic quot quotSeq seq1
forms: Lean.Parser.Tactic renameI repeat' replace revert rintro rwRule rwaAt set_option
forms: Lean.Parser.Tactic show simpErase simpLemma simpStar simpaArgsRest simpaUsingBang
forms: Lean.Parser.Tactic simpaUsingBangArgsRest subst tacDepIfThenElse tacIfThenElse
forms: Lean.Parser.Tactic tacticHaveI__ tacticHave__ tacticLetI__ tacticLet__
forms: Lean.Parser.Tactic tacticNext_=>_ tacticRepeat_ tacticSeq tacticSeq1Indented
forms: Lean.Parser.Tactic tacticSuffices_ tacticTry_ tactic_<;>_ unfold valConfigItem
forms: Lean.Parser.Tactic withReducible withReducibleAndInstances withUnfoldingAll
forms: Lean.Parser.Tactic.Conv allGoals anyGoals arg argArg case clear conv
forms: Lean.Parser.Tactic.Conv convSeq convSeq1Indented delta enter ext failIfSuccess
forms: Lean.Parser.Tactic.Conv first
forms: Lean.Parser.Tactic.Conv focus fun paren unfold
forms: Lean.Parser.Tactic.SolveByElim arg erase star
forms: Lean.Parser.Tactic.rcasesPat clear explicit one paren tuple
forms: Lean.Parser.Tactic.rintroPat binder one
forms: Lean.Parser.Term anonymousCtor app attrInstance attributes basicFun binderDefault
forms: Lean.Parser.Term binderTactic byTactic byTactic' cdot clear configItem declName
forms: Lean.Parser.Term depArrow do doBreak doCatch doContinue doDbgTrace doExpr doFor
forms: Lean.Parser.Term doHave doIf doIfLet doIfLetBind doIfProp doLet doLetArrow
forms: Lean.Parser.Term doLetElse doMatch doNested doReassign doReassignArrow doRepeat
forms: Lean.Parser.Term doReturn doSeqBracketed doSeqIndent doSeqItem doTry doUnless
forms: Lean.Parser.Term doWhile
forms: Lean.Parser.Term dotIdent
forms: Lean.Parser.Term doubleQuotedName dynamicQuot quot
forms: Lean.Parser.Term ellipsis explicit explicitBinder explicitUniv
forms: Lean.Parser.Term forall fromTerm fun have haveI hole implicitBinder
forms: Lean.Parser.Term inferInstanceAs instBinder let letEqnsDecl letI letId letIdDecl
forms: Lean.Parser.Term letPatDecl macroDollarArg match matchAlts namedArgument
forms: Lean.Parser.Term namedPattern negConfigItem nestedAction nofun omission open
forms: Lean.Parser.Term panic paren pipeProj posConfigItem proj prop quotedName
forms: Lean.Parser.Term set_option show sorry sort stateRefT strictImplicitBinder
forms: Lean.Parser.Term structInst structInstField structInstFieldDef
forms: Lean.Parser.Term structInstFieldEqns subst
forms: Lean.Parser.Term syntheticHole termReturn tuple type typeAscription valConfigItem
forms: Lean.Parser.Term termTry unreachable unsafe
forms: Lean.Parser.Termination terminationBy
forms: LinearEquiv transNotation
forms: LinearMap compNotation
forms: Mathlib.Elab.FastInstance fastInstance
forms: Mathlib.Linter.HaveILetI tacticHaveI__ tacticLetI__
forms: Mathlib.Meta macroPattSetBuilder setBuilder
forms: Mathlib.Meta.SetNotationForOrder binderPred⊂_ binderPred⊃_ binderPred⊆_
forms: Mathlib.Meta.SetNotationForOrder binderPred⊇_
forms: Mathlib.Notation term∃!_,_ term∃!__,_
forms: Mathlib.Notation3 notation3
forms: Mathlib.Tactic dsimpPercent introv lift linarithArgsRest scopedNS setTactic
forms: Mathlib.Tactic tacticApply_At_ tacticSuffices_ useSyntax wlog wlog!
forms: Mathlib.Tactic.ByCases byCases!
forms: Mathlib.Tactic.ByContra byContra!
forms: Mathlib.Tactic.Choose choose tacticChoose!___Using_
forms: Mathlib.Tactic.Conv convLHS convRHS withReducible
forms: Mathlib.Tactic.ExtendDocs commandExtend_docs__Before__After_
forms: Mathlib.Tactic.HaveI doElemHaveI'_ doElemLetI'_
forms: Mathlib.Tactic.Order orderArgs
forms: Mathlib.Tactic.Slice sliceLHS sliceRHS
forms: Mathlib.Tactic.TFAE tfaeHave
forms: Mathlib.Tactic.TFAE.Parser binder tfaeHaveIdDecl
forms: Mathlib.Tactic.TermCongr termCongr
forms: Mathlib.Tactic.ToDual commandTo_dual_for_:=_ commandTo_dual_insert_cast_:=_
forms: Mathlib.Tactic.ToDual commandTo_dual_name_hint__,,
forms: Mathlib.Util.TermReduce betaStx deltaStx
forms: Matrix vecNotation
forms: MonoidAlgebra term__[_]
forms: PiNotation piNotation termΠ__,_
forms: ProbabilityTheory term__[_]
forms: Qq matcher termQ(__) termQ(__)_1
forms: Std termF!_
forms: Topology Continuous_of IsClopen_of IsClosed_of IsOpen_of closure_of nhdsGE nhdsGT
forms: Topology nhdsLE nhdsLT nhdsNE
\ (R[M] is said by several of the same last name; the set braces of term{_|_} are Lean's,
\ those of our words Mathlib's setBuilder.)
: prefix-is? ( name c-addr u -- flag )
  2dup s" -" lfa-token= if 2drop scalar? else name-is? then ;
: form-is? ( kind entry -- kind flag )
  {: kind entry :}  kind name-last string-text entry name-entry-name lfa-token= if
    kind name-pre entry name-entry-data count prefix-is? else false then
  kind swap ;
: in-table? ( kind -- flag ) own-forms ['] form-is? name-table-seek nip 0<> ;

\ ---- The libraries, each with a module that its folder has. The number is its bit.
begin-structure /folders
  field: fo-looked   \ the libraries that were asked for
  field: fo-there    \ and those whose module is in the folder that Lean takes for them
end-structure
/folders context-record: fo
name-table: libraries
: library: ( bit "name" "module" -- )
  parse-name libraries name-entry , parse-name counted, ;
1 library: Init Init.Prelude         2 library: Std Std.Data
4 library: Lean Lean.Parser          8 library: Mathlib Mathlib.Init
16 library: Batteries Batteries.Logic   32 library: Aesop Aesop.Main
64 library: Qq Qq.Macro              128 library: ProofWidgets ProofWidgets.Data.Html
256 library: Plausible Plausible.Testable
\ (No folder has a library that came with the seeds alone.)
: in-its-folder? ( c-addr u -- flag )
  msg-new name-of-text 0 box module-file
  dup io-result-is-ok if io-result-take-value there? else dec true then ;
: looked-at ( entry -- )
  name-entry-data dup @ dup fo fo-looked +!
  swap cell+ count in-its-folder? and fo fo-there +! ;
: its-folder? ( entry -- flag )
  dup name-entry-data @ dup fo fo-looked @ and 0= if over looked-at then
  fo fo-there @ and nip 0<> ;
: root-text ( name -- c-addr u ) name-root name-last string-text ;
: library-module? ( n -- flag )
  asked-env environment-header {: header :}
  header header-modules swap array-get-core 0 ctor-get 0 ctor-get root-text
  libraries name-table-find dup if its-folder? then  header dec ;

\ ---- Kinds that nobody declares.
: declared? ( name -- flag )
  counted asked-env counted swap 0 constant-found option-take dup if dec true then ;
defer built-in-kind? ( kind -- flag )   \ cli/text.fs: Lean's parser has it from the start
\ $x has the name of what it stands for before its own.
: of-antiquote? ( kind -- flag ) s" antiquot" last-part? ;
\ $xs* and $xs,* : no parser has their kinds as its own.
: of-splice? ( kind -- flag )
  dup s" many.antiquot_suffix_splice" name-is?
  swap s" sepBy.antiquot_suffix_splice" name-is? or ;
: of-term? ( kind -- flag ) s" term.pseudo" name-is? ;   \ $h, as any term
: undeclared-own? ( kind -- flag )
  {: kind :}  kind built-in-kind? if kind declared? 0= else false then ;
: other-kind? ( kind -- flag )   \ one of no module
  dup of-splice? if declared? 0= exit then
  dup of-term? if drop true else undeclared-own? then ;
: asked-kind? ( kind -- flag ) recursive
  dup ends-in-text? 0= if drop false exit then
  dup asked-env swap module-index option-take ?dup if nip unbox library-module? exit then
  dup of-antiquote? if name-pre asked-kind? exit then
  other-kind? ;
\ (Outside `asking`, in a test with trees alone, all kinds are taken for a library's.)
: nothing-to-ask? ( -- flag ) ak ak-context @ dup if object? then 0= ;
lf-text set-current
: library-kind? ( kind -- flag ) nothing-to-ask? if drop true else asked-kind? then ;
: own-form? ( kind -- flag )
  nothing-to-ask? if drop true exit then
  dup in-table? over of-antiquote? or over of-splice? or
  if library-kind? else drop false then ;
text-close
bridge-close
base !   \ the BASE this file was loaded with
