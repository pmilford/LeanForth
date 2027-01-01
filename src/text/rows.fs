\ The spellings of a LeanForth text: one table, so that another spelling is a change of
\ one line (docs/design/LEANFORTH_TEXT.md, sections 3, 4 and 11; docs/user/LF_TEXT.md).
\ Untrusted, as read.fs, whose words these are.
\
\ Each row is `spelled` of read.fs; a module that has few words, all its own, brings its
\ rows itself (quoted.fs). A sign that Lean's own source parses has no entry in the
\ grammar's data, so how it binds stands here: sign-row ( level left right "sign" "form"
\ -- ), the last name of its form behind it;
\ sign-row? ( c-addr u -- level left right true | false ). The owner chose `$`,
\ `lean[ ... ]lean` and `var:` on 2026-12-27.
\
\ Example:  s" ->" sign-row? . . . .     \ prints -1 25 0 25
\
\ State: none after loading.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ./structure.fs
require ./quoted.fs
require ./actions.fs
require ./holes.fs
require ./notation.fs
require ./signs.fs
require ./quotations.fs
require ./action-values.fs
require ./grammar.fs

text-open
lf-text-private set-current
\ ---- Commands.
' declaration spelled theorem
' declaration spelled def
' declaration spelled lemma
' declaration spelled abbrev
' declaration spelled alias
' opaque-named spelled opaque
' declaration spelled register_option
' aliases spelled alias[
' instance-named spelled instance
' unnamed spelled example
' variables spelled variable
' variables spelled omit
' any-ended spelled end
' any-assigned spelled :=
: body-over? ( -- flag ) rd rd-phase @ in-body = ;   \ what stands behind is documented
: doc-here ( -- )
  fields-open? if field-doc exit then  body-over? if where-doc else doc-comment then ;
: attributes-here ( "attributes ]" -- )
  fields-open? if field-attributes exit then
  body-over? if where-attributes else attributes then ;
: mark-here ( -- )
  value-awaited? if field-private exit then
  fields-open? if field-marked else marked then ;
' doc-here spelled /--
' structure-named spelled structure
' structure-named spelled class
' inductive-named spelled inductive
' derived spelled deriving[
' where-def spelled where-def
' measured spelled termination-by
' measured-with spelled termination-by[
' measured-by-structure spelled termination-by-structural
' measured-with-structure spelled termination-by-structural[
' decreasing spelled decreasing-by
' parents-begun spelled extends[
' module-comment spelled /-!
' mark-here spelled protected
' mark-here spelled private
' mark-here spelled public
' mark-here spelled noncomputable
' mark-here spelled nonrec
' mark-here spelled meta
' mark-here spelled partial
' mark-here spelled unsafe
' mark-here spelled scoped
' mark-here spelled local
' priority-given spelled priority:
' attributes-here spelled @[
' namespace-named spelled namespace
' block-named spelled section
' opened-one spelled open
' opened-all spelled open[
' scoped-all spelled open-scoped[
' names-command spelled assert_not_exists   ' names-command spelled assert_not_imported
' names-all spelled assert_not_imported[   ' names-all spelled assert_not_exists[
' opened-all spelled export[
' names-command spelled add_decl_doc
' option-set spelled set_option
' attribute-given spelled attribute[
' sign-begun spelled notation
' sign-begun spelled notation3
' sign-begun spelled infix
' sign-begun spelled infixl
' sign-begun spelled infixr
' sign-begun spelled prefix
' sign-begun spelled postfix
' syntax-begun spelled syntax
' scoped-in spelled scoped[
' names-command spelled initialize_simps_projections
' tokens-given spelled initialize_simps_projections[[
' tokens-given spelled recommended_spelling[[
' tokens-given spelled to_dual_name_hint[[
' tokens-given spelled extend_docs[[
' tokens-given spelled deprecated_module[[
' terms-given spelled grind_pattern[[
' value-given spelled to_dual_insert_cast
' value-given spelled to_dual_for
' noted-text spelled #adaptation_note
' names-command spelled universe
' names-all spelled universe[
' names-command spelled include
' names-all spelled include[
' names-all spelled omit[
\ Attributes that change no word's meaning; the report names any other. And what stands
\ in the arguments of an attribute, beside attributes: to_additive[[ ( attr := simp ) ]].
quiet simp simps ext refl symm trans congr gcongr mono norm_cast push_cast grind aesop
quiet fun_prop continuity measurability to_additive to_dual reassoc elementwise mk_iff
quiet inline noinline always_inline nolint inherit_doc deprecated
s" scoped" quiet-options name-entry   quiet-option local existing
quiet-option := = ← ↓ → self none safe unsafe norm low high
\ Words of Lean's, and of Mathlib's, that run a program of the file. (autoParam holds the
\ steps, as data, that Lean runs where a call leaves the argument out.)
program run_tac run_tacq run_conv run_io run_cmd run_elab run_meta by_elab by_elabq
program autoParam _root_.autoParam eval% #eval
program #eval! initialize builtin_initialize register_option
program simproc dsimproc simproc_decl dsimproc_decl
\ A header is Lean's to read, before the first command, and Lean knows no \ comment.
: late-import ( -- )
  s" imports stand before all else, and only /- -/ comments before them:" why+
  s"  Lean itself reads them"
  refuse ;
' late-import spelled import
' late-import spelled module
' late-import spelled prelude

\ ---- Variables, and the words that close them.
' explicit spelled explicit:
' explicit-all spelled explicit:[
' defaulted spelled default:
' defaulted-all spelled default:[
' implicit spelled implicit:
' implicit-all spelled implicit:[
' strict-implicit spelled strict-implicit:
' strict-implicit-all spelled strict-implicit:[
' instance spelled instance:
' untyped spelled var:
' untyped-all spelled var:[
\ In a set, below something: the sign with a colon.
' together spelled together
' narrowed spelled with
' bounded spelled ∈:
' bounded spelled ∉:
' bounded spelled ⊆:
' bounded spelled ⊂:
' bounded spelled ⊇:
' bounded spelled ⊃:
' bounded spelled <:
' bounded spelled ≤:
' bounded spelled >:
' bounded spelled ≥:
' bounded spelled ≠:
' arrow-closed spelled fun   ' arrow-closed spelled @fun
' comma-closed spelled ∀
' comma-closed spelled Π
' exists-closed spelled ∃
' exists-closed spelled ∃!
' exists-closed spelled Σ
' exists-closed spelled Σ'
' set-closed spelled {_|_}
' subtype-closed spelled {_//_}

\ ---- Values.
' itself spelled _
' itself spelled ?_
' itself spelled ..
\ · a + parens is (· + a), a function.
: function-dot ( -- v ) itself with-dot ;
' function-dot spelled ·
' hole-type spelled '_
' itself spelled Prop
' itself spelled nofun
' itself spelled decl_name%
' itself spelled unreachable!
' itself spelled Type*
' itself spelled Sort*
' sort-word spelled Type
' sort-word spelled Sort
\ A variable's arguments, one by one.
: argument-given ( f arg -- v ) ?open 2 ?values applied ;
' argument-given spelled $
' named-argument spelled named:
' kept-apart spelled apart
' in-parentheses spelled parens
' indexed spelled _[_]
' named-pattern spelled _@_

\ ---- Brackets.
bracket: angle-signs ⟨ ⟩
bracket: list-signs [ ]
: angle-opened ( -- ) angle-signs bracket-opened ;
: angle-closed ( v1 .. vn -- v ) angle-signs bracket-closed ;
: list-opened ( -- ) list-signs bracket-opened ;
bracket: set-signs { }
: set-opened ( -- ) set-signs bracket-opened ;
bracket: vector-signs ![ ]
: vector-opened ( -- ) vector-signs bracket-opened ;
bracket: array-signs #[ ]
: array-opened ( -- ) array-signs bracket-opened ;
\ K ⟮ x y ⟯ is K⟮x, y⟯: the field K with x and y in it.
bracket: adjoined-signs ⟮ ⟯
: adjoined-begun ( v -- v ) ?open 1 ?values adjoined-signs bracket-opened ;
: adjoined ( v v1 .. vn -- v )
  adjoined-signs bracket-closed swap at-the-left swap part+ ;
bracket: tuple-signs ( )
: tuple-opened ( -- ) tuple-signs bracket-opened ;
: items-closed ( v1 .. vn -- v ) newest-style bracket-closed ;
' items-closed at-square list-signs closes
' items-closed at-square set-signs closes
' items-closed at-square vector-signs closes
' items-closed at-square array-signs closes
: tuple-ended ( v1 .. vn -- v ) tuple-signs tuple-closed ;
' tuple-ended at-square tuple-signs closes
: list-closed ( v1 .. vn -- | v ) at-square closed-by ;
' angle-opened spelled <<
' angle-closed spelled >>
' list-opened spelled [
' list-closed spelled ]
' set-opened spelled set[
' vector-opened spelled ![   ' array-opened spelled #[
' adjoined-begun spelled ⟮
' adjoined spelled ⟯
' tuple-opened spelled tuple[

\ ---- Comments.
' line-skipped spelled \
' comment-skipped spelled /-

\ ---- Lean text, for what has no spelling here.
: lean-opener ( -- c-addr u ) s" lean[" ;
: lean-closer ( -- c-addr u ) s" ]lean" ;
: lean-piece ( "text ]lean" -- | v ) lean-closer lean-text ;
' lean-piece spelled lean[
:noname ( "text" -- p ) lean-begun lean-closer lean-to ; is lean-part
:noname ( c-addr u -- flag ) lean-opener lfa-token= ; is lean-opener?

\ ---- Steps. by-NAME needs no row where it is Lean's NAME, with no value or with one.
' steps-begun spelled by
' steps-ended spelled by-end
' goal-begun spelled {
' goal-ended spelled }
' if-named spelled by-if:   ' if-unnamed spelled by-if
' then-step spelled <;>
' each-begun spelled <;>[
' located spelled at[
' using-name spelled using:
' generalized spelled generalizing[
' with-names spelled with[
' using-given spelled by-using
\ ( "patterns ]" -- ): the names in them are new.
' patterned spelled by-intro[
' patterned spelled by-intros[
' patterned spelled by-rintro[
' patterned spelled by-funext[
' patterned spelled by-rename-i[
\ ( "names ]" -- ): names that are there.
' names-given spelled by-unfold[
' names-given spelled by-delta[
\ The same, and the step takes them away; and ( v -- ), for one.
' names-gone spelled by-subst[
' names-gone spelled by-clear[
' names-gone spelled by-revert[
' value-gone spelled by-subst
' value-gone spelled by-clear
' value-gone spelled by-revert
\ ( v "pattern ]" -- )
' taken-apart spelled by-rcases[
' equation spelled equation:
' obtained spelled by-obtain[
\ ( v1 .. vn -- ) with commas and no brackets
' commas-begun spelled by-exists[
' commas-begun spelled by-use[
' chain-begun spelled calc[
' struct-begun spelled struct[
' if-begun spelled if:
' if-ended spelled then-else
step-row let-begun let let:
step-row let-begun have have:
step-row let-begun letI letI:
step-row let-begun haveI haveI:
step-row valued-let-begun let let:=
step-row valued-let-begun letI letI:=
step-row valued-let-begun haveI haveI:=
step-row valued-let-begun have have:=
' let-ended spelled in
' shown spelled show
' inferred spelled inferInstanceAs
' dsimped spelled dsimp%
' taken-in spelled $(_)
' fun-arms spelled fun[
' match-arms spelled match[
' fields-begun spelled where
' field-begun spelled field
' constructor-begun spelled constructor
' by-chain-begun spelled by-calc[
\ Steps with steps in them, up to by-end.
' block-begun spelled by-all-goals
' block-begun spelled by-any-goals
' block-begun spelled by-try
' block-begun spelled by-repeat
' block-begun spelled by-focus
' block-begun spelled by-repeat'
' block-begun spelled by-with-reducible
' block-begun spelled by-with-reducible-and-instances
' block-begun spelled by-with-unfolding-all
' block-begun spelled by-fail-if-success
' block-begun spelled by-iterate
' group-begun spelled by-parens
' match-begun spelled by-match-with
' first-begun spelled by-first
' conv-begun spelled by-conv
' conv-begun spelled by-conv-lhs
' conv-begun spelled by-conv-rhs
' conv-begun spelled by-conv-at:
' conv-begun spelled by-conv-lhs-at:
' conv-begun spelled by-conv-rhs-at:
' conv-begun spelled by-conv-in
' conv-begun spelled by-conv-lhs-in
' conv-begun spelled by-conv-rhs-in
' case-begun spelled by-case:
' next-begun spelled by-next
' numbered-begun spelled by-on-goal
' numbered-begun spelled by-slice-lhs
' numbered-begun spelled by-slice-rhs
' values-step spelled by-cases
' values-step spelled by-induction
' cases-begun spelled by-cases-with
' cases-begun spelled by-induction-with
' arm spelled |
' arm-assigned spelled =>
\ typed-step ( T e "name" -- ), valued-step ( e "name" -- ), the others ( | T "name" -- )
step-row typed-step have by-have:
step-row typed-step haveI by-haveI:
step-row typed-step let by-let:
step-row typed-step letI by-letI:
step-row typed-step set by-set:
step-row typed-step replace by-replace:
step-row valued-step have by-have:=
step-row valued-step let by-let:=
step-row valued-step haveI by-haveI:=
step-row valued-step letI by-letI:=
step-row valued-step set by-set:=
step-row valued-step replace by-replace:=
' this-had spelled by-have
step-row by-cases-named by_cases by-cases:
step-row by-cases-named by_cases! by-cases!:
step-row named-of-type by_contra by-by-contra:
step-row named-of-type by_contra! by-by-contra!:
step-row by-cases-named wlog by-wlog:
step-row by-cases-named wlog! by-wlog!:
' patterned spelled by-by-contra![
' lifted spelled by-lift
' lifted spelled by-lift-using
' patterned spelled by-ext1[
' patterned spelled by-introv[
' depth-named spelled by-ext:   ' depth-alone spelled by-ext
' depth-patterned spelled by-ext[
' cleared-except spelled by-clear-except[
' setting-given spelled setting:
' rules-given spelled add[   ' rules-given spelled erase[
' discharger-begun spelled disch[   ' discharger-begun spelled discharger[
' sufficed spelled by-suffices:
' tfae-step spelled by-tfae-have:
' chosen spelled by-choose[
' chosen spelled by-choose![
' fact spelled by-fact
' fact-again spelled by-replace
' local-def spelled by-def
\ Items of a list.
' leftward spelled <-
' simp-early spelled ↓
' simp-early spelled ↑
' erased spelled -'
\ How grind uses a rule: Lean's sign before the term, as its messages show it.
' grind-marked spelled [=]   ' grind-marked spelled [=_]   ' grind-marked spelled [_=_]
' grind-marked spelled [→]   ' grind-marked spelled [←]   ' grind-marked spelled [←=]
' grind-marked spelled [⇒]   ' grind-marked spelled [⇐]
' grind-marked spelled [.]   ' grind-marked spelled [·]   ' grind-marked spelled [usr]
' grind-marked spelled [cases]   ' grind-marked spelled [intro]
' grind-marked spelled [ext]   ' grind-marked spelled [inj]
' all-hypotheses spelled '*
' named-hole spelled ?:
:noname ( "text ]lean" -- ) lean-begun lean-closer lean-to lean-step ;
spelled by-lean[
: step-opener ( -- c-addr u ) s" by-lean[" ;
:noname ( "text ]lean" -- ) lean-begun lean-closer lean-to lean-act ;
spelled do-lean[
: act-opener ( -- c-addr u ) s" do-lean[" ;

\ ---- Signs of Lean's own source (Lean/Parser/Term.lean: arrow, subst): they take any
\ term at their left, and at their right one that can hold the same sign again.
name-table: sign-rows
: sign-row ( level left right "sign" "form" -- )
  parse-name sign-rows name-entry rot , swap , ,  parse-name counted, ;
25 0 25 sign-row → arrow   25 0 25 sign-row -> arrow   75 0 75 sign-row ▸ subst

\ ---- Notations whose kind has another name than their pattern, or whose word has.
kind-row ¬ term¬_
kind-row if_then_else_ termIfThenElse
kind-row bif_then_else_ boolIfThenElse
kind-row _on_ term_On_
kind-row ↑_ coeNotation
kind-row ⇑_ coeFunNotation
kind-row ↥_ coeSortNotation
kind-row ∑ bigsum
kind-row ∏ bigprod
kind-row 𝔼 bigexpect
kind-row _⟦_⟧ term__⟦_⟧
kind-row _=ᶠ[_]_ eventuallyEqStx
kind-row _≤ᶠ[_]_ eventuallyLEStx
kind-row _→ₑ[_]_ MulActionHomLocal≺
kind-row _→[_]_ MulActionHomIdLocal≺
kind-row _→ₑ+[_]_ DistribMulActionHomLocal≺
kind-row _→+[_]_ DistribMulActionHomIdLocal≺
kind-row _→ₑ*[_]_ MulDistribMulActionHomLocal≺
kind-row _→*[_]_ MulDistribMulActionHomIdLocal≺
kind-row _→ₑ+*[_]_ MulSemiringActionHomLocal≺
kind-row _→+*[_]_ MulSemiringActionHomIdLocal≺
kind-row ∘ₗ compNotation
kind-row ≪≫ₗ transNotation
kind-row 𝓝[≠]_ nhdsNE
kind-row 𝓝[≥]_ nhdsGE
kind-row 𝓝[≤]_ nhdsLE
kind-row 𝓝[>]_ nhdsGT
kind-row 𝓝[<]_ nhdsLT
kind-row IsOpen[_] IsOpen_of
kind-row IsClosed[_] IsClosed_of
kind-row IsClopen[_] IsClopen_of
kind-row closure[_] closure_of
kind-row Continuous[_,_] Continuous_of
kind-row delta%_ deltaStx
kind-row beta%_ betaStx
kind-row |_| term|___|
kind-row _[_]! term__[_]_!
kind-row _[_]? term__[_]_?
kind-row mod_cast modCast
kind-row fast_instance% fastInstance
kind-row congr(_) termCongr
name-table: binding-signs
s" →" binding-signs name-entry   s" ->" binding-signs name-entry
s" ×" binding-signs name-entry   s" ×'" binding-signs name-entry
:noname ( c-addr u -- flag ) binding-signs name-table-find 0<> ; is binding-sign?
lf-text set-current
: sign-row? ( c-addr u -- level left right true | false )
  sign-rows name-table-find dup 0= if exit then
  name-entry-data dup @ swap cell+ dup @ swap cell+ @ true ;
lf-text-private set-current

\ ---- Where reading goes on after a refusal: at the words that begin a command.
opener theorem  opener def  opener lemma  opener abbrev  opener instance  opener example
opener namespace  opener section  opener open  opener open[  opener variable
opener omit  opener omit[
opener add_decl_doc
opener export[  opener universe  opener universe[  opener alias  opener alias[
opener attribute[
opener structure  opener class  opener inductive
opener opaque  opener register_option  opener syntax
opener macro  opener elab  opener macro_rules  opener elab_rules
opener simproc_decl  opener dsimproc_decl  opener simproc  opener dsimproc
opener initialize  opener builtin_initialize
opener @[  opener /--  opener /-!
opener notation  opener notation3  opener infix  opener infixl  opener infixr
opener prefix  opener postfix  opener scoped[  opener initialize_simps_projections
opener initialize_simps_projections[[
opener recommended_spelling[[  opener to_dual_name_hint[[  opener extend_docs[[
opener deprecated_module[[
opener grind_pattern[[  opener to_dual_insert_cast  opener to_dual_for
opener scoped  opener local  opener priority:
opener protected  opener private  opener public  opener noncomputable
:noname ( c-addr u -- flag )
  2dup lean-opener lfa-token= if 2drop between? exit then
  openers name-table-find 0<> ; is command-begins?
:noname ( "text" c-addr u -- flag )
  2dup s" \" lfa-token= if 2drop line-skipped true exit then
  2dup s" /-" lfa-token= if 2drop comment-skipped true exit then
  lean-opener lfa-token= dup if lean-closer lean-to drop then ; is passed-over?

' ascribed-to-none spelled :)

text-close
base !   \ the BASE this file was loaded with
