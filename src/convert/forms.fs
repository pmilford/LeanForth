\ The converter's table (converter slice 1b; docs/user/CONVERT.md): one
\ row per Lean form, in convert/convert.fs's texts, and the writers of the
\ forms that need logic: binders, sorts and universes, the theorem,
\ tactic blocks, have, intro, induction alternatives, simp's words.
\ convert-text ( c-addr u -- outcome ) converts each theorem of a Lean text
\ (rewritten in place, as syntax/module.fs's parse-each does) and gives
\ parse-each's outcome: a theorem converted goes to the xt at cv cv-sink
\ ( c-addr u -- ) as LeanForth text, one not converted is a comment line
\ there and a line to the xt at cv cv-tell ( c-addr u -- ); cv cv-decl
\ holds a full name to convert that theorem alone (0 0: all).
\ convert-counts ( -- converted refused found ) after it. Untrusted.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ./convert.fs

\ ---- Binders: a name each, its type written again before it ("_" when
\ the text gives none), the binder's word (counted) after it; locals from
\ then on.
: cv-type-or-hole ( type -- ) ?dup if cv-write else s" _" cv-word then ;
: cv-one-binder ( word type name -- word type )
  over cv-type-or-hole over cv-bind cv-newest 3 pick count cv-pair ;
: cv-binder-names ( word type names -- ) ['] cv-one-binder cv-each 2drop ;
\ ( x : T ) and its kin: the names at child 1, the type at 2/1.
: cv-bracketed ( stx word -- )
  swap dup 2 stx-get 1 stx-get swap 1 stx-get cv-binder-names ;
:noname ( stx -- ) dup 3 stx-get cv-must-absent c" explicit:" cv-bracketed ;
writer: explicit
:noname ( stx -- ) c" implicit:" cv-bracketed ; writer: implicit
:noname ( stx -- ) c" strict-implicit:" cv-bracketed ; writer: strict
:noname ( stx -- )
  dup dup 1 stx-get cv-absent? 0= c" an instance binder without a name" cv-must drop
  c" instance:" swap dup 2 stx-get swap 1 stx-get cv-binder-names ;
writer: instance
:noname ( stx -- )
  c" explicit:" swap dup 1 stx-get 1 stx-get swap 0 stx-get cv-binder-names ;
writer: unbracketed
:noname ( stx -- ) c" explicit:" swap dup 3 stx-get swap 1 stx-get cv-binder-names ;
writer: bracketed
: cv-simple-binder ( type name -- type ) c" explicit:" -rot cv-one-binder nip ;
: cv-binder-item ( type item -- type ) \ a name, (x : T), or a bracketed binder
  dup s" Lean.Parser.Term.typeAscription" cv-kind?
  if dup 3 stx-get cv-opt swap 1 stx-get cv-simple-binder drop exit then
  dup cv-node? if dup s" Lean.Parser.Term.hole" cv-kind? 0= if cv-write exit then then
  cv-simple-binder ;
: cv-binder-items ( binders type -- ) swap ['] cv-binder-item cv-each drop ;
:noname ( stx -- ) dup 1 stx-get swap 2 stx-get 1 stx-get cv-binder-items ;
writer: forall-binders
:noname ( stx -- ) dup 0 stx-get swap 1 stx-get 1 stx-get cv-binder-items ;
writer: fun-binders
\ ∃ x ∈ s, p and ∀ x ∈ s, p: x bound with no type, the local the
\ predicate is about (convert.fs's {x}).
:noname ( stx -- ) 0 swap 1 stx-get cv-simple-binder drop cv-mark 1- cv cv-bound ! ;
writer: pred-binder

\ ---- Numbers, sorts, universes.
:noname ( stx -- )
  0 stx-arg cv-text 2dup decimal-digits? over 10 < and 0=
  if 2drop c" a number LeanForth does not read" cv-stop-here then cv-word ;
writer: num
: cv-level ( stx -- )
  dup cv-ident? c" a universe level that is no name" cv-must cv-text cv-word ;
: cv-sort ( stx word -- ) swap 1 stx-get cv-opt ?dup if cv-level then count cv-word ;
:noname ( stx -- ) c" Type" cv-sort ; writer: type
:noname ( stx -- ) c" Sort" cv-sort ; writer: sort
2 cells context-slab: cv-univs   \ the theorem's universe names
: cv-univ? ( c-addr u -- flag )
  cv-univs slab-data 2* cells bounds ?do 2dup i 2@ compare 0=
    if 2drop true unloop exit then 2 cells +loop 2drop false ;
: cv-univ+ ( ident -- ) \ universe NAME, once a name
  cv-name 2dup cv-univ? if 2drop exit then 2dup cv-univs slab-2push cv-room
  cv-line s" universe" cv-pair ;
: cv-sorted? ( stx -- flag )
  dup s" Lean.Parser.Term.type" cv-kind? swap s" Lean.Parser.Term.sort" cv-kind? or ;
: cv-universes ( stx -- ) \ the universe names the sorts under stx give
  dup cv-node? 0= if drop exit then
  dup cv-sorted? if 1 stx-get cv-opt dup cv-ident? if cv-univ+ else drop then exit then
  dup stx-args# 0 ?do dup i stx-arg recurse loop drop ;

\ ---- The theorem: its name, universes, a line per binder group, the
\ statement, := by and the tactics, end NAME.
: cv-block ( seq -- ) 1 cv-deeper cv-write -1 cv-deeper ;
: cv-by ( term -- seq )
  dup s" Lean.Parser.Term.byTactic" cv-kind? c" a proof that is no tactic block" cv-must
  1 stx-get ;
: cv-proof ( val -- )
  dup s" Lean.Parser.Command.declValSimple" cv-kind?
  c" a value that is no := term" cv-must
  dup 2 stx-get cv-must-absent dup 3 stx-get cv-must-absent 1 stx-get cv-by
  cv-line s" :=" cv-word s" by" cv-word cv-block ;
: cv-sig-binder ( binder -- ) cv-line cv-write ;
: cv-declared ( stx -- c-addr u ) 1 stx-get 0 stx-arg cv-name ; \ the name as written
: cv-theorem-head ( stx -- )
  cv-line dup cv-declared s" theorem" cv-pair 1 cv-deeper
  1 stx-get 1 stx-get 1 stx-get ['] cv-univ+ cv-each ;
: cv-signature ( sig -- )
  dup cv-universes dup 0 stx-get ['] cv-sig-binder cv-each 1 stx-get cv-line cv-write
  -1 cv-deeper ;
:noname ( stx -- )
  dup cv-theorem-head dup 2 stx-get cv-signature dup 3 stx-get cv-proof
  cv-line cv-declared s" end" cv-pair ;
writer: theorem

\ ---- Tactics: a line each; the locals a block binds end with it.
: cv-tactic ( stx -- ) dup cv-null? 0= if cv-line then cv-write ;
:noname ( stx -- ) cv-mark >r 0 stx-get ['] cv-tactic cv-each r> cv-unmark ;
writer: tactics
:noname ( stx -- ) s" {" cv-word 1 stx-get cv-block cv-line s" }" cv-word ; writer: cdot
: cv-intro-text ( stx -- c-addr u ) \ a name bound, or _
  dup s" Lean.Parser.Term.hole" cv-kind? if drop s" _" exit then dup 0 cv-bind cv-name ;
: cv-intro-one ( stx -- ) cv-intro-text cv-word ;
: cv-intro-many ( names -- )
  s" by-intro[" cv-word ['] cv-intro-one cv-each s" ]" cv-word ;
: cv-intro-name ( names -- c-addr u ) dup cv-parts if 0 stx-get cv-intro-text else drop
  s" _" then ;
:noname ( stx -- )
  1 stx-get dup cv-parts 1 >
  if cv-intro-many else cv-intro-name s" by-intro:" cv-pair then ;
writer: intro
:noname ( stx -- )
  0 stx-arg dup cv-text s" rfl" compare if cv-intro-one else drop s" rfl" cv-word then ;
writer: pat-name
\ have NAME : T := by ... / := e, have NAME := e, have := e, from the
\ have's letIdDecl decl: its name, type and value; NAME a local then.
: cv-have-id ( letId -- c-addr u ) \ its name; this when it has none
  dup cv-opt dup 0= over s" hygieneInfo" cv-kind? or if 2drop s" this" exit then nip
    cv-name ;
: cv-have-name ( decl -- c-addr u ) 0 stx-get cv-have-id ;
: cv-have-type ( decl -- type | 0 ) 2 stx-get cv-opt dup if 1 stx-get then ;
: cv-have-bind ( decl value -- )
  over cv-have-type swap 2>r cv-have-name 2r> cv-bind-text ;
: cv-have-by ( decl -- )
  dup 4 stx-get over cv-have-type
  c" a have by a tactic block without its type" cv-must drop
  dup cv-have-type cv-write dup cv-have-name s" by-have-by:" cv-pair
  dup 4 stx-get 1 stx-get cv-block cv-line s" by-end" cv-word 0 cv-have-bind ;
: cv-have-say ( decl -- ) \ by-have: with a type, by-have:= without, by-have for this
  dup cv-have-type if cv-have-name s" by-have:" cv-pair exit then
  cv-have-name 2dup s" this" compare
  if s" by-have:=" cv-pair else 2drop s" by-have" cv-word then ;
: cv-have-term ( decl -- )
  dup cv-have-type cv-write? dup 4 stx-get dup cv-whole over cv-have-say cv-have-bind ;
: cv-have-decl ( stx -- decl )
  dup 1 stx-get cv-must-absent 2 stx-get 0 stx-get
  dup s" Lean.Parser.Term.letIdDecl" cv-kind? c" a have that names no hypothesis" cv-must
  dup 1 stx-get cv-must-absent ;
:noname ( stx -- )
  cv-have-decl dup 4 stx-get s" Lean.Parser.Term.byTactic" cv-kind?
  if cv-have-by else cv-have-term then ;
writer: have
\ induction t with | C names => tactics ... by-end.
: cv-alt-ctor ( lhs -- )
  1 stx-get dup 0 stx-get cv-must-absent 1 stx-get cv-name cv-word ;
: cv-alt-lhs ( lhs -- )
  s" |" cv-word dup cv-alt-ctor 2 stx-get ['] cv-intro-one cv-each s" =>" cv-word ;
: cv-alt-body ( alt -- seq ) 1 stx-get 1 stx-get
  dup s" Lean.Parser.Tactic.tacticSeq" cv-kind?
  c" an alternative that is no tactic block" cv-must ;
: cv-alt ( alt -- )
  cv-mark >r cv-line dup 0 stx-get 0 cv-step cv-alt-lhs cv-alt-body cv-block
  r> cv-unmark ;
: cv-alts ( with -- )
  s" by-induction-with" cv-word dup 1 stx-get cv-must-absent 2 stx-get ['] cv-alt cv-each
  cv-line s" by-end" cv-word ;
:noname ( stx -- ) 4 stx-get cv-opt ?dup if cv-alts else s" by-induction" cv-word then ;
writer: induction-with
\ simp and simp_all: no brackets, brackets, or only.
: cv-simp-at ( stx -- k ) \ 0 no arguments, 1 arguments, 2 only
  dup 3 stx-get cv-absent? if 4 stx-get cv-absent? 0= 1 and else drop 2 then ;
: cv-simp-args ( stx -- )
  4 stx-get dup cv-absent? if drop else 1 stx-get ['] cv-write cv-each then ;
: cv-simp-like ( stx table -- )
  over cv-simp-at dup >r swap texts-at cv-word cv-simp-args r> if s" ]" cv-word then ;
texts-begin texts+ by-simp by-simp[ by-simp-only[
texts-end constant cv-simps
texts-begin texts+ by-simp-all by-simp-all[ by-simp-all-only[
texts-end constant cv-simp-alls
:noname ( stx -- ) cv-simps cv-simp-like ; writer: simp
:noname ( stx -- ) cv-simp-alls cv-simp-like ; writer: simp-all

\ ---- The rows. Terms: Lean's notations as the constants their macros
\ give (Init/Prelude.lean, Init/Core.lean, Init/Notation.lean), in
\ LeanForth's order, operands first.
form: «term_+_» 0 2 +
form: «term_-_» 0 2 -
form: «term_*_» 0 2 *
form: «term_/_» 0 2 /
form: «term_%_» 0 2 %
form: «term_^_» 0 2 ^
form: «term_=_» 0 2 =
form: «term_≠_» 0 2 ≠
form: «term_≤_» 0 2 ≤
form: «term_<_» 0 2 <
form: «term_≥_» 0 2 ≥
form: «term_>_» 0 2 >
form: «term_∧_» 0 2 ∧
form: «term_∨_» 0 2 ∨
form: «term_↔_» 0 2 ↔
form: «term¬_» 1 ¬
form: «term_∣_» 0 2 ∣
form: «term_++_» 0 2 HAppend.hAppend
form: «term_×_» 0 2 Prod
form: «term_∈_» 2 0 Membership.mem
form: «term_∉_» 2 0 Membership.mem ¬
form: «term_::_» 0 2 List.cons
form: Lean.Parser.Term.arrow 0 2 →
form: Lean.Parser.Term.app @app
form: Lean.Parser.Term.paren 0- 1
form: Lean.Parser.Term.typeAscription 0- 1 3/0 :
form: Lean.Parser.Term.hole _
form: Lean.Parser.Term.syntheticHole ?_
form: Lean.Parser.Term.anonymousCtor << 1, >>
form: Lean.Parser.Term.prop Prop
form: Lean.Parser.Term.type @type
form: Lean.Parser.Term.sort @sort
form: num @num
form: Lean.Parser.Term.forall @forall-binders 4 *∀
form: Lean.Parser.Term.depArrow 0 2 *∀
form: Lean.Parser.Term.fun 1
form: Lean.Parser.Term.basicFun @fun-binders 3 *fun
form: «term∃_,_» 1 3 *∃
form: Lean.explicitBinders 0
form: Lean.unbracketedExplicitBinders @unbracketed
form: Lean.bracketedExplicitBinders @bracketed
form: Lean.«term∃__,_» @pred-binder 2 4 ∧ *∃
form: Lean.«term∀__,_» @pred-binder 2 4 → *∀
form: Lean.«binderPred∈_» 1 {x} Membership.mem
form: Lean.«binderPred∉_» 1 {x} Membership.mem ¬
form: Lean.«binderPred<_» {x} 1 <
form: Lean.«binderPred≤_» {x} 1 ≤
form: Lean.«binderPred>_» {x} 1 >
form: Lean.«binderPred≥_» {x} 1 ≥
form: Lean.«binderPred≠_» {x} 1 ≠
form: Lean.Parser.Term.explicitBinder @explicit
form: Lean.Parser.Term.implicitBinder @implicit
form: Lean.Parser.Term.strictImplicitBinder @strict
form: Lean.Parser.Term.instBinder @instance
form: Lean.Parser.Term.typeSpec 1
\ The constants heading a notation's type (for dot notation on a local).
head: «term_=_» Eq
head: «term_≠_» Ne
head: «term_≤_» LE.le
head: «term_<_» LT.lt
head: «term_∧_» And
head: «term_∨_» Or
head: «term_↔_» Iff
head: «term¬_» Not
head: «term_×_» Prod
\ The theorem.
form: Lean.Parser.Command.declaration 0 1
form: Lean.Parser.Command.declModifiers 0- 1? 2? 3? 4? 5? 6?
form: Lean.Parser.Command.theorem @theorem
\ Tactics.
form: Lean.Parser.Tactic.tacticSeq 0
form: Lean.Parser.Tactic.tacticSeq1Indented @tactics
form: Lean.cdot @cdot
form: Lean.Parser.Tactic.exact 1! by-exact
form: Lean.Parser.Tactic.apply 1! by-apply
form: Lean.Parser.Tactic.refine 1! by-refine
form: Lean.Parser.Tactic.intro @intro
form: Lean.Parser.Tactic.intros 1? by-intros
form: Lean.Parser.Tactic.tacticHave__ @have
form: Lean.Parser.Tactic.induction 2? 3? 1/0/0? 1/0/1 @induction-with
form: Lean.Parser.Tactic.constructor 1? by-constructor
form: Lean.Parser.Tactic.left 1? by-left
form: Lean.Parser.Tactic.right 1? by-right
form: Lean.Parser.Tactic.tacticRfl by-rfl
form: Lean.Parser.Tactic.assumption by-assumption
form: Lean.Parser.Tactic.contradiction by-contradiction
form: Lean.Parser.Tactic.tacticExfalso by-exfalso
form: Lean.Parser.Tactic.tacticTrivial by-trivial
form: Lean.Parser.Tactic.skip by-skip
form: Lean.Parser.Tactic.done by-done
form: Lean.Parser.Tactic.substVars by-subst-vars
form: Lean.Parser.Tactic.subst 1/0 by-subst
form: Lean.Parser.Tactic.clear 1/0 by-clear
form: Lean.Parser.Tactic.specialize 1 by-specialize
form: Lean.Parser.Tactic.change 1 by-change 2?
form: Lean.Parser.Tactic.rwSeq 1? by-rw[ 2 ] 3
form: Lean.Parser.Tactic.rwa by-rwa[ 1 ]
form: Lean.Parser.Tactic.rwaAt by-rwa[ 1 ] at[ 3 ]
form: Lean.Parser.Tactic.rwRuleSeq 1,
form: Lean.Parser.Tactic.rwRule 1! 0=<-
form: Lean.Parser.Tactic.location 1
form: Lean.Parser.Tactic.locationHyp at[ 0# 1? ]
form: Lean.Parser.Tactic.simp 1? 2? @simp 5
form: Lean.Parser.Tactic.simpAll 1? 2? @simp-all
form: Lean.Parser.Tactic.simpLemma 0? 2! 1=<-
form: Lean.Parser.Tactic.dsimp 1? 2? 3? 4? by-dsimp 5
form: Lean.Parser.Tactic.obtain 3/1/0! by-obtain[ 1 ] 2?
form: Lean.Parser.Tactic.rintro by-rintro[ 1 ] 2?
form: Lean.Parser.Tactic.rintroPat.one 0
form: Lean.Parser.Tactic.rcasesPatMed 0/0
form: Lean.Parser.Tactic.rcasesPatLo 0 1?
form: Lean.Parser.Tactic.rcasesPat.tuple << 1, >>
form: Lean.Parser.Tactic.rcasesPat.one @pat-name
form: Lean.Parser.Tactic.rcasesPat.clear -
form: Lean.Parser.Tactic.rcasesPat.ignore _
form: Lean.Parser.Tactic.rcasesPat.paren 1

\ ---- A theorem: converted whole into cv-out and given to the sink, or
\ not, and a comment line says why.
' cv-app writer: app
: cv-start ( -- )
  0 cv-out slab-cut 0 cv-locals slab-cut 0 cv-argv slab-cut 0 cv-univs slab-cut
  0 cv-names-back 0 cv cv-indent ! 0 cv cv-from ! 0 lf-pf-column ! ;
: cv-full-name ( cmd -- c-addr u )
  parse-namespace rot 1 stx-arg 1 stx-arg 0 stx-arg cv-text cv-join ;
: cv-wanted? ( cmd -- flag ) \ every theorem, or the one --decl names
  cv cv-decl @ 0= if drop true exit then cv-full-name cv cv-decl 2@ compare 0= ;
: cv-ns-line ( word -- ) \ namespace N or end N, around a theorem in a namespace
  parse-namespace dup if cv-line rot count cv-pair else 2drop drop then ;
: cv-sunk ( c-addr u -- ) cv cv-sink @ execute ;
: cv-convert ( cmd -- )
  dup cv-wanted? 0= if drop exit then 1 cv cv-found +! cv-start
  c" namespace" cv-ns-line cv-write c" end" cv-ns-line
  cv-line cv-out slab-data cv-sunk 1 cv cv-done +! ;
: cv-note ( c-addr u -- ) \ into cv-names, which needs no memory: a refusal's line
  cv-names-most cv-names-at - min tuck cv-top swap move cv cv-names-used +! ;
: cv-at-kind ( stx -- ) \ the form, or the token, where the theorem stopped
  s"  (" cv-note dup cv-node? if cv-kind cv-note else dup cv-ident?
  if s" identifier " else s" token " then cv-note cv-text cv-note then s" )" cv-note ;
: cv-at-pos ( stx -- ) \ a node's place is its first token's, if it has one
  dup cv-node? if stx-head dup 0< if drop exit then then
  s"  at " cv-note stx-range drop ps-line-col swap u>decimal cv-note s" :" cv-note
    u>decimal cv-note ;
: cv-full-note ( cmd -- ) \ its full name, as cv-full-name, which may stop
  parse-namespace dup if cv-note s" ." cv-note else 2drop then
  1 stx-arg 1 stx-arg 0 stx-arg cv-text cv-note ;
: cv-told ( -- ) \ the refusal's line: told without its \, and to the sink
  cv cv-names cv-names-at 2dup 2 /string cv cv-tell @ execute cv-sunk s\" \n" cv-sunk ;
: cv-refusal ( cmd -- )
  0 cv-names-back s" \ not converted: " cv-note cv-full-note s" : " cv-note
  cv cv-why @ count cv-note cv cv-at @ ?dup if dup cv-at-kind cv-at-pos then cv-told
  1 cv cv-refused +! ;
: cv-theorem-cmd ( cmd -- )
  0 cv-names-back dup ['] cv-convert catch ?dup if dup cv-throw <> if throw then 2drop
    cv-refusal else drop then ;
: convert-text ( c-addr u -- outcome )
  0 cv cv-done ! 0 cv cv-refused ! 0 cv cv-found ! lf-print-settings 2>r ['] cv-put 0
    lf-print-setup
  ['] cv-theorem-cmd ['] parse-each catch 2r> lf-print-setup throw ;
: convert-counts ( -- converted refused found ) cv cv-done @ cv cv-refused @ cv cv-found @
  ;

base !   \ the BASE this file was loaded with
