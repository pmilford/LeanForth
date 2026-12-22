\ Lean 4.35.0's lean_mk_cases_on (Lean.mkCasesOnImp, src/library/constructions/
\ cases_on.cpp; docs/development/BRIDGE.md, "casesOn"): the definition T.casesOn of an
\ inductive type T, from the type of its recursor T.rec: the parameters, T's own motive,
\ the indices and the major premise, then the minor premises of T's constructors without
\ their induction hypotheses; its value applies T.rec, with PUnit for the motives of the
\ block's other types and PUnit.unit for their minor premises. C++ in Lean, so written
\ here; untrusted: Lean's elaborator adds the definition, which LeanForth's kernel checks.
\
\ mk-cases-on ( kenv name -- r ), a runtime word of lf-rt: kenv, a Kernel.Environment,
\ consumed, name borrowed; r is Except.ok of the Declaration, or Except.error of
\ unknownConstant (T or T.rec) or other (T is no inductive type), as Lean's.
\
\ Example (the seeds of Lean loaded and bound):
\   kenv s" Bool" dotted mk-cases-on   \ Except.ok of def Bool.casesOn
\
\ How: every binder of T.rec's type is opened (lctx.fs), so its arguments are the locals
\ from 0 on: parameters, motives, minor premises, indices, major premise. A binder of a
\ minor premise is an induction hypothesis when its type ends in an application of a
\ motive; Lean's recursors have them after the fields. Cost: that of closing the
\ telescopes (lctx.fs), a minor premise opened twice.
\ State: one context record, co; one construction at a time, and none while
\ inductive.fs builds (both use lctx.fs's build).

base @ decimal
require ../lib/find.fs
require ./session.fs
require ./inductive.fs

bridge-open
lf-bridge-private set-current
begin-structure /co
  field: co-rec             \ T.rec's RecursorVal (borrowed)
  field: co-main            \ the local that is T's own motive
  field: co-unit            \ PUnit and PUnit.unit at the motives' universe
  field: co-star
  2 cells +field co-minors  \ telescope: casesOn's minor premises
end-structure
/co context-record: co

\ ---- The first local of each part of T.rec's arguments.
: motives# ( -- n ) co co-rec @ recv-motives# unbox ;
: minors# ( -- n ) co co-rec @ recv-minors# unbox ;
: motive0 ( -- i ) co co-rec @ recv-params# unbox ;
: minor0 ( -- i ) motive0 motives# + ;
\ The indices and the major premise, a telescope.
: targets ( -- first n ) minor0 minors# + co co-rec @ recv-indices# unbox 1+ ;

\ ---- Motives.
\ c := As -> Sort u with u for its end, its binders made by xt (mk_pi_unit, mk_fun_unit).
: over-unit ( c xt -- e ) {: c xt :}
  c pi? 0= if co co-unit @ exit then
  c binding-name counted c binding-domain counted c binding-body xt recurse counted 0
  xt execute lx-keep ;
\ The motive (a local) that e, under its binders, is an application of, or -1.
: motive-of ( e -- i | -1 )
  begin dup pi? while binding-body repeat get-app-fn
  motives# [: ( f k -- f flag ) motive0 + local over expr-eqv 0<> ;] find-index
  if motive0 + else -1 then ;
: open-pis ( e -- end ) begin dup pi? while open-pi repeat ;
: main? ( e -- flag ) motive-of co co-main @ = ;
: motive-arg ( i -- e )
  dup co co-main @ = if local else local-type ['] expr-mk-lambda over-unit then ;

\ ---- Minor premises.
\ The Pi whose domain, a hypothesis of another type's motive, ends in PUnit instead.
: unit-domain ( pi -- pi' ) {: p :}
  p binding-name counted p binding-domain ['] expr-mk-forall over-unit counted
  p binding-body counted p binding-info expr-mk-forall lx-keep ;
: field-opened ( pi -- body field? )
  dup binding-domain motive-of dup 0< if drop open-pi true exit then
  co co-main @ <> if unit-domain then open-pi false ;
\ Minor premise i's binders opened: its end, their telescope, and how many are fields.
: minor-opened ( i -- e first n fields# )
  0 locals# {: fields first :} local-type
  begin dup pi? while field-opened if fields 1+ to fields then repeat
  first locals-since fields ;
\ A minor premise of T's without its hypotheses; box 0 for another type's.
: main-minor ( i -- type | nil )
  minor-opened {: e first n fields :}
  e main? if e first fields ['] expr-mk-forall close else 0 box then ;
\ The types first: a telescope is made without a break.
: minor-types ( -- array )
  mk-empty-array minors# 0 ?do minor0 i + main-minor counted array-push loop lx-keep ;
: minor-local ( i type -- )
  dup scalar? if 2drop else over local-name swap rot local-info local+ then ;
: minors-made ( -- )
  minor-types locals# swap
  minors# 0 ?do minor0 i + over i array-uget-borrowed minor-local loop drop
  locals-since co co-minors 2! ;
\ T.rec's minor premise i: casesOn's own (m, the next one's local) at the fields.
: minor-arg ( m i -- m' e )
  minor-opened {: m e first n fields :}
  e main? if m 1+ m local first fields ap-locals else m co co-star @ then
  first n ['] expr-mk-lambda close ;

\ ---- The definition.
: motives-ap ( e -- e' ) motives# 0 ?do motive0 i + motive-arg ap loop ;
: minors-ap ( e -- e' )
  co co-minors 2@ drop   \ the first of casesOn's minor premises
  minors# 0 ?do minor0 i + minor-arg rot swap ap swap loop drop ;
: rec-app ( levels -- e )
  co co-rec @ val-name swap const  0 motive0 ap-locals
  motives-ap minors-ap targets ap-locals ;
: under-params ( e xt -- e' ) {: xt :}
  co co-minors xt closed  targets xt close  co co-main @ 1 xt close  0 motive0 xt close ;
: unit-at ( level c-addr u -- e ) dotted lx-keep swap 0 box cons-kept const ;
\ T's elimination level: 0 when T.rec has no universe parameter of its own.
: elim-level ( ind-val levels -- level )
  co co-rec @ val-params list-length rot val-params list-length =
  if drop 0 box else hd then ;
: units! ( level -- )
  dup s" PUnit" unit-at co co-unit ! s" PUnit.unit" unit-at co co-star ! ;
\ T's place among the block's types.
: place ( name list -- k | -1 )
  0 swap [: ( name k x -- name k' y ) 2 pick name= if dup 1+ else 1+ 0 then ;] list-first
  nip nip 1- ;
: cases-name ( name -- n ) counted s" casesOn" msg-new name-mk-str lx-keep ;
: definition ( name type value unsafe? -- decl ) {: n t v unsafe :}
  n counted co co-rec @ val-params counted t counted cval-new v counted 1 box
  n counted 0 box list-cons unsafe if 0 else 1 then defn-new kind-defn ctor-1 ;
: main! ( val -- ) dup val-name swap ind-all place motive0 + co co-main ! ;
: parts ( val levels -- type value )   \ T.rec's type opened, then both closed
  2dup elim-level units! swap main! {: levels :}
  co co-rec @ val-type open-pis minors-made
  ['] expr-mk-forall under-params  levels rec-app ['] expr-mk-lambda under-params ;
: cases-on ( ind-val rec-val -- decl )
  co co-rec ! {: val :}
  val co co-rec @ val-params levels-of parts {: type value :}
  val val-name cases-name type value val ind-unsafe? definition ;

\ ---- The runtime word: T and T.rec looked up, as env.get does.
: no-inductive ( name -- exc )
  s" error in 'casesOn' generation, '" msg-new swap msg-name+
  s" ' is not an inductive datatype" msg+ kexc-other ;
: kernel-find ( kenv name -- cinfo | 0 )
  counted swap counted swap environment-find option-held ;
: found-or-exc ( kenv name -- cinfo true | exc false )
  2dup kernel-find ?dup if nip nip true exit then
  counted swap counted swap kexc-unknown false ;
: cases-or-exc ( kenv name -- decl true | exc false )
  2dup found-or-exc 0= if nip nip false exit then
  dup cinfo-kind info-induct <> if drop nip no-inductive false exit then
  -rot rec-name found-or-exc 0= if nip false exit then
  swap cinfo-val swap cinfo-val cases-on true ;
lf-rt set-current
: mk-cases-on ( kenv name -- r )
  lx-start over swap cases-or-exc if except-ok else except-error then lx-free swap dec ;
bridge-close
base !
