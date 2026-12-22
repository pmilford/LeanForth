\ An inductive block's ConstantInfos from Lean's Declaration.inductDecl
\ (docs/development/BRIDGE.md, "Building recursors"): the InductiveVals, the
\ ConstructorVals and the recursors with their rules, built on Lean's objects as
\ Lean 4.35.0's kernel/inductive.cpp builds them (add_inductive_fn mk_rec_infos
\ 641-720, mk_rec_rules 760-800, declare_recursors 803-827; elim_nested_inductive_fn
\ 985-1180 for nested types), binder names and kinds included. Untrusted:
\ LeanForth's kernel builds its own recursors from the types and constructors and
\ refuses a block whose recursors differ (kernel/check-block.fs, step 13), except in what
\ it does not compare: binder names and kinds, and mdata nodes, which it never sees
\ (export.fs). Where Lean's kernel reads a block as written the build stops at one.
\ LeanForth-specific.
\
\ No typing is done here. The one fact that needs it, whether a possibly
\ propositional type of one constructor with fields eliminates into every
\ universe, is asked of the kernel (ask below). A header or a field is reduced by
\ beta, let, mdata and the unfolding of definitions only: one whose binders or
\ target only a match or a projection shows stops the build (BRIDGE.md), as does a term
\ that the kernel refuses anyway (add-decl.fs asks it for Lean's own error).
\
\ ib-build ( decl look ask -- built? ) builds decl's block (borrowed, its terms
\ without free variables or metavariables): look ( name -- cinfo | 0 ) finds an
\ earlier constant; ask ( types ctors -- large? ) is called at most once, with the
\ InductiveVals and ConstructorVals. True: ib-types, ib-ctors and ib-recs ( --
\ array ) give the Vals, borrowed, in the block's order (the nested types'
\ recursors last), until the next build or ib-free ( -- ). False: stopped, at the type
\ or constructor ib-at ( -- name ), for the reason ib-stopped ( -- xt ), its text when
\ executed ( -- c-addr u ); ib-types and ib-ctors then hold enough for the
\ kernel to judge the block without its recursors (the counts and flags it only warns
\ of may be missing). A THROW of look, ask or the heap passes on.
\
\ How: the block's types, then each nested occurrence J Ds in the order the C++
\ finds them (its types J1 Ds .. are types of the block with recursors rec_1 ..),
\ each record holding the type applied to the parameters; their indices and major
\ premises, the constructors' fields, and the recursive fields are telescopes of
\ lctx.fs; motives, minor premises, recursor types and rules are closed over them.
\
\ Cost: a rule repeats the motives and minor premises, as Lean's does: a block of c
\ constructors costs c closings over c minor premises.
\ State: one context record, ib, and three slabs of a context; one build at a time.

base @ decimal
require ./lctx.fs
require ./decl.fs
require ./eq.fs
require ./kexc.fs
require ./replace.fs
require ../lib/find.fs

bridge-open
import: head-beta Lean.Expr.headBeta ( e -- e' )
import: infer-implicit Lean.Expr.inferImplicit ( e n range -- e' )
import: with-levels Lean.Expr.instantiateLevelParams ( e names levels -- e' )
import: never-zero Lean.Level.isNeverZero ( l -- u8 )
import: name-after Lean.Name.appendAfter ( n s -- n' )
import: name-replace Lean.Name.replacePrefix ( n old new -- n' )

lf-bridge-private set-current
-4136 constant ib-gap       \ THROW code: a header or field this module cannot read
100000 constant ib-step-most   \ reductions a build may do
1000 constant ib-step-ask     \ after these the kernel must accept the block so far
begin-structure /ib
  field: ib-look            \ xt ( name -- cinfo | 0 )
  field: ib-ask             \ xt ( types ctors -- large? )
  field: ib-decl            \ the declaration (borrowed)
  field: ib-names           \ its types' names, a List
  field: ib-levels          \ its universe parameters as levels, a List
  field: ib-culprit         \ the type or constructor being read
  field: ib-steps           \ reductions done
  field: ib-why             \ why the build stopped, a why- word's xt
  field: ib-answer          \ ask's answer: 1 yes, -1 no, 0 not asked
  field: ib-result          \ the first type's universe
  field: ib-rec?            \ a field mentions the block
  field: ib-reflexive?      \ a field is a function that mentions it
  field: ib-marked          \ a constructor with such a field under mdata, or 0
  field: ib-elim            \ the motives' universe
  field: ib-rec-params      \ the recursors' universe parameters, and as levels
  field: ib-rec-levels
  2 cells +field ib-params  \ telescopes: the parameters,
  2 cells +field ib-motives \ the motives
  2 cells +field ib-minors  \ and the minor premises
  field: ib-type-vals       \ the Vals, Lean Arrays (owned)
  field: ib-ctor-vals
  field: ib-rec-vals
end-structure
/ib context-record: ib
\ A type of the block, or a nested occurrence's.
begin-structure /bt
  field: bt-name            \ T, or J
  field: bt-app             \ applied to the parameters: T As, or J Ds
  field: bt-type            \ its type after them
  field: bt-rec             \ its recursor's name
  2 cells +field bt-indices \ telescope: the indices, then the major premise
  2 cells +field bt-ctors   \ its constructors' records: the first and the count
end-structure
/bt context-slab: bts
begin-structure /bc         \ a constructor
  field: bc-name
  field: bc-app             \ applied to the parameters
  field: bc-type            \ its type after them
  field: bc-end             \ its type after the fields
  field: bc-owner           \ its type's record
  2 cells +field bc-fields  \ telescope: its fields
  2 cells +field bc-recs    \ its recursive fields' records: the first and the count
end-structure
/bc context-slab: bcs
begin-structure /bf         \ a recursive field: a function of xs into type bf-type
  field: bf-field           \ its local
  field: bf-type
  field: bf-end             \ what it gives: T As js
  2 cells +field bf-xs      \ telescope
end-structure
/bf context-slab: bfs
: bt ( i -- a ) bts slab-at ;
: bc ( i -- a ) bcs slab-at ;
: bf ( i -- a ) bfs slab-at ;
: types# ( -- n ) bts slab-count ;
: ctors# ( -- n ) bcs slab-count ;
: own# ( -- n ) ib ib-names @ list-length ;
\ The build stopped, for one of these reasons ( -- xt ), xt ( -- c-addr u ) its text:
\ only a match or a projection shows a binder or a target; an mdata node where Lean's
\ kernel reads the term as written; more than ib-step-most reductions.
: why-hidden ( -- xt )
  [: s" shows a binder or its target only after reducing a match or a projection" ;] ;
: why-marked ( -- xt )
  [: s" has metadata (@& makes some) where Lean reads it: not supported yet" ;] ;
: why-steps ( -- xt ) [: s" needs too many reductions" ;] ;
: stop ( why -- ) ib ib-why ! ib-gap throw ;
: culprit! ( name -- ) ib ib-culprit ! ;
\ The numbers of a loop over a run ( first n ) kept at a.
: run-of ( a -- end start ) 2@ bounds ;
: locals-since ( first -- first n ) locals# over - ;

\ ---- Names, levels, constants (kept).
: name1 ( c-addr u -- n ) msg-new 0 box swap name-mk-str lx-keep ;
: suffixed ( n s -- n' ) swap counted swap name-after lx-keep ;
: numbered ( n k -- n_k ) s" _" msg-new swap msg-u+ suffixed ;
: const ( name levels -- e ) counted swap counted swap expr-mk-const lx-keep ;
\ The List of what xt ( x -- y ) makes, owned, of each element.
: mapped ( list xt -- list' ) {: xt :}
  mk-empty-array xt rot [: ( a xt x -- a' xt ) over execute rot swap array-push swap ;]
  list-each drop array-to-list ;
: named-first ( x -- n ) 0 ctor-get counted ;
lf-bridge set-current
\ The names, a new List, of a List of InductiveTypes or of Constructors.
: names-of ( list -- names ) ['] named-first mapped ;
lf-bridge-private set-current
: levels-of ( names -- levels ) [: counted level-mk-param ;] mapped lx-keep ;

\ ---- The declaration's fields: inductDecl lparams nparams types isUnsafe; an
\ InductiveType is name, type, ctors; a Constructor name, type.
: params ( -- names ) ib ib-decl @ 0 ctor-get ;
: block-params# ( -- n )
  ib ib-decl @ 1 ctor-get dup scalar? 0= if why-hidden stop then unbox ;
: ind-types ( -- list ) ib ib-decl @ 2 ctor-get ;
: name-type ( x -- name type ) dup 0 ctor-get swap 1 ctor-get ;
: own? ( name -- flag ) ib ib-names @ member? ;

\ ---- What mentions the block; what holds an mdata node.
: mention-step ( e w -- flag )
  dup walk-n @ if 2drop false exit then
  over expr-kind k-const <> if 2drop true exit then
  swap const-name own? swap walk-n ! false ;
: walked ( e step -- x ) walk-new walk-nodes walk-partial walk-each ;
: mentions? ( e -- flag ) ['] mention-step walked 0<> ;
\ Lean's kernel reads parts of a block as written, where an mdata node hides what is
\ under it; LeanForth's kernel sees no mdata. The places (inductive.cpp), each stopping
\ the build where the two readings differ:
\   146    an occurrence of the block and its parameters          own-ctor+
\   1141   the first header's binders of the parameters           params!
\   1059   the same of a nested type's header                     nested-type+
\   473-600, 606, 640-, 757, 1141  a constructor's binders        bc+, minor-type
\   383    a constructor's target, a field's: head, parameters    minor-type, rec-field
\   344    isReflexive: a field that is a function                noted
\   573    an index that is a field (the elimination universe)    large?
\   1025   the head of a nested occurrence                        nested-step
\   1087   two nested occurrences compared                        nested+
: marked? ( e -- flag ) expr-kind k-mdata = ;
\ A walk that ends at the first node a test accepts, its answer in walk-n.
: met ( flag w -- go? ) {: w :} w walk-n @ or dup w walk-n ! 0= ;
: mark-step ( e w -- flag ) swap marked? swap met ;
: stop-at ( e -- )
  ['] mark-step walked if why-marked else why-hidden then stop ;
: peeled ( e -- e' ) begin dup marked? while mdata-expr repeat ;
\ The head of e and its number of arguments, seen through mdata.
: peeled-spine ( e -- head n )
  0 swap begin peeled dup app? while app-fn swap 1+ swap repeat swap ;
: unmark-step ( e w -- r true | false )
  over marked? if swap mdata-expr swap replace-node true else 2drop false then ;
: unmarked ( e -- e' ) ['] unmark-step walk-new walk-nodes walk-replace lx-keep ;
\ An mdata node on e's spine, or e an argument on it.
: marked-spine? ( e -- flag )
  begin dup app? while dup app-arg marked? if drop true exit then app-fn repeat marked? ;
: own-head? ( head -- flag )
  dup expr-kind k-const = if const-name own? else drop false then ;
\ A type of the block with at most its parameters, one of them, or it, marked.
: marked-own? ( e -- flag )
  dup app? 0= if drop false exit then  dup peeled-spine block-params# > 0=
  swap own-head? and swap marked-spine? and ;
: own-step ( e w -- flag ) swap marked-own? swap met ;

\ ---- Reduction: beta, let, mdata, definitions.
: looked ( name kind -- val | 0 ) {: kind :}
  ib ib-look @ execute dup if
    dup cinfo-kind kind = if cinfo-val else drop 0 then then ;
: at-levels ( e val levels -- e' ) {: v ls :}
  v val-params counted ls counted with-levels lx-keep ;
: unfolded ( const -- e | 0 )
  dup const-name kind-defn looked dup if
    dup 1 ctor-get swap rot const-levels at-levels else nip then ;
: let-in ( let -- e ) dup let-body swap let-value expr-instantiate1 lx-keep ;
: head-step ( head -- e | 0 )
  dup expr-kind case k-const of unfolded endof  k-let of let-in endof
    k-mdata of mdata-expr endof  nip 0 swap endcase ;
\ The kernel's answer on the types and constructors, asked once.
: asked ( -- large? )
  ib ib-answer @ ?dup 0= if
    ib ib-type-vals @ ib ib-ctor-vals @ ib ib-ask @ execute if 1 else -1 then
    dup ib ib-answer ! then 0> ;
\ A reduction counted: an ill-typed term may grow at each, so the kernel sees it first.
: spent ( -- )
  1 ib ib-steps +!  ib ib-steps @ dup ib-step-ask = if asked drop then
  ib-step-most > if why-steps stop then ;
: pi? ( e -- flag ) expr-kind k-pi = ;
: redex? ( e -- flag ) dup app? swap get-app-fn expr-kind k-lam = and ;
\ Lean's headBeta is one pass, which may leave another redex.
: beta-out ( e -- e' ) begin spent counted head-beta lx-keep dup redex? while repeat ;
: reduced ( e -- e' ) begin beta-out dup get-app-fn head-step ?dup while re-head repeat ;
: open-all ( e -- e' ) begin reduced dup pi? while open-pi repeat ;
\ e's Pi, e's own or shown by reduction.
: pi-of ( e -- pi ) reduced dup pi? 0= if stop-at then ;
: as-written ( e -- pi ) dup pi? if exit then stop-at ;
\ The Pi t at the arguments of the application app, each Pi made by xt ( t -- pi ).
: pi-under ( t app xt -- t' ) {: xt :}
  dup app? 0= if drop exit then tuck app-fn xt recurse
  xt execute binding-body swap app-arg expr-instantiate1 lx-keep ;

\ ---- e as an application of the first n arguments.
: first-args ( e n -- e' | 0 )
  over app-args# swap - dup 0< if 2drop 0 exit then 0 ?do app-fn loop ;
: app-of? ( e app -- flag )
  tuck app-args# first-args dup if expr-eqv 0<> else nip then ;
\ The type of the block that e is an application of, or -1.
: target ( e -- i | -1 )
  types# [: ( e i -- e flag ) over swap bt bt-app @ app-of? ;] find-index
  0= if -1 then ;
\ f applied to the indices of e, an application of type k.
: at-indices ( f e k -- e' ) over app-args# swap bt bt-app @ app-args# - ap-last ;

\ ---- The records: a constructor of the newest type; a type, its constructors to come.
: claimed ( slab -- a ) slab-claim-one ?room ;
: bc+ ( name type -- )
  over culprit! types# 1- dup bt bt-app @ {: c raw t app :}
  raw app ['] as-written pi-under  app dup get-app-fn const-levels c swap const re-head
  bcs claimed {: b :}  b bc-app !  b bc-type !  t b bc-owner !  c b bc-name !
  1 t bt bt-ctors +! ;
\ type: what is left after the parameters.
: bt+ ( name type rec app -- )
  {: n ty r app :} n culprit! ty
  bts claimed {: t :}  t bt-type !  ctors# 0 t bt-ctors 2!  app t bt-app !
  r t bt-rec !  n t bt-name ! ;
: own-app ( name -- e ) ib ib-levels @ const ib ib-params 2@ ap-locals ;
: rec-name ( name -- n ) counted s" rec" msg-new name-mk-str lx-keep ;
: own-ctor+ ( ctor -- )
  name-type over culprit! dup ['] own-step walked if why-marked stop then bc+ ;
: own-type+ ( ind-type -- )
  dup name-type over culprit! over own-app {: n t app :}
  n t app ['] pi-of pi-under n rec-name app bt+
  2 ctor-get ['] own-ctor+ list-each ;

\ ---- Nested occurrences (elim_nested_inductive): J Ds with the block in Ds.
: val-at ( name kind levels -- type | 0 ) {: ls :}
  looked dup if dup val-type swap ls at-levels else why-hidden stop then ;
: nested-ctor+ ( levels name -- levels )
  2dup info-ctor rot val-at bc+ ;
\ The name of the next nested type's recursor: rec_1 of the first type, and so on.
: nested-rec ( -- name ) 0 bt bt-rec @ types# own# - 1+ numbered ;
: nested-type+ ( key name -- key )
  over dup get-app-fn const-levels {: n key ls :}  key n ls const re-head {: app :}
  n culprit!  n n info-induct ls val-at app ['] as-written pi-under  nested-rec app bt+
  ls n info-induct looked ind-ctors ['] nested-ctor+ list-each drop ;
: index-of? ( x n xt -- flag ) find-index dup if nip then ;
: known? ( key -- flag )
  types# [: ( key i -- key flag ) over swap bt bt-app @ expr-eqv ;] index-of? ;
\ A type of the block that is key but for mdata: Lean makes two types of them.
: twin? ( key -- flag )
  unmarked types# [: ( key i -- key flag ) over swap bt bt-app @ unmarked expr-eqv ;]
  index-of? ;
: nested+ ( key -- )
  dup known? if drop exit then  dup twin? if why-marked stop then
  dup has-loose-bvars? if dup stop-at then
  dup get-app-fn const-name info-induct looked ind-all ['] nested-type+ list-each drop ;
\ J Ds of e when it is a nested occurrence.
: nested-key ( e -- key | 0 )
  dup get-app-fn dup expr-kind k-const <> if 2drop 0 exit then
  const-name dup own? if 2drop 0 exit then
  info-induct looked ?dup 0= if drop 0 exit then
  ind-params# unbox first-args dup if dup mentions? 0= if drop 0 then then ;
\ An earlier inductive type under mdata, applied to the block: not nested for Lean.
: marked-nested? ( e -- flag )
  dup get-app-fn marked? over mentions? and 0= if drop false exit then
  peeled-spine drop dup expr-kind k-const <> if drop false exit then
  const-name dup own? if drop false else info-induct looked 0<> then ;
: nested-step ( e w -- flag )
  drop dup app? if dup marked-nested? if why-marked stop then then
  nested-key ?dup if nested+ false else true then ;
: nested-in ( e -- ) ['] nested-step walked drop ;
\ Every type's constructors, the types this adds too.
: all-nested ( -- )
  0 begin dup types# < while
    dup bt bt-ctors run-of ?do i bc bc-name @ culprit! i bc bc-type @ nested-in loop
  1+ repeat drop ;

\ ---- Telescopes: the parameters; a type's indices and major premise; the fields.
: params! ( -- )
  locals# ind-types hd name-type swap culprit!
  block-params# 0 ?do as-written open-pi loop drop
  locals-since ib ib-params 2! ;
: result! ( e -- )
  dup expr-kind k-sort <> if dup stop-at then sort-level ib ib-result ! ;
: indices! ( i -- )
  {: t :} t bt bt-name @ culprit!  locals# t bt bt-type @ open-all
  t if drop else result! then
  s" t" name1  t bt bt-app @ 2 pick locals-since ap-locals 0 local+
  locals-since t bt bt-indices 2! ;
\ isRec and isReflexive read the field's type as written (inductive.cpp 307-353).
: noted ( e -- )
  dup mentions? 0= if drop exit then
  ib ib-rec? on  dup pi? if ib ib-reflexive? on then
  dup marked? swap peeled pi? and if ib ib-culprit @ ib ib-marked ! then ;
: fields! ( c -- )
  {: c :} c bc-name @ culprit!  locals# c bc-type @
  begin dup pi? while dup binding-domain noted open-pi repeat c bc-end !
  locals-since c bc-fields 2! ;
: telescopes ( -- )
  types# 0 ?do i indices! loop  ctors# 0 ?do i bc fields! loop
  ib ib-marked @ ib ib-reflexive? @ 0= and ?dup if culprit! why-marked stop then ;

\ ---- The Vals of the types and constructors, from the declaration's own objects. A
\ type's index count and flags are read from the records: 0 and false until they are made.
: count-of ( a -- n ) 2@ nip ;
: cval-of ( ind-type|ctor -- cval )
  name-type counted swap counted swap params counted swap cval-new ;
: indices# ( t -- n ) bt-indices count-of 1- ;
: type-val ( i ind-type -- val )
  {: i x :} x cval-of block-params#  i types# < if i bt indices# else 0 then
  ib ib-names @ counted  x 2 ctor-get names-of
  types# own# - 0 max  ib ib-rec? @  ib ib-reflexive? @ ind-new ;
: type-vals ( -- )
  ib ib-type-vals held-go mk-empty-array ib ib-type-vals !
  0 ind-types [: ( i x -- i' ) over swap type-val ib ib-type-vals held+ 1+ ;] list-each
  drop ;
\ A constructor's fields are the binders its type shows as written, after the parameters.
: binders# ( e -- n ) 0 begin over pi? while 1+ swap binding-body swap repeat nip ;
: ctor-val ( type-name cidx ctor -- val )
  {: x :} x cval-of -rot  swap counted swap  block-params#
  x 1 ctor-get binders# over - 0 max ctorv-new ;
: ctor-val+ ( type-name cidx ctor -- type-name cidx' )
  >r 2dup r> ctor-val ib ib-ctor-vals held+ 1+ ;
: ctor-vals ( -- )
  ind-types [: ( x -- ) dup 0 ctor-get swap 2 ctor-get 0 swap ['] ctor-val+ list-each
  2drop ;] list-each ;

\ Local k of the telescope at a.
: nth-local ( k a -- fvar ) 2@ drop + local ;

\ ---- The elimination universe (elim_only_at_universe_zero, init_elim_level).
: one-type? ( -- flag ) types# 1 = ;
\ One type, one constructor, without fields.
: bare? ( -- flag )
  one-type? ctors# 1 = and dup if 0 bc bc-fields count-of 0= and then ;
\ An index of the only constructor's target that is one of its fields, under mdata: Lean
\ does not find the field there and lets the type eliminate into Prop only.
: field? ( e -- flag )
  0 bc bc-fields count-of
  [: ( e i -- e flag ) over swap 0 bc bc-fields nth-local expr-eqv ;] index-of? ;
: marked-index? ( -- flag )
  0 bc bc-end @ begin dup app? while
    dup app-arg dup marked? swap peeled field? and if drop true exit then
  app-fn repeat drop false ;
: ?marked-index ( -- )
  marked-index? if 0 bc bc-name @ culprit! why-marked stop then ;
: large? ( -- flag )
  ib ib-result @ never-zero if true exit then
  types# 1 > ctors# 1 > or if false exit then
  ctors# 0= bare? or if true exit then  asked dup if ?marked-index then ;
: taken? ( name -- flag ) params member? ;
: free-universe ( -- name )
  s" u" name1 dup taken? 0= if exit then
  1 begin 2dup numbered dup taken? while drop 1+ repeat nip nip ;
: cons-kept ( x list -- list' ) swap counted swap counted list-cons lx-keep ;
: elim! ( -- )
  0 box params ib ib-levels @
  large? if free-universe {: ls u :}
    u swap cons-kept  u counted level-mk-param lx-keep  rot drop tuck ls cons-kept then
  ib ib-rec-levels ! ib ib-rec-params ! ib ib-elim ! ;
\ normalizes_to_zero.
: zero-level? ( l -- flag )
  dup level-kind case l-zero of drop true endof  l-imax of level-rhs recurse endof
    l-max of dup level-arg recurse if level-rhs recurse else drop false then endof
    nip false swap endcase ;
: k? ( -- flag ) bare? dup if drop ib ib-result @ zero-level? then ;

\ ---- Motives and minor premises.
: closed ( e a xt -- e' ) >r 2@ r> close ;
: under-pi ( e a -- e' ) ['] expr-mk-forall closed ;
: under-lam ( e a -- e' ) ['] expr-mk-lambda closed ;
: at-run ( f a -- e ) 2@ ap-locals ;
\ The motive of type k, the minor premise of rule j.
: motive ( k -- fvar ) ib ib-motives nth-local ;
: minor ( j -- fvar ) ib ib-minors nth-local ;
: motive-name ( i -- n ) s" motive" name1 swap one-type? if drop else 1+ numbered then ;
: elim-sort ( -- e ) ib ib-elim @ counted expr-mk-sort lx-keep ;
: motives! ( -- )
  locals# types# 0 ?do i motive-name elim-sort i bt bt-indices under-pi 0 local+ loop
  locals-since ib ib-motives 2! ;
\ Type k's motive at the indices of e and x.
: motive-at ( e x k -- e' ) {: e x k :} k motive e k at-indices x ap ;
\ Local f as a recursive field, when what it gives is one of the types.
: rec-field+ ( f xs e k -- )
  {: f xs e k :} bfs claimed {: b :}  xs locals-since b bf-xs 2!
  e b bf-end !  k b bf-type !  f b bf-field ! ;
: rec-field ( f -- )
  dup local-type dup mentions? 0= if 2drop exit then
  locals# swap open-all dup target
  dup 0< 0= if rec-field+ exit then  drop dup mentions? if dup stop-at then 2drop drop ;
: field-at ( r -- e ) dup bf-field @ local swap bf-xs at-run ;
: hypothesis+ ( r -- )
  {: r :} r bf-field @ local-name s" _ih" msg-new suffixed
  r bf-end @ r field-at r bf-type @ motive-at r bf-xs under-pi 0 local+ ;
: hypotheses ( c -- first n )
  bc-recs locals# swap run-of ?do i bf hypothesis+ loop locals-since ;
: rec-fields ( c -- )
  bfs slab-count over bc-fields run-of ?do i rec-field loop
  bfs slab-count over - rot bc-recs 2! ;
: minor-type ( c -- e )
  {: c :} c bc-name @ culprit! c rec-fields c hypotheses {: hs n :}
  c bc-end @ c bc-app @ c bc-fields at-run  c bc-end @ target
  dup 0< if c bc-end @ stop-at then motive-at
  hs n ['] expr-mk-forall close c bc-fields under-pi ;
: minor-name ( c -- n )
  dup bc-name @ counted swap bc-owner @ bt bt-name @ 0 box name-replace lx-keep ;
\ The minor premises' types first: a telescope is made without a break.
: minors! ( -- )
  ctors# 0 ?do i bc minor-type i bc bc-type ! loop
  locals# ctors# 0 ?do i bc minor-name i bc bc-type @ 0 local+ loop
  locals-since ib ib-minors 2! ;

\ ---- Recursors and rules.
: under-all ( e xt -- e' ) {: xt :}
  ib ib-minors xt closed ib ib-motives xt closed ib ib-params xt closed ;
: rec-type ( i -- type )
  dup motive swap bt bt-indices tuck at-run swap under-pi ['] expr-mk-forall under-all
  counted max-n 2/ box false infer-implicit lx-keep ;
\ The recursor of a recursive field's type at the field.
: rec-at ( r -- e )
  {: r :} r bf-type @ {: k :} k bt bt-rec @ ib ib-rec-levels @ const
  ib ib-params at-run ib ib-motives at-run ib ib-minors at-run
  r bf-end @ k at-indices  r field-at ap  r bf-xs under-lam ;
: rule-rhs-of ( j -- e )
  dup minor swap bc {: c :} c bc-fields at-run
  c bc-recs run-of ?do i bf rec-at ap loop
  c bc-fields under-lam ['] expr-mk-lambda under-all ;
: rule-of ( j -- rule )
  dup bc dup bc-name @ counted swap bc-fields count-of rot rule-rhs-of counted rule-new ;
: rules-of ( t -- list )
  mk-empty-array swap bt-ctors run-of ?do i rule-of array-push loop array-to-list ;
: rec-val ( i -- val )
  dup bt {: i t :}
  t bt-rec @ counted ib ib-rec-params @ counted i rec-type counted cval-new
  ib ib-names @ counted block-params# t indices# types# ctors# t rules-of k? recv-new ;
: recursors ( -- )
  elim! motives! minors!
  types# 0 ?do i rec-val ib ib-rec-vals held+ loop ;

\ ---- The build.
: vals-free ( -- )
  ib ib-type-vals held-go ib ib-ctor-vals held-go ib ib-rec-vals held-go ;
: ib-start ( decl look ask -- )
  vals-free ib /ib erase bts slab-clear bcs slab-clear bfs slab-clear lx-start
  ib ib-ask ! ib ib-look ! ib ib-decl !
  mk-empty-array ib ib-ctor-vals ! mk-empty-array ib ib-rec-vals !  0 box culprit!
  ind-types names-of lx-keep ib ib-names ! params levels-of ib ib-levels ! ;
: build ( decl look ask -- )
  ib-start type-vals ctor-vals
  params! ind-types ['] own-type+ list-each all-nested telescopes type-vals recursors ;
lf-bridge set-current
: ib-types ( -- array ) ib ib-type-vals @ ;
: ib-ctors ( -- array ) ib ib-ctor-vals @ ;
: ib-recs ( -- array ) ib ib-rec-vals @ ;
: ib-at ( -- name ) ib ib-culprit @ ;
: ib-stopped ( -- xt ) ib ib-why @ ;
: ib-free ( -- ) vals-free lx-free ;
' vals-free context-teardown
: ib-build ( decl look ask -- built? )
  ['] build catch dup if nip nip nip then lx-free
  dup ib-gap = if drop false exit then throw true ;
bridge-close
base !
