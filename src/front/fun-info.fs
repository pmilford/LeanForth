\ Parameter facts for the front end's unifier (plan FE1c; ADR 0021 D6):
\ ports of Lean 4.35.0's getFunInfoNArgs (Lean/Meta/FunInfo.lean), as
\ far as isDefEqArgs and simp read it, and isProp
\ (Lean/Meta/InferType.lean:323-332).
\ - lf-meta-is-prop ( e -- flag outcome ): isProp: isPropQuick
\   (prop-quick.fs), else e's type, put through whnfD (whnf at default
\   transparency), is a Sort that is Prop for every value of its universe
\   parameters (isAlwaysZero); any other type is no Prop. Sort's legacy
\   numeric form answers unsupported.
\ - lf-meta-fun-info ( f n -- m outcome ): getFunInfoNArgs f n: the
\   parameters of f's type (inferType), up to n, entered with new free
\   variables (forallBoundedTelescope: where the type is no pi and fewer
\   than n are entered, whnf at least at default transparency, as
\   getFunInfo's withAtLeastTransparency, goes on when it makes a pi;
\   otherwise the type as it was is the result type); for each,
\   lf-meta-param ( i -- kind prop ) its binder kind and whether its type
\   is a proposition; the free variables leave the local context at the
\   end. And the two higher-order flags, as data:
\   lf-param-ho? ( i -- flag ), higherOrderOutParam (FunInfo.lean:119-132:
\   an instance parameter j's type, C a1 .. ak, has parameter i at one of
\   class C's out-parameter positions, and i's type whnf makes a pi), and
\   lf-param-ho-dep? ( i -- flag ), dependsOnHigherOrderOutParam
\   (:86-88: i's type holds a parameter flagged when i is entered, that
\   is, by an instance before i), set in Lean's order, parameter by
\   parameter; isDefEqArgs compares those arguments last (defeq.fs).
\ - lf-meta-fun-deps ( f n -- m outcome ): the same, and FunInfo's
\   dependency facts (simp's congruence kinds, congr-thms.fs; at most 62
\   parameters, more unsupported), without the higher-order
\   out-parameter test (only isDefEqArgs reads those flags, which read
\   false here):
\   lf-param-back-deps ( i -- mask ),
\   lf-param-fwd-deps? ( i -- flag ), lf-param-head ( i -- name ) (its
\   type's head past the pis: a constant's name, 0 none, -1 undecided)
\   and lf-fun-result-deps ( -- mask ); valid as lf-meta-param is.
\ - lf-param-instance? ( i -- flag outcome ): FunInfo's isInstance of
\   parameter i of the last lf-meta-fun-deps (FunInfo.lean:111): its
\   type's head past the pis a class, its binder not explicit (simp's
\   congruence kinds and simpAppUsingCongr, Meta.transform's
\   skipInstances); lf-type-instance? ( type kind -- flag outcome ) the
\   same of a binder's type and kind (a lambda head's parameter,
\   transform.fs) and lf-kind-instance? ( kind name -- flag outcome ) of
\   a kind and a type's head name. An undecided head, and a definition
\   that whnf with reducible transparency may unfold (isClassExpensive?:
\   a reducible one, a matcher or an auxiliary recursor), answer
\   unsupported; any other definition is no class. lf-head-other ( name
\   -- false outcome ) answers for a head that is not the one sought,
\   unsupported for any definition (isDecInst's Decidable, whose
\   telescope whnf runs at the ambient transparency, congr-thms.fs), and
\   lf-name-decl-kind
\   ( name -- kind ) the kind of name's declaration, -1 for none.
\ - lf-meta-class-none? ( type -- flag ): Lean's isClassQuick? answers
\   none: past its pis, the head is a free variable, an unassigned
\   metavariable, a Sort, a literal or a bound variable (false: it might
\   be a class, which only class facts decide, plan FE1e1).
\ - lf-meta-unassigned? ( mvar -- flag ): no plain assignment.
\ Binder kinds: a constant head's from meta-env's record of its declared
\ type (lf-menv-kinds, S1 4: the run mode's library and text declarations,
\ branch s1-elab), as far as it gives them; else from the head's declared
\ type (a constant's input type, else the type itself), never from a
\ copy: an input binder's from its
\ record; a store binder named in the binder table from its entry when
\ the store does not share nodes (every authoring run, so every .lf
\ text: author/runner.fs), else unsupported, since a shared node may be
\ another binder's of another kind (Lean reads each local's own
\ binderInfo, FunInfo.lean:111, 115); one not named is explicit (also a
\ front-end pi made with another kind and no entry: the risk this rule
\ keeps). Unsupported too where whnf makes the pis. (The importer also
\ merges input binders that differ only in their kind, core/terms.fs:
\ the plan row FE1c keeps that risk.)
\ Outcomes: ok; unsupported as above or where inferType or whnf is;
\ invalid for a term that is not live; full when a store or the heap has
\ no room. Untrusted.
\ State: the slab fi-params (kind, prop, free variable and the two
\ higher-order flags per parameter) and the record fi-state (the kinds'
\ source), in the checker context (ADR 0009); valid until the next
\ lf-meta-fun-info.

require ../lib/lib.fs
require ../core/terms.fs
require ../core/levels.fs
require ../core/local-context.fs
require ../core/mvar-leaves.fs
require ../core/input.fs
require ../core/projections.fs
require ../present/binder-table.fs
require ./mvars.fs
require ./instantiate.fs
require ./meta-spine.fs
require ./elab-data.fs
require ./meta-env.fs
require ./whnf.fs
require ./infer.fs
require ./term-eqv.fs
require ./prop-quick.fs
require ./term-find.fs

begin-structure /fi-param
  field: fp-kind     \ the binder kind
  field: fp-prop     \ whether its type is a proposition
  field: fp-x        \ its free variable
  field: fp-ho       \ higherOrderOutParam
  field: fp-ho-dep   \ dependsOnHigherOrderOutParam
end-structure
/fi-param context-slab: fi-params
begin-structure /fi
  field: fi-source   \ the declared type's pi of the next parameter, or -1
  field: fi-decl     \ the head constant's declaration, or -1
  field: fi-rest     \ the type after the parameters (resultDeps')
  field: fi-result   \ resultDeps, a mask (lf-meta-fun-deps)
  field: fi-fwd      \ hasFwdDeps of every parameter, a mask
  field: fi-mark0    \ lf-meta-fun-deps' term mark
  field: fi-at       \ fi-ho?'s parameter
  field: fi-type     \ its type
  field: fi-class    \ the class record whose out-parameters fi-ho? tests, or -1
end-structure
2 cells context-slab: fi-deps   \ per parameter: backDeps (a mask), its type's head
/fi context-record: fi-state

: lf-meta-unassigned? ( mvar -- flag ) lf-mvar-value dup if nip then 0= ;

\ ---- isProp.
: fi-zero-sort? ( sort -- flag outcome )
  lf-term-first@ lf-level-instantiate-mvars ok-then? if lf-meta-always-zero?
  else false swap then ;
: fi-sort-prop ( type -- flag outcome )   \ type after whnfD
  dup lf-tag-symbolic-sort lf-term-tag? if fi-zero-sort? exit then
  lf-tag-sort lf-term-tag? if false outcome-unsupported else false outcome-ok then ;
: lf-meta-is-prop ( e -- flag outcome )
  dup lf-meta-prop-quick ok-then? 0= if nip false swap exit then
  dup lf-lb-undef <> if nip lf-lb-true = outcome-ok exit then drop
  lf-infer ok-then? 0= if false swap exit then
  lf-meta-whnf-d ok-then? if fi-sort-prop else false swap then ;

\ ---- The telescope: per parameter (kind, prop, free variable).
: fi-param ( i -- a ) fi-params slab-at ;
: lf-meta-param ( i -- kind prop ) fi-param fp-kind cell-pair@ ;   \ fp-prop next
: fi-x ( i -- x ) fi-param fp-x @ ;
: lf-param-ho? ( i -- flag ) fi-param fp-ho @ ;
: lf-param-ho-dep? ( i -- flag ) fi-param fp-ho-dep @ ;
: fi-push ( x kind prop -- outcome )
  1 fi-params slab-claim ok-then? 0= if >r 2drop drop r> exit then
  fi-param dup /fi-param erase tuck fp-prop ! tuck fp-kind ! fp-x ! outcome-ok ;
\ Binder kinds come from the head's own declared type, walked beside the
\ telescope (fi-src: its pi for the next parameter, -1 once whnf made the
\ pis): an input binder's kind from its record; a store binder that the
\ binder table names: its entry's kind when the store does not share
\ nodes (lf-term-sharing? false, as in every authoring run: each binder
\ is its own node, so the entry is its own), else unknown (one shared
\ node may be two binders of different kinds, binder-table.fs); one it
\ does not name is explicit, as every front-end binder made without a
\ kind (whose copies are refused, not dropped, when the table is full).
: fi-src ( -- addr ) fi-state fi-source ;
: fi-entry-kind ( name kind -- kind true | false )
  nip lf-term-sharing? if drop false else true then ;
: fi-store-kind ( pi -- kind true | false )
  lf-pres-binder@ if fi-entry-kind else lf-binder-default true then ;
: fi-source-kind ( -- kind true | false )
  fi-src @ dup 0< if drop false exit then
  dup lf-term-input? if lf-term-input-binder@ if nip true else false then exit then
  fi-store-kind ;
\ A constant head's kinds as meta-env records them (S1 4: the tier's
\ binder tags, a text declaration's binder words), parameter by parameter.
: fi-decl-kind ( -- kind true | false )
  fi-state fi-decl @ dup 0< if drop false exit then fi-params slab-count lf-menv-kind@ ;
: fi-kind ( -- kind true | false ) fi-decl-kind if true else fi-source-kind then ;
: fi-next-src ( -- )
  fi-src @ dup 0< 0= if
    dup lf-term-pi? if lf-term-second@ else drop -1 then then
  fi-src ! ;
: fi-record ( pi x -- outcome )
  nip fi-kind fi-next-src if 0 fi-push else drop outcome-unsupported then ;
: fi-open ( pi -- body outcome )
  dup lf-term-first@ lf-lctx-local ok-then? 0= if nip no-result exit then
  2dup fi-record dup ok? 0= if nip nip no-result exit then drop
  lf-meta-open ;
: fi-pi ( type n -- type' n' go? outcome ) >r fi-open r> 1- swap true swap ;
\ A type that is no pi (Basic.lean:1508-1521, whnfType false): whnf's
\ pi to go on with, else the end at the type as it was; whnf at least at
\ default transparency (getFunInfo's withAtLeastTransparency default,
\ FunInfo.lean:78). A pi whnf made sets fi-src to -1: from then on the
\ kinds come only from the declaration's record (fi-decl-kind).
: fi-pi-or ( type type' -- type'' go? )
  dup lf-term-pi? if nip -1 fi-src ! true else drop false then ;
: fi-reduce ( type n -- type' n' go? outcome )
  >r dup lf-meta-whnf-at-least-d ok-then? 0= if nip -1 swap r> swap false swap exit then
  fi-pi-or r> swap outcome-ok ;
: fi-step ( type n -- type' n' go? outcome )
  dup 0= if false outcome-ok exit then over lf-term-pi? if fi-pi
  else fi-reduce then ;
: fi-telescope ( type n -- outcome )
  begin fi-step ok-then? 0= if nip nip exit then 0= until drop fi-state fi-rest !
  outcome-ok ;

\ outParam T and semiOutParam T are T (Init's reducible definitions
\ outParam (α : Sort u) := α, which whnf unfolds at any transparency).
: fi-unwrap ( t -- t' ) begin dup lf-meta-out-param? while lf-term-second@ repeat ;
\ isClassQuick? answers none for these heads: no class.
lf-tag-sort lf-tag-symbolic-sort lf-tag-fvar lf-tag-lit lf-tag-bvar 5 lf-tags
  constant fi-no-classes
: fi-not-class? ( head -- flag )
  dup lf-mvar? if lf-meta-unassigned? exit then fi-no-classes lf-term-in? ;
: lf-meta-class-none? ( type -- flag ) lf-meta-forall-body lf-meta-head fi-not-class? ;

\ ---- getFunInfoNArgs.
: fi-prop! ( i -- outcome )
  dup fi-x lf-fvar-type lf-meta-is-prop ok-then? 0= if nip exit then
  swap fi-param fp-prop ! outcome-ok ;
: fi-props ( -- outcome ) fi-params slab-count ['] fi-prop! ok-each ;
\ The kinds' source: a constant's declared (input) type, else the type.
\ fi-run's inferType has just found f's declaration (a refused decode
\ ends there, passed on), so this lookup of it is ok; -1 when f is no
\ constant.
: fi-head-decl ( f -- )
  dup lf-term-const? if lf-meta-const-decl drop else drop -1 then fi-state fi-decl ! ;
: fi-declared ( f type -- )
  over fi-head-decl swap lf-term-const?
  if drop fi-state fi-decl @ dup 0< 0= if lf-menv-type then then fi-src ! ;
: fi-kinds ( f n type -- m outcome )
  rot over fi-declared swap fi-telescope dup ok? if drop fi-props then
  fi-params slab-count swap ;
: fi-scan ( f n -- m outcome ) fi-params slab-clear over lf-infer ['] fi-kinds ok-apply3 ;

\ ---- Dependency facts (FunInfo.lean:44-135, collectDeps and
\ updateHasFwdDeps), recorded while the parameters are live: per
\ parameter its backDeps, a mask of the earlier parameters its type holds,
\ and its type's head past the pis as a name (a constant's: congr-thms.fs
\ decides isInstance and isDecInst from it; 0 for a free variable, Sort or
\ literal, which is no class; -1 for any other, undecided); resultDeps
\ the same of the type after them; hasFwdDeps every parameter a later
\ one's type or the result's holds. More than fi-deps-most parameters
\ answer unsupported.
62 constant fi-deps-most
: fi-is-x ( x leaf -- x flag ) over = ;
: fi-occurs? ( term x -- flag outcome ) ['] fi-is-x lf-term-holds-with? ;
: fi-bit ( mask term j -- mask' outcome )
  tuck fi-x fi-occurs? ok-then? 0= if nip nip no-result exit then
  if 1 swap lshift or else drop then outcome-ok ;
: fi-mask ( term n -- mask outcome )
  0 swap 0 ?do over i fi-bit ok-then? 0= if nip no-result unloop exit then loop
  nip outcome-ok ;
\ (isClass? unfolds outParam and semiOutParam, as fi-unwrap does: their
\ type's head is T's.)
: fi-head-name ( type -- name )
  fi-unwrap lf-meta-forall-body fi-unwrap lf-meta-head
  dup lf-term-const? if lf-const-name exit then
  fi-not-class? if 0 else -1 then ;
: fi-dep-push ( mask name -- outcome )
  1 fi-deps slab-claim ok-then? 0= if nip nip exit then
  fi-deps slab-at cell-pair! outcome-ok ;
: fi-dep-of ( i -- outcome )
  dup fi-x lf-fvar-type tuck swap fi-mask ok-then? 0= if nip exit then
  swap fi-head-name fi-dep-push ;
: fi-fwd! ( m -- )
  fi-state fi-result @ swap 0 ?do i fi-deps slab-at @ or loop fi-state fi-fwd ! ;
: fi-result! ( m -- outcome )
  fi-state fi-rest @ swap fi-mask ok-then? if fi-state fi-result ! outcome-ok then ;
: fi-deps-run ( m -- m outcome )
  dup fi-deps-most > if outcome-unsupported exit then fi-deps slab-clear
  dup ['] fi-dep-of ok-each dup ok? 0= if exit then drop
  dup fi-result! dup ok? if drop dup fi-fwd! outcome-ok then ;
: lf-meta-fun-deps ( f n -- m outcome )
  lf-term-mark fi-state fi-mark0 ! fi-scan ['] fi-deps-run ok-and
  fi-state fi-mark0 @ lf-lctx-drop ;
: lf-param-back-deps ( i -- mask ) fi-deps slab-at @ ;
: lf-param-head ( i -- name ) fi-deps slab-at cell+ @ ;
: lf-param-fwd-deps? ( i -- flag ) 1 swap lshift fi-state fi-fwd @ and 0<> ;
: lf-fun-result-deps ( -- mask ) fi-state fi-result @ ;

\ ---- isInstance (FunInfo.lean:111): className? (isClass? of the
\ parameter's type) is some and the binder is not explicit. The class is
\ read from the type's head name past the pis (fi-head-name): a constant
\ the elaboration data records as a class is one; an undecided head (-1)
\ answers unsupported; any other constant and 0 are none, except a
\ definition: isClassQuickConst? leaves it undecided (Basic.lean:1384-1390)
\ and isClassExpensive? (1554-1556) puts the type through whnf with
\ reducible transparency, which unfolds a reducible definition and, by
\ whnfCore whatever their status, a matcher or an auxiliary recursor
\ (WHNF.lean:659-672): unsupported (not ported); any other stays, and a
\ definition is no class (addClass): none.
: lf-name-decl-kind ( name -- kind ) lf-menv-find ok? if lf-menv-kind else drop -1 then ;
: lf-head-other ( name -- false outcome )
  false swap lf-name-decl-kind lf-kind-definition =
  if outcome-unsupported else outcome-ok then ;
\ Whether whnfR may unfold an application of definition d, test k of
\ three for outcome.fs's ok-any?: delta of a reducible definition, and
\ whnfCore's of a matcher or an auxiliary recursor.
: fi-moves-at ( d k -- d flag outcome )
  over swap ?dup 0= if lf-menv-reducible? exit then
  1 = if lf-menv-matcher? else lf-menv-aux-def? then ;
: fi-defn-class ( d -- false outcome )
  3 ['] fi-moves-at ok-any? ok-then?
  if if outcome-unsupported else outcome-ok then then nip false swap ;
: fi-decl-class ( d -- false outcome )
  dup lf-menv-kind lf-kind-definition = if fi-defn-class else drop false outcome-ok then ;
: fi-not-class ( name -- false outcome )   \ a name the data records no class of
  lf-menv-find ok? if fi-decl-class else drop false outcome-ok then ;
: fi-class-name ( name -- flag outcome )
  dup 0< if drop false outcome-unsupported exit then ?dup 0= if false outcome-ok exit then
  dup lf-menv-class? if drop true outcome-ok else fi-not-class then ;
: lf-kind-instance? ( kind name -- flag outcome )
  swap lf-binder-default = if drop false outcome-ok else fi-class-name then ;
: lf-type-instance? ( type kind -- flag outcome ) swap fi-head-name lf-kind-instance? ;
: lf-param-instance? ( i -- flag outcome )
  dup lf-meta-param drop swap lf-param-head lf-kind-instance? ;

\ ---- Higher-order out-parameters (FunInfo.lean:86-88, 119-132), in
\ Lean's order, parameter by parameter: parameter i's
\ dependsOnHigherOrderOutParam first (its type holds a parameter flagged
\ so far), then, i an instance, each argument of its type T = C a1 .. ak
\ (getAppArgs, no pis passed) at one of class C's out-parameter positions
\ (getOutParamPositions?, the class record's) that is an earlier
\ parameter whose type whnf makes a pi gets higherOrderOutParam. Every
\ test is exact, so they run in the order that refuses least: the
\ arguments first (any position), then isInstance and C's positions; an
\ undecided class or whnf is unsupported. (The any-position pass puts the
\ type of an earlier parameter at every position through whnf, where Lean
\ does so only at an instance's out-parameter positions: a whnf refusal
\ there refuses where Lean evaluates nothing.) The test's walk state is
\ in fi-state: fi-at the parameter i, fi-type its type T, fi-class the
\ class record k.
: fi-t ( -- T ) fi-state fi-type @ ;
: fi-pi-type? ( type -- flag outcome )
  lf-meta-whnf-at-least-d ok-then? if lf-term-pi? outcome-ok else false swap then ;
: fi-earlier? ( arg i -- flag ) false swap 0 ?do over i fi-x = or loop nip ;
: fi-ho-arg? ( arg -- flag outcome )
  dup fi-state fi-at @ fi-earlier?
  if lf-fvar-type fi-pi-type? else drop false outcome-ok then ;
: fi-arg-ho? ( p -- flag outcome ) fi-t swap lf-meta-app-arg fi-ho-arg? ;
: fi-args-ho? ( -- flag outcome ) fi-t lf-meta-args# ['] fi-arg-ho? ok-any? ;
\ The flag goes on the earlier parameter that is arg (fvars.idxOf?); a
\ failed test answers false beside its outcome, which passes on.
: fi-mark ( arg -- )
  fi-state fi-at @ 0 ?do dup i fi-x = if true i fi-param fp-ho ! then loop drop ;
: fi-arg-mark ( p -- outcome )
  fi-t swap lf-meta-app-arg dup fi-ho-arg? swap if swap fi-mark else nip then ;
: fi-out? ( p -- flag ) fi-state fi-class @ elab-class-out-params cells-has? ;
: fi-out-mark ( p -- outcome ) dup fi-out? if fi-arg-mark else drop-ok then ;
: fi-marks ( k -- outcome )
  fi-state fi-class ! fi-t lf-meta-args# ['] fi-out-mark ok-each ;
\ C's class record, of T's head name (fi-head-name): isInstance answered
\ true from the same record, so none cannot be (Lean: unreachable!); it
\ fails closed.
: fi-ho-class ( -- outcome )
  fi-t fi-head-name lf-menv-class-of if fi-marks else outcome-unsupported then ;
: fi-ho-inst ( i -- outcome )
  fi-t swap lf-meta-param drop lf-type-instance?
  ok-then? if if fi-ho-class else outcome-ok then then ;
: fi-ho-at ( i -- ) dup fi-state fi-at ! fi-x lf-fvar-type fi-state fi-type ! ;
: fi-ho-any ( i -- outcome )
  fi-args-ho? ok-then? if if fi-ho-inst else drop outcome-ok then else nip then ;
: fi-ho ( i -- outcome )
  dup lf-meta-param drop lf-binder-default = if drop outcome-ok else fi-ho-any then ;
\ dependsOnHigherOrderOutParam of parameter j (fi-at, its type fi-type):
\ its type holds a parameter flagged so far (fi-occurs?, Expr.find? of the
\ flagged free variables; none flagged, no search, as Lean's isEmpty
\ test). The flag is valid when the outcome is ok.
: fi-dep-at ( k -- flag outcome )
  dup lf-param-ho? if fi-x fi-t swap fi-occurs? else drop false outcome-ok then ;
: fi-dep! ( flag -- ) fi-state fi-at @ fi-param fp-ho-dep ! ;
: fi-ho-dep ( -- outcome ) fi-state fi-at @ ['] fi-dep-at ok-any? swap fi-dep! ;
: fi-ho-step ( j -- outcome ) dup fi-ho-at fi-ho-dep ok-then? if fi-ho then ;
: fi-hos ( -- outcome ) fi-params slab-count ['] fi-ho-step ok-each ;
: fi-run ( f n -- m outcome ) fi-scan ['] fi-hos ok-and ;
\ The telescope's free variables (and inferType's) go again at the end.
: lf-meta-fun-info ( f n -- m outcome ) lf-term-mark >r fi-run r> lf-lctx-drop ;
