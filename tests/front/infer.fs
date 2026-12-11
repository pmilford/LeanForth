\ Unit tests of the front end's type inference (plan FE1c;
\ src/front/infer.fs) over the Init slice, with the variables of
\ tests/front/whnf-cases.fs: constants with their universe arguments, free
\ variables, let variables, metavariables, sorts and applications, each
\ with its type; every outcome -- unsupported (lambda, pi, let and
\ projection terms and heads, a lambda argument, a type whnf would have to
\ unfold), invalid (no term, a loose bound variable, an unknown or
\ stale leaf, a wrong number of levels, a function expected), full (a
\ refused allocation), exhausted (whnfCore's fuel). Every T{ }T checks the
\ data stack's depth. tests/front/check_whnf.py compares the types with
\ pinned Lean's.
include ../support/tester.fs
include ../support/heap-watch.fs
include ../support/meta-sweeps.fs
require ./whnf-cases.fs

: leaf= ( t1 t2 -- flag )
  over lf-term-first@ over lf-term-first@ = >r lf-term-second@ swap lf-term-second@ = r> and ;
: same? ( t1 t2 -- flag )
  2dup = if 2drop true exit then
  over lf-term-tag@ over lf-term-tag@ <> if 2drop false exit then
  over lf-term-tag@ lf-term-binary-tag? 0= if leaf= exit then
  over lf-term-first@ over lf-term-first@ recurse 0= if 2drop false exit then
  lf-term-second@ swap lf-term-second@ recurse ;
: infer= ( term expected -- flag outcome ) >r lf-infer r> swap >r same? r> ;
: add ( -- t ) 0 s" Nat.add" cn ;
: pair ( a b -- t ) >r >r l0 l0 2 s" Prod.mk" cn nat app nat app r> app r> app ;
nat nat lf-term-pi must constant nat>nat

\ ---- Full: the first call's first allocation refused; then it works.
T{ 1 heap-refusals ! add fk app fk app lf-infer heap-refusals @ -> -1 outcome-full 0 }T
T{ add fk app fk app nat infer= -> true outcome-ok }T

\ ---- Leaves and applications.
T{ add nat nat nat lf-term-pi must lf-term-pi must infer= -> true outcome-ok }T
T{ add fk app nat nat lf-term-pi must infer= -> true outcome-ok }T
T{ fk nat infer= ?n nat infer= fg nat infer= -> true outcome-ok true outcome-ok true outcome-ok }T
T{ rec fm app fz app fs app fk app fm fk app infer= -> true outcome-ok }T
T{ succ fk app nat infer= -> true outcome-ok }T
T{ nat lv1 sort infer= -> true outcome-ok }T
T{ l0 sort lv1 sort infer= -> true outcome-ok }T

nat nat>nat lf-lctx-let made constant ftype
nat mv-natural lf-mvar-new made constant ?t
0 ?t ftype lf-mvar-assign made drop
nat ?t lf-lctx-local made constant fh
lv1 sort mv-natural lf-mvar-new made constant ?ty
nat ?ty lf-lctx-local made constant fu

\ ---- Lambdas: the body's type closed over the binders.
T{ nat 0 bv lam nat>nat infer= -> true outcome-ok }T
T{ nat nat 1 bv lam lam nat nat>nat lf-term-pi must infer= -> true outcome-ok }T
: eq-refl ( a -- t ) >r lv1 1 s" Eq.refl" cn nat app r> app ;
: eq ( a b -- t ) >r >r lv1 1 s" Eq" cn nat app r> app r> app ;
T{ nat 0 bv eq-refl lam  nat 0 bv 0 bv eq lf-term-pi must infer= -> true outcome-ok }T
T{ nat ?n lam nat>nat infer= -> true outcome-ok }T
\ A later binder's domain over an earlier one: fun a (h : a = a) => h.
T{ nat 0 bv 0 bv eq 0 bv lam lam
   nat 0 bv 0 bv eq 1 bv 1 bv eq lf-term-pi must lf-term-pi must infer= -> true outcome-ok }T
\ A lambda's type with a metavariable left once instantiated keeps it
\ (elimMVarDeps: no metavariable's context holds the lambda's new
\ variables): fun _ => fu is Nat -> ?ty. A body of no inferable kind, a
\ body that is no function applied: unsupported, invalid. An assigned
\ one is instantiated first: fun _ => fh is Nat -> ftype.
T{ nat fu lam nat ?ty lf-term-pi must infer= -> true outcome-ok }T
T{ nat nat fk 0 bv let lam lf-infer -> -1 outcome-unsupported }T
\ Its binder is left in if-xs, which the next inference starts without.
T{ if-xs slab-count 0> fk lf-infer nip if-xs slab-count -> true outcome-ok 0 }T
T{ nat fh lam nat ftype lf-term-pi must infer= -> true outcome-ok }T
\ A domain too (elimMVarDeps follows the assignment): fun x : ?t => x is
\ ftype -> ftype.
T{ ?t 0 bv lam ftype ftype lf-term-pi must infer= -> true outcome-ok }T
T{ nat fs 0 bv app lam lf-infer -> -1 outcome-invalid }T

\ A constant whose universe arguments differ: each parameter gets its own
\ (Quot.lift.{1,2}: alpha : Sort 1, beta : Sort 2).
: qlift-type ( -- type ) lv1 lv2 2 s" Quot.lift" cn lf-infer drop ;
T{ qlift-type lf-term-first@ lv1 sort same? -> true }T
T{ qlift-type lf-term-second@ lf-term-second@ lf-term-first@ lv2 sort same? -> true }T

\ ---- Unsupported.
\ Pis: Sort of imax of the domains' levels and the body's, normalized.
T{ nat>nat lv1 sort infer= nat 0 bv 0 bv eq lf-term-pi must l0 sort infer=
   -> true outcome-ok true outcome-ok }T
T{ l0 sort l0 sort lf-term-pi must lv1 sort infer= -> true outcome-ok }T
T{ lv1 sort nat lf-term-pi must lv1 lf-level-succ drop sort infer= -> true outcome-ok }T
\ A domain whose type is no sort (Lean: type expected).
T{ fk fk lf-term-pi must lf-infer -> -1 outcome-invalid }T
\ A domain, or a lambda's body, that is itself a pi: inferred nested
\ (statement slice B), its binders popped again: (Nat → Nat) → Nat and
\ (Type → Nat) → Nat, ∀ (T : Type) (f : Nat → Nat), Nat (T's level
\ after f's nested one), fun x : Nat => Nat → Nat.
T{ nat>nat nat tpi lv1 sort infer= lv1 sort nat tpi nat tpi lv2 sort infer=
   -> true outcome-ok true outcome-ok }T
T{ lv1 sort nat>nat nat tpi tpi lv2 sort infer= -> true outcome-ok }T
T{ nat nat>nat lam nat lv1 sort tpi infer= -> true outcome-ok }T
T{ nat>nat nat tpi nat tpi lf-infer drop lf-term-first@ lv1 = -> true }T
\ A domain whose type of type is a metavariable (Lean would assign it
\ Sort ?u), a definition alone or an application whnf would unfold.
nat mv-natural lf-mvar-new made constant ?x
?x lf-lctx-local made constant fdom
lv1 1 s" outParam" cn lf-lctx-local made constant fo
\ (outParam.{1} alone: getLevel's whnfD unfolds it to a lambda, no sort:
\ invalid, Lean's "type expected"; branch s2-tactics.)
T{ fdom nat lf-term-pi must lf-infer fo nat lf-term-pi must lf-infer
   -> -1 outcome-unsupported -1 outcome-invalid }T
T{ nat fk 0 bv let lf-infer -> -1 outcome-unsupported }T
\ A lambda at an application's head (a beta redex, as simp's rewrite with
\ a hypothesis rule makes): its type inferred nested, then the arguments
\ put in (inferAppType): (fun x => x) k is Nat; (fun x => Eq.refl x) k is
\ k = k. Inside a lambda its binders are closed and popped above the
\ enclosing one's: fun y => (fun x => Eq.refl x) y is ∀ y, y = y (the
\ enclosing y must stay free while the inner pi is made, then be closed).
T{ nat 0 bv lam fk app nat infer= -> true outcome-ok }T
T{ nat 0 bv eq-refl lam fk app fk fk eq infer= -> true outcome-ok }T
T{ nat nat 0 bv eq-refl lam 0 bv app lam  nat 0 bv 0 bv eq lf-term-pi must infer=
   -> true outcome-ok }T
\ The inner body over the enclosing binder too: fun y => (fun x => x = y)
\ y is Nat → Prop; fun y => (fun x => x) y is Nat → Nat.
T{ nat nat 0 bv 1 bv eq lam 0 bv app lam  nat l0 sort lf-term-pi must infer=
   -> true outcome-ok }T
T{ nat nat 0 bv lam 0 bv app lam nat>nat infer= -> true outcome-ok }T
\ The enclosing binder of another type than the inner one's: fun (y :
\ Prop) => (fun x : Nat => x) k is Prop → Nat (closed over the
\ enclosing y too, the inner pi would take k for y: Nat → Nat).
T{ l0 sort nat 0 bv lam fk app lam  l0 sort nat lf-term-pi must infer= -> true outcome-ok }T
\ A head lambda whose type keeps a metavariable: (fun _ => fu) k is ?ty.
T{ nat fu lam fk app ?ty infer= -> true outcome-ok }T
\ A lambda argument put in for a bound variable at an application's head
\ is applied by a beta step: Nat.rec's type `motive t` with a lambda
\ motive; under a binder of the type the argument is that binder's loose
\ variable, put in as it is (Lean's instantiateBetaRevRange: (t : Nat) ->
\ Nat); where the motive's own binders lie around it, lifted by them
\ (simp batch 6, B; Lean's betaRev through instantiate's
\ lift_loose_bvars): motive := fun t => (x : Nat) -> t = x gives
\ (t : Nat) -> (x : Nat) -> t = x.
T{ rec nat nat lam app fz app fs app fk app nat infer= -> true outcome-ok }T
T{ rec nat 0 bv 0 bv eq lam app fz app fs app fk app fk fk eq infer= -> true outcome-ok }T
T{ rec nat nat lam app fz app fs app nat>nat infer= -> true outcome-ok }T
T{ rec nat nat 1 bv 0 bv eq tpi lam app fz app fs app nat nat 1 bv 0 bv eq tpi tpi infer=
   -> true outcome-ok }T
\ A whnf point inside the spine (inferAppType's j): `motive k` is no pi
\ until beta makes it one, and the argument after it is put in last.
T{ rec nat nat 0 bv 0 bv eq tpi lam app fz app fs app fk app fa app fa fa eq infer=
   -> true outcome-ok }T
\ The type is no pi and whnfD unfolds it, as Lean's inferAppType does:
\ fq : outParam (Nat -> Nat), fq k : Nat (branch s2-tactics).
lv1 1 s" outParam" cn nat>nat app lf-lctx-local made constant fq
T{ fq fk app nat infer= -> true outcome-ok }T
T{ 0 lf-term-sort must lf-infer -> -1 outcome-unsupported }T

\ ---- Invalid: no term, a loose bound variable, a wrong number of
\ levels, a function expected (a type with a constant, a free variable
\ or a sort at the head that no whnf makes a pi).
T{ -1 lf-infer 0 bv lf-infer -> -1 outcome-invalid -1 outcome-invalid }T
T{ lv1 1 s" Nat.add" cn lf-infer 0 s" Nat.rec" cn lf-infer -> -1 outcome-invalid -1 outcome-invalid }T
T{ fs fk app lf-infer nat fk app lf-infer -> -1 outcome-invalid -1 outcome-invalid }T
T{ fm fk app lf-infer -> -1 outcome-invalid }T
\ A function whose type is a lambda: whnf leaves it, so no function
\ either (Lean: function expected; review fe1c-2 L2).
nat 0 bv lam lf-lctx-local made constant fl
T{ fl fk app lf-infer -> -1 outcome-invalid }T
\ A type with an inductive type's application at the head (Nat Nat:
\ ill-typed, but inference does not check) is no function either; a
\ constant no declaration has is invalid (Lean: unknown constant).
nat nat app lf-lctx-local made constant fw
T{ fw fk app lf-infer -> -1 outcome-invalid }T
: unknown ( -- t ) 0 s" motive" menv-part lf-name-generation @ lv-pairs 0 lf-cref-new must
  lf-cterm-new must drop ;
T{ unknown lf-infer unknown fk app lf-infer -> -1 outcome-invalid -1 outcome-invalid }T
\ A type that is a definition alone: whnfD unfolds it to a lambda, no pi:
\ invalid, Lean's "function expected" (branch s2-tactics).
lv1 1 s" outParam" cn lf-lctx-local made constant ft
T{ ft fk app lf-infer -> -1 outcome-invalid }T
T{ 0 bv fk app lf-infer -> -1 outcome-invalid }T

\ ---- Projections (inferProjType; S2 merge B). check_whnf.py compares
\ the accepted cases with pinned Lean's; here every other outcome.
: fin-mk ( -- t ) 0 s" Fin.mk" cn fk app fa app fb app ;
: add-nat ( -- t ) 0 s" instAddNat" cn ;
T{ fa fb pair 0 proj nat infer= fa fb pair 1 proj nat infer= -> true outcome-ok true outcome-ok }T
T{ fp 0 proj nat infer= add-nat 0 s" Add" projn fk app fx app nat infer=
   -> true outcome-ok true outcome-ok }T
\ The field after val names it as fin-mk.0 (Lean's mkProj).
: lt ( a b -- t ) >r >r l0 1 s" LT.lt" cn nat app 0 s" instLTNat" cn app r> app r> app ;
T{ fin-mk 1 s" Fin" projn fin-mk 0 s" Fin" projn fk lt infer= -> true outcome-ok }T
\ The structure's type is whnf'd first: outParam (Prod Nat Nat).
lv1 1 s" outParam" cn l0 l0 2 s" Prod" cn nat app nat app app char r local constant fop
T{ fop 1 proj nat infer= -> true outcome-ok }T
\ Invalid ("invalid projection"): a structure of another name, a type
\ that is no structure (two constructors, Or's first with a field; no
\ constant at the head), a field index past the constructor's fields,
\ an unknown constant.
T{ fp 0 s" Fin" projn lf-infer fk 0 proj lf-infer -> -1 outcome-invalid -1 outcome-invalid }T
0 s" True" cn constant tru
0 s" Or" cn tru app tru app char o local constant f-or
T{ f-or 0 s" Or" projn lf-infer -> -1 outcome-invalid }T
lv1 1 s" List" cn nat app char l local constant fls
T{ fls 0 s" List" projn lf-infer fl 0 proj lf-infer -> -1 outcome-invalid -1 outcome-invalid }T
T{ fp 2 proj lf-infer unknown 0 proj lf-infer -> -1 outcome-invalid -1 outcome-invalid }T
\ Unsupported: a structure with an index (Eq's one constructor), a
\ projection of a projection, of a let, of a lambda applied.
lv1 1 s" Eq" cn nat app fk app fk app char e local constant feq
T{ feq 0 s" Eq" projn lf-infer fp 0 proj 0 proj lf-infer
   -> -1 outcome-unsupported -1 outcome-unsupported }T
T{ nat fp 0 bv let 0 proj lf-infer nat fp lam fk app 0 proj lf-infer
   -> -1 outcome-unsupported -1 outcome-unsupported }T
\ Invalid answers of the steps: an ill-typed structure (Nat Nat) has no
\ type; a free variable of no structure type at all.
T{ nat nat app 0 proj lf-infer fs 0 proj lf-infer -> -1 outcome-invalid -1 outcome-invalid }T
\ Full: each allocation refused in turn gives full, never another answer.
: proj-at ( k -- outcome )
  fin-mk 1 s" Fin" projn swap heap-refusals ! lf-infer nip 0 heap-refusals ! ;
: ok-or-full? ( outcome -- flag ) dup ok? swap outcome-full = or ;
: proj-sweep ( -- flag ) true 12 1 do i proj-at ok-or-full? and loop ;
T{ proj-sweep 1 proj-at -> true outcome-full }T

\ ---- Exhausted: whnfCore's fuel runs out on a type that is no pi.
T{ 1 lf-whnf-fuel! fh fk app lf-infer 0 lf-whnf-fuel! -> -1 outcome-exhausted }T
T{ fh fk app nat infer= -> true outcome-ok }T

\ ---- lf-meta-instantiate-rev-beta (src/front/beta-inst.fs): #k below m
\ is argument k, a larger one m less, below the depth itself; a bound
\ variable at an application's head takes its arguments by a beta step.
create xs 4 cells allot
: x1 ( a -- addr 1 ) xs ! xs 1 ;
: x2 ( a0 a1 -- addr 2 ) xs cell+ ! xs ! xs 2 ;
: rb= ( body addr m expected -- flag outcome )
  >r lf-meta-instantiate-rev-beta r> swap >r same? r> ;
T{ 0 bv fk x1 fk rb= 1 bv fk x1 0 bv rb= -> true outcome-ok true outcome-ok }T
\ Loose indices beyond the arguments are m less, under binders too
\ (review fe1c-2 re-check N1).
T{ 2 bv fk x1 1 bv rb= 5 bv fk fa x2 3 bv rb= -> true outcome-ok true outcome-ok }T
T{ nat 3 bv lam fk x1 nat 2 bv lam rb= 3 bv fk x1 2 bv rb= -> true outcome-ok true outcome-ok }T
T{ nat 1 bv lam fk x1 nat fk lam rb= nat 0 bv lam fk x1 nat 0 bv lam rb=
   -> true outcome-ok true outcome-ok }T
T{ 0 bv fa app sfun x1 fs fa app rb= -> true outcome-ok }T
T{ 1 bv 0 bv app fa sfun x2 fs fa app rb= -> true outcome-ok }T
T{ 1 bv 0 bv app sfun fa x2 fa sfun app rb= -> true outcome-ok }T
T{ fk xs 0 fk rb= 1 bv fk x1 0 bv rb= -> true outcome-ok true outcome-ok }T
\ A head bound inside the body stays; a node holding a metavariable is
\ visited and kept when nothing in it changes; a body with many nodes to
\ make grows the memo's table.
T{ nat 0 bv 1 bv app lam sfun x1 nat 0 bv sfun app lam rb= -> true outcome-ok }T
T{ ?n fk app fa x1 ?n fk app rb= -> true outcome-ok }T
: chain ( x -- t ) fa 6 0 do over app loop nip ;
T{ 0 bv chain fk x1 fk chain rb= -> true outcome-ok }T
\ An argument with a loose bound variable is put in lifted by the depth
\ (simp batch 6, B; Lean's visitBVar, liftLooseBVars 0 offset): as it is
\ at depth 0, one more under a binder. A beta step under a binder (its
\ argument #0 is loose there) lifts it under the lambda's own binders
\ (fun x => Nat -> x applied to #0 under one binder: Nat -> #1).
T{ 0 bv 0 bv x1 0 bv rb= nat 1 bv lam 0 bv x1 nat 1 bv lam rb= -> true outcome-ok true outcome-ok }T
T{ nat 1 bv lam 2 bv x1 nat 3 bv lam rb= -> true outcome-ok }T
T{ nat 1 bv 0 bv app lam sfun x1 sfun rb= -> true outcome-ok }T
\ An annotation (core/annotations.fs, S2 merge B) keeps its key around its
\ child's image, and is the same node when the child stays.
: ann ( t -- t' ) lf-annot-match lf-annot ok? 0= abort" annotation" ;
T{ 0 bv ann fk x1 fk ann rb= fk ann dup fa x1 lf-meta-instantiate-rev-beta drop =
   -> true outcome-ok true }T
: deep-fun ( -- t ) nat nat 1 bv tpi lam ;   \ fun x => Nat -> x, a binder around x
T{ nat 1 bv 0 bv app lam deep-fun x1 deep-fun rb= -> true outcome-ok }T
\ Arguments with loose bound variables beside closed ones: each lifted
\ where it is put in; every heap claim of the walks (the rebuild, the
\ lift's, the beta step's instantiation) refused in turn, and room for j
\ new terms: full, or the same term.
deep-fun constant deep   1 bv constant b1
nat 1 bv 0 bv app 3 bv tpi lam constant deep-body   \ fun y => (#1 y) -> #3
: rb-deep ( body -- t outcome ) deep b1 x2 lf-meta-instantiate-rev-beta ;
T{ deep-body rb-deep drop lf-term-second@ dup lf-term-first@ nat 1 bv tpi same? swap
   lf-term-second@ 3 bv same? -> true true }T
T{ deep-body ' rb-deep heap-sweep swept? deep-body ' rb-deep room-sweep swept? -> true true }T
\ Invalid: no body, no argument, a negative m.
T{ -1 fk x1 lf-meta-instantiate-rev-beta 0 bv -1 x1 lf-meta-instantiate-rev-beta
   -> -1 outcome-invalid -1 outcome-invalid }T
T{ 0 bv xs -1 lf-meta-instantiate-rev-beta -> -1 outcome-invalid }T
\ Full: the memo's table refused; then the same call works.
T{ 1 heap-refusals ! 0 bv fk x1 lf-meta-instantiate-rev-beta heap-refusals @
   -> -1 outcome-full 0 }T
T{ 0 bv fk x1 fk rb= -> true outcome-ok }T

\ ---- Resources (class 5) of inferType's paths (S2's coverage debt,
\ 2026-11-19; tests/support/meta-sweeps.fs): a projection's type
\ (inferProjType: the structure's type, the constructor's parameters and
\ fields), a lambda's (its telescope closed into pis), a pi's (one with
\ a pi in a domain, nested) and a
\ sort's (their levels), an application's, each with every heap
\ allocation refused in turn (infer's and whnf's slabs given back first)
\ and with every term refused in turn: the answer or full, never another
\ answer; a sort's and a pi's type whose level finds no room: full.
: infer-slabs-anew ( -- )
  if-args sweep-slab-anew if-levels sweep-slab-anew if-xs sweep-slab-anew if-lams sweep-slab-anew
  wc-frames sweep-slab-anew wc-args sweep-slab-anew wc-margs sweep-slab-anew wc-levels sweep-slab-anew
  wc-hs sweep-slab-anew uf-args sweep-slab-anew uf-levels sweep-slab-anew ;
' infer-slabs-anew sweep-slabs-xt !
: i-proj ( -- e xt ) fin-mk 1 s" Fin" projn ['] lf-infer ;
: i-lam ( -- e xt ) nat nat 1 bv lam lam ['] lf-infer ;
: i-pi ( -- e xt ) nat nat>nat lf-term-pi must ['] lf-infer ;
: i-sort ( -- e xt ) lv1 sort ['] lf-infer ;
: i-app ( -- e xt ) add fk app fk app ['] lf-infer ;
T{ i-proj heap-sweep swept? i-proj room-sweep swept? -> true true }T
T{ i-lam heap-sweep swept? i-lam room-sweep swept? -> true true }T
T{ i-pi heap-sweep swept? i-pi room-sweep swept? -> true true }T
: i-nested ( -- e xt ) lv1 sort nat>nat nat lf-term-pi must lf-term-pi must ['] lf-infer ;
T{ i-nested heap-sweep swept? i-nested room-sweep swept? -> true true }T
T{ i-app heap-sweep swept? i-sort room-sweep swept? -> true true }T
: lvl ( n -- level ) 0 swap 0 ?do lf-level-succ must loop ;
: levels-crowded ( e xt -- x outcome )
  lf-levels store-limit @ >r lf-levels store-count @ lf-levels store-limit! drop execute
  r> lf-levels store-limit! drop ;
\ A max whose metavariables' values make a level no store holds yet,
\ max q r (review N1: mvars.fs's mvl-kept): with no room for a level
\ both instantiations end full, never another level; with room, ok.
0 s" q" lf-name-str drop lf-level-param drop constant n1q
0 s" r" lf-name-str drop lf-level-param drop constant n1r
T{ lf-level-mvar-new nip lf-level-mvar-new nip -> outcome-ok outcome-ok }T
lf-level-count @ 2 - constant n1a  lf-level-count @ 1- constant n1b
n1a n1b lf-level-tag-max lf-level-binary drop constant abmax
T{ n1a n1q lf-level-mvar-assign n1b n1r lf-level-mvar-assign -> outcome-ok outcome-ok }T
T{ abmax ' lf-level-instantiate-mvars levels-crowded nip
   abmax ' lf-level-instantiate-named levels-crowded nip -> outcome-full outcome-full }T
T{ abmax lf-level-instantiate-mvars nip abmax lf-level-instantiate-named nip
   -> outcome-ok outcome-ok }T
\ levelMVarToParam's term walk (second re-check B2): a constant over abmax
\ and max 1 0 (no metavariable) tests each level for one and visits both,
\ a Sort over abmax its level; with each heap request refused in turn and
\ with each term or level refused: the answer or full, never another term.
create n1pairs 4 cells allot
: n1pair! ( addr level -- ) dup lf-level-identity drop swap rot 2! ;
1 lvl 0 lvl lf-level-tag-max lf-level-binary drop constant n1fixed
n1pairs abmax n1pair!  n1pairs 2 cells + n1fixed n1pair!
0 s" C" lf-name-str drop lf-name-generation @ n1pairs 2 lf-cref-new must
lf-cterm-new must drop constant n1c
: i-named ( -- e xt ) n1c ['] lf-instantiate-named ;
: i-named-sort ( -- e xt ) abmax sort ['] lf-instantiate-named ;
T{ i-named heap-sweep swept? i-named room-sweep swept? -> true true }T
' lf-levels sweep-store-xt !
T{ i-named room-sweep swept? i-named-sort room-sweep swept? -> true true }T
' lf-terms sweep-store-xt !
T{ i-named-sort heap-sweep swept? -> true }T
9 lvl sort constant sort9
T{ sort9 ' lf-infer levels-crowded sort9 sort9 lf-term-pi must ' lf-infer levels-crowded
   -> -1 outcome-full -1 outcome-full }T
\ The budget of the whnf steps inferProjType takes (the structure's
\ type, the constructor's type and each field's pi): every budget below
\ the least that suffices is exhausted, that one gives the type.
: budget-run ( b -- outcome )
  lf-meta-budget >r lf-meta-budget! fin-mk 1 s" Fin" projn lf-infer nip r> lf-meta-budget! ;
: budget-sweep ( -- n outcome ) 0 begin dup budget-run dup outcome-exhausted = while drop 1+ repeat ;
T{ budget-sweep swap 0> -> outcome-ok true }T
\ A structure's type with fewer arguments than the structure's
\ parameters (Prod Nat): Lean's "invalid projection", invalid.
l0 l0 2 s" Prod" cn nat app lf-lctx-local made in-view constant f-prod1
T{ f-prod1 0 proj lf-infer -> -1 outcome-invalid }T
\ At transparency all, a head whose type is a definition's application
\ (outParam (Nat -> Nat)) is made a pi by whnf at all (withAtLeast-
\ Transparency .default keeps all).
lv1 1 s" outParam" cn nat>nat app lf-lctx-local made in-view constant f-outp
: at-all ( t -- type outcome ) lf-defeq-mode >r lf-tr-all lf-defeq-mode! lf-infer r> lf-defeq-mode! ;
T{ f-outp fk app at-all swap nat same? lf-defeq-mode -> outcome-ok true lf-tr-default }T
\ ---- Stale leaves: after the contexts are emptied, a metavariable and a
\ free variable made before are invalid.
lf-mctx-reset
T{ ?n lf-infer ?n fk app lf-infer -> -1 outcome-invalid -1 outcome-invalid }T
lf-lctx-reset
T{ fk lf-infer fs fk app lf-infer -> -1 outcome-invalid -1 outcome-invalid }T
\ inferProjType's constructor check (if-ctor-kind, split out of if-ctor
\ by cleanup-families-2): a constructor's declaration passes as it is,
\ any other is invalid (Lean's "invalid projection"), which data no
\ export gives reaches only here.
T{ s" Nat.succ" menv-decl dup if-ctor-kind swap rot = s" Nat" menv-decl if-ctor-kind
   -> outcome-ok true -1 outcome-invalid }T
\ mkConstWithFreshMVarLevels (meta-env.fs's lf-meta-const-with): me-pairs
\ with room for instHAdd's one level but not for its copy last first
\ (me-again, Lean's mkFreshLevelMVars order) is full, no constant; with
\ room for both, the constant (simp batch 3, task D).
me-pairs slab-limit constant pairs-limit
: fresh-hadd-in ( j -- term outcome )
  me-pairs sweep-slab-limit s" instHAdd" menv-name lf-menv-find drop lf-meta-const-fresh ;
T{ 1 fresh-hadd-in 2 fresh-hadd-in nip -> -1 outcome-full outcome-ok }T
pairs-limit me-pairs sweep-slab-limit
\ The fed input as loading left it (S1 §1, trust point 3).
T{ lf-input-intact? -> true }T

bye
