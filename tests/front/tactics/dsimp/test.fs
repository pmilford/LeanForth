\ Unit tests of simp family slice 4's dsimp (plan row 9.4.8z19):
\ simp/goal.fs's lf-goal-dsimp (dsimpGoal), simp/dsimp.fs's
\ lf-dsimp-main (dsimpImpl), simp/main.fs's reduceStep (lf-simp-reduce),
\ simp/args.fs's lf-dsimp-args, transform.fs's skipInstances at a lambda
\ head, discharge.fs's refusal outside a walk and tactics/dsimp.fs's
\ three spellings, over the simp slice and its data, by the classes of
\ docs/development/TEST_COVERAGE_REVIEW.md:
\ 1. outcomes: the target closed by Eq.refl (changed or not), True.intro
\    (an optParam True too), replaced by defeq or left (514); a hypothesis
\    replaced by defeq, False (an optParam False too) closing the goal
\    before the target, unchanged (514); a proof not visited; a numeral
\    whose OfNat.ofNat is to be unfolded visited; a reduced free
\    variable; a structure's projection function and a projection node
\    reduced, one of a variable kept; a match reduced, one stuck kept; a
\    head metavariable instantiated; every spelling of dsimp as text,
\    accepted, 514 and 99;
\ 2. interfaces and refusals: an argument at a lambda head's instance
\    binder not visited, at a default one visited (at its first and its
\    second binder), past its lambdas unsupported; a let, a beta-redex behind an annotation, the default
\    discharger outside a walk unsupported; reduce's bound pinned; an
\    assigned goal invalid; a location naming no local refused (a
\    definition named in dsimp's brackets is unfolded alone, simp's with
\    its equations: simp-unfold's test, over the equation slice);
\ 3. stack effects: each T{ }T checks the depth;
\ 4. state: simp's set emptied after each spelling, accepted or refused;
\    the rewrite's slabs empty after a refused dsimp;
\ 5. resources: lf-goal-dsimp's frames limited in turn, every heap
\    allocation of lf-goal-dsimp and of a by-dsimp run refused in turn:
\    full or the answer.
\ check.py beside this file compares the proofs with pinned Lean's.
\ Nothing here accepts a theorem: only the kernel's check does.
include ../../../support/heap-watch.fs
require ../../../support/tester.fs
include ../../../support/meta-sweeps.fs
require ../../../../src/load/checker.fs
require ../../../../src/load/front.fs
require ../../../../src/cli/check-lf.fs
require ../../../support/tactic-text.fs
decimal

4000000 lf-term-capacity! drop  100000 lf-cref-capacity! drop
T{ s" tests/front/simp-slice.ndjson" true lfc-library-open -> outcome-ok }T
lf-author-begin
T{ s" tests/front/simp-slice.elab.ndjson" lfc-elab-file! lfc-elab-read lfc-rooms
   -> outcome-ok outcome-ok }T
: made ( x outcome -- x ) ok? 0= abort" dsimp test: not made" ;
: did ( outcome -- ) ok? 0= abort" dsimp test: not done" ;
: nat ( -- t ) s" Nat" lf-mk-const0 ;
: c0 ( c-addr u -- e ) lf-mk-const0 ;
: decl ( c-addr u -- d ) lfa-intern lf-menv-find made ;
: binder ( type c-addr u -- fvar )
  lfa-intern swap lf-lctx-local made tuck swap 0 lf-local-new made
  lf-mctx-view swap lf-view-push made lf-mctx-view! ;
: goal ( type -- g ) 0 lf-mctx-view lf-goal-new made ;
\ A lambda's or pi's binder name and kind, recorded in the binder table.
: named ( lam c-addr u kind -- lam ) >r lfa-intern over swap r> lf-pres-binder! made ;
: eqv? ( a b -- flag ) lf-meta-eqv made ;
: head? ( e c-addr u -- flag ) rot lf-meta-head -rot lf-meta-const-named? ;
: thrown ( x xt -- outcome ) catch ?dup if nip lf-meta-outcome else drop outcome-ok then ;
: code-of ( x xt -- code ) catch dup if nip then ;
: lit# ( u -- e ) lf-meta-nat-lit made ;
: nat3 ( c-addr u -- f ) 0 0 0 3 lf-mk-const nat lf-mk-app nat lf-mk-app nat lf-mk-app ;
: inst-h ( c-addr u c-addr2 u2 -- i )
  2>r 0 1 lf-mk-const nat lf-mk-app 2r> lf-mk-const0 lf-mk-app ;
: +n ( a b -- e ) s" HAdd.hAdd" nat3 s" instHAdd" s" instAddNat" inst-h lf-mk-app
  -rot 2 lf-mk-app-n ;
: only-rule ( c-addr u -- ) lf-simp-only-set decl true lf-simp-add-decl ;
: to-unfold ( c-addr u -- ) lf-simp-only-set decl lf-simp-add-unfold ;
: dsimped ( e -- e' ) lf-dsimp-main ;
: same? ( e -- flag ) dup dsimped eqv? ;
: opt-head ( type -- f ) dup lf-level! >r s" optParam" r> lf-mk-const1 swap lf-mk-app ;
: opt ( type value -- e ) swap opt-head swap lf-mk-app ;   \ optParam type value

nat s" a" binder constant a0   nat s" b" binder constant b0
create a-cell a0 ,
: a+0 ( -- e ) s" Nat.add_zero" decl lf-menv-type a-cell 1
  lf-meta-instantiate-forall made lf-eq? drop rot drop drop ;
: a=b ( -- e ) a0 b0 lf-mk-eq ;

\ ---- 1. dsimpGoal's target: a + 0 = a with Nat.add_zero closed by
\ Eq.refl a; a = a with no rule closed by Eq.refl a, nothing changed;
\ True by True.intro, and optParam True True.intro too (isTrue's
\ cleanupAnnotations); a + 0 = b becomes a new goal a = b (the old one
\ assigned); a = b: no progress, 514, the goal open.
: target ( g -- g' | 0 ) true 0 lf-goal-dsimp ;
: closed-by? ( g c-addr u -- flag ) rot lf-instantiate! -rot head? ;
s" Nat.add_zero" only-rule
a+0 a0 lf-mk-eq goal constant g1
T{ g1 target g1 lf-instantiate! a0 lf-mk-eq-refl eqv? -> 0 true }T
lf-simp-only-set
a0 a0 lf-mk-eq goal constant g2
T{ g2 target g2 s" Eq.refl" closed-by? -> 0 true }T
T{ s" True" c0 goal dup target swap s" True.intro" closed-by? -> 0 true }T
T{ s" True" c0 s" True.intro" c0 opt goal dup target swap s" True.intro" closed-by?
   -> 0 true }T
s" Nat.add_zero" only-rule
a+0 b0 lf-mk-eq goal constant g3
g3 target constant g3'
T{ g3' g3 = g3' lf-goal-type a=b eqv? g3 lf-goal-assigned? -> false true true }T
T{ a=b goal dup ' target code-of 0<> lf-author-code rot lf-goal-assigned? -> true 514 false }T
lf-tac-forget
\ 2. An assigned goal: checkNotAssigned's refusal (invalid).
T{ g1 ' target thrown -> outcome-invalid }T

\ ---- 1. dsimpGoal's hypotheses: h : a + 0 = b with Nat.add_zero
\ replaced by defeq (a new goal whose h has type a = b); h : False closes
\ the goal by False.elim before the target is looked at, and h : optParam
\ False d too (isFalse's cleanupAnnotations); h : a = b unchanged with no
\ target: 514.
a+0 b0 lf-mk-eq s" h" binder constant h0
s" False" c0 s" d" binder constant d0
s" False" c0 d0 opt s" ho" binder constant ho
a=b s" hu" binder constant hu
: at ( g fvar -- g' | 0 ) false swap 0 swap lf-run+ lf-goal-dsimp ;
: at+ ( g fvar -- g' | 0 ) true swap 0 swap lf-run+ lf-goal-dsimp ;
: h-in ( g -- fvar ) lf-goal-view 2 lf-view-fvar ;   \ a, b, h
a=b goal constant g4
g4 h0 at constant g4'
T{ g4' g4 = g4' h-in lf-fvar-type a=b eqv? g4 lf-goal-assigned? -> false true true }T
lf-simp-only-set
T{ a=b goal dup d0 at+ swap s" False.elim" closed-by? -> 0 true }T
T{ a=b goal dup ho at swap s" False.elim" closed-by? -> 0 true }T
: at-hu ( g -- g' | 0 ) hu at ;
T{ a=b goal ' at-hu code-of 0<> lf-author-code -> true 514 }T
lf-tac-forget

\ ---- 5. lf-goal-dsimp at h : a + 0 = b: its frames (sg-frames) limited
\ in turn, and every heap allocation refused in turn (the frames and
\ slabs made anew first): the new goal's context's size, or full.
: dsimp-h ( -- n ) s" Nat.add_zero" only-rule a=b goal h0 at lf-goal-view lf-view-count ;
: p-dsimp ( x -- n outcome )
  drop ['] dsimp-h catch ?dup if lf-meta-outcome 0 swap else outcome-ok then ;
: dsimp-anew ( -- )
  sg-frames sweep-slab-anew mat-frames sweep-slab-anew mat-cells sweep-slab-anew
  xf-acts sweep-slab-anew xf-vals sweep-slab-anew xf-xs sweep-slab-anew
  sr-frames sweep-slab-anew sr-cands sweep-slab-anew sr-xs sweep-slab-anew
  simp-thms sweep-slab-anew sweep-view-anew ;
' sg-frames sweep-slab-xt !   T{ 0 ' p-dsimp slab-sweep swept? -> true }T
sweep-keep-view ' dsimp-anew sweep-slabs-xt !
T{ 0 ' p-dsimp heap-sweep swept? -> true }T
' noop sweep-slabs-xt !
lf-simp-set-new

\ ---- 1. lf-dsimp-main: a proof is not visited (doNotVisitProofs):
\ Eq.refl (2 + 3) kept by the default set, which makes 2 + 3 five
\ elsewhere; OfNat.ofNat to unfold: a numeral visited (doNotVisitOfNat's
\ continue), its class projection named unsupported (reduceProjFn?'s
\ unfoldDefinition? at instances, not ported), kept otherwise; id a with
\ id to unfold is a (dsimpReduce's free variable).
: two+three ( -- e ) 2 lit# 3 lit# +n ;
lf-simp-default
T{ two+three lf-mk-eq-refl same? two+three dsimped 5 lit# eqv? -> true true }T
s" OfNat.ofNat" to-unfold
T{ 5 lit# ' dsimped thrown -> outcome-unsupported }T
lf-simp-only-set
T{ 5 lit# same? -> true }T
: id-a ( -- e ) s" id" nat lf-level! lf-mk-const1 nat lf-mk-app a0 lf-mk-app ;
s" id" to-unfold
T{ id-a dsimped -> a0 }T
\ 2. A let variable at dsimpReduce: reduceFVar (zetaDelta off) keeps it
\ unless the set unfolds it, which LeanForth cannot tell yet: not
\ supported (main.fs's sm-fvar), also as the result of id l.
nat 0 lit# lf-lctx-let made constant l0
: id-l ( -- e ) s" id" nat lf-level! lf-mk-const1 nat lf-mk-app l0 lf-mk-app ;
T{ l0 ' dsimped thrown id-l ' dsimped thrown -> outcome-unsupported outcome-unsupported }T
\ dsimpReduce's result visited again: (fun y => a + y) 0 is a + 0 after
\ beta, a term no visit has seen, which Nat.add_zero makes a.
nat s" y" binder constant y0
create y-cell y0 ,
: lam-ay ( -- lam ) a0 y0 +n y-cell 1 lf-mk-lambda-fvars ;
s" Nat.add_zero" only-rule
T{ lam-ay 0 lit# lf-mk-app dsimped -> a0 }T
\ There dpost's rewrite sees through the redex (DiscrTree's whnfR); under
\ Eq it cannot: (fun y => a + y = b) 0 is a + 0 = b after beta, then a = b.
T{ a0 y0 +n b0 lf-mk-eq y-cell 1 lf-mk-lambda-fvars 0 lit# lf-mk-app dsimped a=b eqv?
   -> true }T
\ Under binders (Meta's telescopes bound again): fun y => y + 0 is
\ fun y => y, (y : Nat) -> Fin (y + 0) is (y : Nat) -> Fin y (Lean:
\ dsimp only [Nat.add_zero], probes of 2026-12-05); a let is refused.
: fin ( e -- e' ) s" Fin" c0 swap lf-mk-app ;
T{ y0 0 lit# +n y-cell 1 lf-mk-lambda-fvars dsimped y0 y-cell 1 lf-mk-lambda-fvars eqv?
   -> true }T
T{ y0 0 lit# +n fin y-cell 1 lf-mk-forall-fvars dsimped y0 fin y-cell 1 lf-mk-forall-fvars
   eqv? -> true }T
\ 2. An annotation (mdata) node is refused at pre, before a pre rule
\ (Nat.add_zero as a pre theorem) could rewrite it through the annotation.
lf-simp-only-set s" Nat.add_zero" decl false lf-simp-add-decl
T{ a0 0 lit# +n lf-annot-match lf-annot made ' dsimped thrown -> outcome-unsupported }T
\ 4. A refusal inside a rewrite (a left-out lemma of the default set at
\ a = a, whose rfl flag is not known) leaves the rewrite's slabs empty.
lf-simp-default
T{ a0 a0 lf-mk-eq ' dsimped thrown sr-cands slab-count sr-xs slab-count
   -> outcome-unsupported 0 0 }T

\ ---- 1. reduceStep's projections: Prod.fst of (a, b), a structure's
\ projection function, is a; the node (a, b).1 is a; p.1 of a variable p
\ is kept.
: prod-nn ( c-addr u -- f ) 0 0 2 lf-mk-const nat lf-mk-app nat lf-mk-app ;
: pair ( -- e ) s" Prod.mk" prod-nn a0 lf-mk-app b0 lf-mk-app ;
: proj0 ( e -- e' ) s" Prod" lfa-intern 0 lf-proj-of made ;
lf-simp-only-set
T{ s" Prod.fst" prod-nn pair lf-mk-app dsimped pair proj0 dsimped -> a0 a0 }T
\ (Nat.succ, b).1 a: the projection reduced and its argument put back,
\ Nat.succ a (reduceProjCont?; Lean: dsimp only closes (f, b).1 a = f a).
: nat->nat ( -- t ) nat nat lf-term-pi lf-made! s" x" lf-binder-default named ;
: prod-fn ( c-addr u -- f ) 0 0 2 lf-mk-const nat->nat lf-mk-app nat lf-mk-app ;
: fpair ( -- e ) s" Prod.mk" prod-fn s" Nat.succ" c0 lf-mk-app b0 lf-mk-app ;
T{ s" Prod.fst" prod-fn fpair lf-mk-app a0 lf-mk-app dsimped s" Nat.succ" c0 a0 lf-mk-app eqv?
   -> true }T
\ @id (Nat -> Nat) Nat.succ a: a past id's two binders, no instance
\ (skipInstances' getFunInfo has no entry for it); nothing to do.
: id-succ-a ( -- e )
  s" id" nat->nat lf-level! lf-mk-const1 nat->nat lf-mk-app s" Nat.succ" c0 lf-mk-app
  a0 lf-mk-app ;
T{ id-succ-a same? -> true }T
s" Prod" prod-nn s" p" binder constant p0
T{ p0 proj0 same? -> true }T
\ Prod.fst p with Prod.fst to unfold: reduceProjFn? finds no constructor,
\ and unfold? gives none for a projection function: kept, not p.1.
s" Prod.fst" to-unfold
T{ s" Prod.fst" prod-nn p0 lf-mk-app same? -> true }T
\ A match: Nat.pred to unfold, its match on a + 1 reduced to a.
: pred ( e -- e' ) s" Nat.pred" c0 swap lf-mk-app ;
s" Nat.pred" to-unfold
T{ a0 1 lit# +n pred dsimped -> a0 }T

\ ---- 2. reduceStep's refusals and bound, directly: a let (zeta, not
\ ported); a beta-redex whose lambda is behind an annotation (Lean's
\ isHeadBetaTargetFn false, not ported); a head metavariable instantiated
\ (?m a, ?m := fun i => Nat.zero, is Nat.zero); id applied 383 times
\ reduced (each step one id), 384 times past the bound: unsupported.
: lam0 ( kind -- lam ) >r nat s" Nat.zero" c0 lf-term-lam lf-made! s" i" r> named ;
: zero? ( e -- flag ) s" Nat.zero" c0 eqv? ;
lf-simp-only-set
T{ a0 lf-binder-default lam0 false lf-let-make lf-made! ' lf-simp-reduce thrown
   -> outcome-unsupported }T
T{ a0 lf-binder-default lam0 false lf-let-make lf-made! ' dsimped thrown
   -> outcome-unsupported }T
T{ lf-binder-default lam0 lf-annot-match lf-annot made a0 lf-mk-app ' lf-simp-reduce thrown
   -> outcome-unsupported }T
nat nat lf-term-pi lf-made! mv-natural lf-mvar-new made constant m0
m0 lf-binder-default lam0 lf-mvar-assign did
T{ m0 a0 lf-mk-app lf-simp-reduce zero? -> true }T
: id-nat ( e -- e' ) s" id" nat lf-level! lf-mk-const1 nat lf-mk-app swap lf-mk-app ;
: ids ( n -- e ) a0 swap 0 ?do id-nat loop ;
s" id" to-unfold
T{ sm-depth-max 1- ids lf-simp-reduce sm-depth-max ids ' lf-simp-reduce thrown
   -> a0 outcome-unsupported }T

\ ---- 2. skipInstances (transform.fs): an argument is skipped when
\ FunInfo's isInstance holds (FunInfo.lean:111: a class type under a
\ binder that is not explicit), not by the binder's kind alone. At a
\ lambda head: fun {i : Decidable q} => Nat.zero applied to an
\ annotated d is Nat.zero (the argument not visited: dsimp would refuse
\ the annotation), and so is fun [i : Decidable q] => ..; at
\ fun [i : Nat] => Nat.zero (no class) and at a default binder the
\ argument is visited, unsupported; (fun i => f) a b: b past the head's
\ lambdas, unsupported.
: annot-a ( -- e ) a0 lf-annot-match lf-annot made ;
nat nat lf-term-pi lf-made! s" f" binder constant f0
0 lf-term-sort lf-made! s" r" binder constant r0
: dec-r ( -- t ) s" Decidable" c0 r0 lf-mk-app ;
dec-r s" dr" binder constant dr0
: lam-dq ( kind -- lam ) >r dec-r s" Nat.zero" c0 lf-term-lam lf-made! s" i" r> named ;
: annot-dq ( -- e ) dr0 lf-annot-match lf-annot made ;
lf-simp-only-set
T{ lf-binder-implicit lam-dq annot-dq lf-mk-app dsimped zero? -> true }T
T{ lf-binder-instance lam-dq annot-dq lf-mk-app dsimped zero? -> true }T
T{ lf-binder-instance lam0 annot-a lf-mk-app ' dsimped thrown -> outcome-unsupported }T
T{ lf-binder-default lam0 annot-a lf-mk-app ' dsimped thrown -> outcome-unsupported }T
\ At a lambda head's second binder (fault s4d-lam-binder-head-type): fun
\ (x : Nat) {i : Decidable r} => Nat.zero applied to a and an annotated
\ d skips d, a class under an implicit binder; fun {i : Decidable r}
\ {x : Nat} => Nat.zero applied to d and an annotated a visits a (no
\ class), unsupported. Binder 0's type read for binder 1 turns both round.
: lam-nat-dq ( -- lam )
  dec-r s" Nat.zero" c0 lf-term-lam lf-made! s" i" lf-binder-implicit named
  nat swap lf-term-lam lf-made! s" x" lf-binder-default named ;
: lam-dq-nat ( -- lam )
  nat s" Nat.zero" c0 lf-term-lam lf-made! s" x" lf-binder-implicit named
  dec-r swap lf-term-lam lf-made! s" i" lf-binder-implicit named ;
T{ lam-nat-dq a0 lf-mk-app annot-dq lf-mk-app dsimped zero? -> true }T
T{ lam-dq-nat dr0 lf-mk-app annot-a lf-mk-app ' dsimped thrown -> outcome-unsupported }T
\ At a constant head: @inferInstance Nat a, its [i : α] no class (α a
\ variable): visited, unsupported for an annotated a (Lean visits it);
\ @ite_self Nat r d a, its {d : Decidable r} a class: d not visited by
\ Meta.transform with skipInstances (a pre that refuses an annotation),
\ which visits ite_self's explicit a.
: inst-nat ( e -- e' ) s" inferInstance" nat lf-level! lf-mk-const1 nat lf-mk-app swap lf-mk-app ;
T{ a0 inst-nat same? annot-a inst-nat ' dsimped thrown -> true outcome-unsupported }T
: no-annot ( e -- e step ) dup lf-annot? if lf-unported then lf-tf-continue ;
: no-annot-run ( e -- e' ) ['] no-annot ['] lf-tf-post-none lf-meta-transform ;
: ite-self ( d a -- e )
  >r >r s" ite_self" nat lf-level! lf-mk-const1 nat lf-mk-app r0 lf-mk-app r> lf-mk-app
  r> lf-mk-app ;
T{ annot-dq a0 ite-self dup no-annot-run eqv? dr0 annot-a ite-self ' no-annot-run thrown
   -> true outcome-unsupported }T
\ Meta.transform with its defaults, skipInstances false (transform.fs's
\ lf-meta-transform-all, expandCoe's; batch 13): that d is visited too.
: no-annot-all ( e -- e' ) ['] no-annot ['] lf-tf-post-none lf-meta-transform-all ;
T{ annot-dq a0 ite-self ' no-annot-all thrown dr0 a0 ite-self dup no-annot-all eqv?
   -> outcome-unsupported true }T

\ ---- 1. isOfNatNatLit takes 3 or more arguments (Main.lean:40):
\ @OfNat.ofNat (Nat -> Nat) 1 i a, a numeral of a function type applied,
\ is a literal dsimp does not visit (doNotVisitOfNat), so its annotated a
\ stays; visited, a would be refused.
: raw# ( u -- lit ) lit# 1 3 lf-meta-nth-arg ;
: ofnat-fn ( c-addr u -- e ) 0 1 lf-mk-const nat->nat lf-mk-app 1 raw# lf-mk-app ;
s" OfNat" ofnat-fn s" i1" binder constant i1
lf-simp-only-set
T{ s" OfNat.ofNat" ofnat-fn i1 lf-mk-app annot-a lf-mk-app same? -> true }T
: lam-f ( -- lam ) nat f0 lf-term-lam lf-made! s" i" lf-binder-default named ;
T{ lam-f a0 lf-mk-app b0 lf-mk-app ' dsimped thrown -> outcome-unsupported }T

\ ---- 2. The default discharger outside a simp walk (a dsimp of a goal
\ opens none): unsupported, never a nested simp.
: discharged ( x type -- outcome )
  ['] lf-simp-discharge-default catch ?dup if nip nip lf-meta-outcome else drop outcome-ok then ;
T{ h0 a+0 b0 lf-mk-eq discharged -> outcome-unsupported }T

\ ---- 2. simp's automatic congruence at @ite (Fin (a + 0)) q d x x: its
\ fixed type argument dsimped to Fin a, which Lean carries on (#4339):
\ not supported yet (simp/congr.fs's sc-kept), never kept as it was.
0 lf-term-sort lf-made! s" q" binder constant q0
s" Decidable" c0 q0 lf-mk-app s" dq" binder constant dq0
a0 0 lit# +n fin s" x" binder constant x0
: ite-x ( -- e ) a0 0 lit# +n fin dup lf-level! s" ite" rot lf-mk-const1 swap lf-mk-app
  q0 lf-mk-app dq0 lf-mk-app x0 lf-mk-app x0 lf-mk-app ;
: simped ( e -- e' ) lf-simp-max-steps lf-simp drop ;
s" Nat.add_zero" only-rule
T{ ite-x ' simped thrown -> outcome-unsupported }T

\ ---- 1, 4. dsimp's spellings as text: accepted, 514 (a non-rfl lemma,
\ a hypothesis as a rule, a local that is no proposition unchanged), 99
\ (the default set under an Eq: lemmas the slice lacks); at[ * ]; simp's
\ set emptied after each, accepted or refused.
: ran ( c-addr u c-addr' u' -- code ) tactic-ran lf-tac-forget ;
: emptied ( c-addr u c-addr' u' -- code n ) tactic-ran lf-simp-thms# lf-tac-forget ;
T{ s" Nat explicit: a  a 0 + a =" s" by-dsimp-only[ ' Nat.add_zero ]" emptied -> 0 0 }T
T{ s" Nat explicit: a  0 a + a =" s" by-dsimp-only[ ' Nat.zero_add ]" emptied -> 514 0 }T
T{ s" Nat explicit: a  a 2 3 + =" s" by-dsimp" emptied -> 99 0 }T
T{ s" ' Fin 2 3 + $ explicit: x  True" s" by-dsimp at[ x ] ' True.intro by-exact" emptied
   -> 0 0 }T
T{ s" Nat explicit: a  ' Fin a 0 + $ explicit: x  True"
   s" by-dsimp[ ' Nat.add_zero ] at[ x ] ' True.intro by-exact" emptied -> 0 0 }T
T{ s" Nat explicit: a  a 0 + a = explicit: h  a 0 + a ="
   s" by-dsimp-only[ ' Nat.add_zero ] at[ * ]" ran -> 0 }T
T{ s" Nat explicit: a Nat explicit: b  a b = explicit: h  a b =" s" by-dsimp-only[ ' h ]" ran
   -> 514 }T
T{ s" Nat explicit: a  a a =" s" by-dsimp-only[ ] at[ a ]" ran -> 514 }T
\ The target's sides compared at reducible transparency: Nat.pred (a + 1)
\ and a are defeq by Nat.pred's unfolding alone, so not closed (514).
T{ s" Nat explicit: a  ' Nat.pred a 1 + $  a  =" s" by-dsimp-only[ ]" ran -> 514 }T
\ A target that is no Eq and stays: 514 (Lean's w_true). Nat.pred a with
\ Nat.pred to unfold: its match on a is stuck and stays (Lean's h becomes
\ (match a with ..) = a).
T{ s" False" s" by-dsimp-only[ ]" ran -> 514 }T
\ simp's automatic congruence dsimps ite's fixed type argument
\ Fin (a + 0) to Fin a: Lean carries the new argument on (#4339), not
\ supported yet (simp/congr.fs's sc-kept).
T{ s" Nat explicit: a  ' Fin a 0 + $ explicit: x  Prop explicit: p  ' Decidable p $ instance: d  ' ite p $ x $ x $  x  ="
   s" by-simp-only[ ' Nat.add_zero ]" ran -> 99 }T
T{ s" Nat explicit: a  ' Nat.pred a $  a  = explicit: h  True"
   s" by-dsimp-only[ ' Nat.pred ] at[ h ] ' True.intro by-exact" ran -> 0 }T
\ 2. A location that names no local is refused.
T{ s" Nat explicit: a  a a =" s" by-dsimp-only[ ] at[ zz ]" ran 0<> -> true }T
\ 2. '* in dsimp's brackets: dsimp's syntax has no simpStar
\ (Init/Tactics.lean:743-744), Lean's parse error 515, wherever it stands
\ and before any item is applied (-' h before it is not refused first).
: hab ( -- c-addr u ) s" Nat explicit: a Nat explicit: b  a b = explicit: h  a b =" ;
T{ hab s" by-dsimp-only[ '* ]" emptied -> 515 0 }T
T{ hab s" by-dsimp[ '* ]" emptied -> 515 0 }T
T{ hab s" by-dsimp-only[ ' Nat.add_zero '* ]" emptied -> 515 0 }T
T{ hab s" by-dsimp-only[ '* -' h ]" emptied -> 515 0 }T
T{ hab s" by-dsimp-only[ -' h '* ]" emptied -> 515 0 }T

\ ---- 5. A by-dsimp run, every heap allocation refused in turn.
: p-text ( x -- code outcome )
  drop s" Nat explicit: a  a 0 + a =" s" by-dsimp-only[ ' Nat.add_zero ]" text-full ;
T{ 0 ' p-text heap-sweep swept? -> true }T
lf-tac-forget

.( dsimp test.fs: all tests passed) cr
bye
