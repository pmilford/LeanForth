\ Unit tests of the goal equations library's injection of a constructor
\ with a proposition field (meta-tactic/injection.fs's
\ lf-goal-injection-core, getCtorNumPropFields; review of prover batch
\ A, finding 2), over the simp slice of Init
\ (tests/front/simp-slice.ndjson), whose Vector.mk {α} {n} (toArray :
\ Array α) (size_toArray : toArray.size = n) has one: Lean's numNewEqs,
\ numFields less the proof fields, is 1, and the new goal holds the one
\ equation, HEq a b (Vector.noConfusionType reduces to (a ≍ b → P) → P
\ on pinned Lean 4.35.0; noConfusion gives none for a proof), either way
\ round.
\ The patterns slice of prover-a/test.fs has no such constructor's
\ noConfusion. Nothing here accepts a theorem.
require ../support/tester.fs
require ../../src/load/checker.fs
require ../../src/load/front.fs
require ../../src/cli/check-lf.fs
decimal

4000000 lf-term-capacity! drop  100000 lf-cref-capacity! drop
T{ s" tests/front/simp-slice.ndjson" true lfc-library-open -> outcome-ok }T
lf-author-begin
T{ s" tests/front/simp-slice.elab.ndjson" lfc-elab-file! lfc-elab-read lfc-rooms
   -> outcome-ok outcome-ok }T
: made ( x outcome -- x ) ok? 0= abort" goal-injection: not made" ;
: binder ( type c-addr u -- fvar )
  lfa-intern swap lf-lctx-local made tuck swap 0 lf-local-new made
  lf-mctx-view swap lf-view-push made lf-mctx-view! ;
: goal-of ( type -- goal ) 0 lf-mctx-view lf-goal-new made ;
: true-t ( -- t ) s" True" lf-mk-const0 ;
: arr ( -- t ) s" Array" 0 1 lf-mk-const s" Nat" lf-mk-const0 lf-mk-app ;
: sized ( fvar -- p )   \ fvar.size = 2
  s" Array.size" rot 1 lf-mk-app-m 2 lf-meta-nat-lit lf-must lf-mk-eq ;
: vec ( a ha -- e ) s" Vector.mk" 2swap 2 lf-mk-app-m ;
arr s" a" binder constant fa
arr s" b" binder constant fb
fa sized s" ha" binder constant fha
fb sized s" hb" binder constant fhb
fa fha vec fb fhb vec lf-mk-eq s" h" binder constant fh
fb fhb vec fa fha vec lf-mk-eq s" h'" binder constant fh'
: injected ( fvar -- goal' n true | false ) true-t goal-of swap lf-goal-injection-core ;
\ The new goal's type is HEq a b -> True (its domain the one equation).
: domain ( goal -- t ) lf-goal-type dup lf-term-pi? 0= abort" not a pi" lf-term-first@ ;
: sides? ( t a b -- flag )   \ t is HEq a b
  rot dup lf-heq-app? 0= if 2drop drop false exit then
  lf-heq-sides rot lf-eqv! >r lf-eqv! r> and ;
T{ fh injected rot drop -> 1 true }T
T{ fh injected 2drop domain fa fb sides? -> true }T
T{ fh' injected rot domain fb fa sides? -> 1 true true }T
.( goal-injection.fs: all tests passed) cr
bye
