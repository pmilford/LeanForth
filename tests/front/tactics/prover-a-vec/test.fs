\ Unit tests of prover batch A over tests/front/vec-slice.ndjson (the
\ indexed families of tests/reference/prover-vec.lean): by-cases through
\ text on equations of Vec.cons and Tri.mk, whose injection goes through
\ C.noConfusion with an Eq index equation (Vec.cons: n + 1 = n' + 1), an
\ HEq one (Tri.mk: Vec.cons x v ≍ Vec.cons x' v') and an HEq equation
\ binder (ctor-app.fs's cnc-h-last: heq_of_eq h); then
\ meta-tactic/elim.fs's lf-elim-targets (addImplicitTargets) and
\ lf-elim-app-n (mkElimApp) on eliminator shapes cases does not pass: two
\ explicit targets (Nat.div.inductionOn), an implicit target only
\ (Eq.ndrec), an implicit target no explicit target's type names
\ (Vec.elimFree), a target of another type, and more or fewer targets
\ than the eliminator's target binders (each Lean's error: 99 here).
require ../../../support/tester.fs
require ../../../../src/load/checker.fs
require ../../../../src/load/front.fs
require ../../../../src/cli/check-lf.fs
require ../../../support/tactic-text.fs
decimal

4000000 lf-term-capacity! drop  100000 lf-cref-capacity! drop
T{ s" tests/front/vec-slice.ndjson" true lfc-library-open -> outcome-ok }T
T{ s" tests/front/vec-slice.elab.ndjson" lfc-elab-file! lfc-elab-read lfc-rooms
   -> outcome-ok outcome-ok }T
lf-author-begin
: authored ( code -- n ) dup lf-author-throw = if drop lf-author-code lf-tac-forget then ;
: code2 ( x y xt -- code ) catch dup if nip nip then authored ;
: code3 ( x y z xt -- code ) catch dup if nip nip nip then authored ;

\ ---- 1. cases on constructor equations of indexed families.
\ (vc_head, tri_mk, and vc_head's wrong twin, whose goal v = v is left
\ open: Lean's unsolved goals, 89.)
T{ s" Type implicit: α Nat implicit: n α explicit: a α explicit: b α n Vec explicit: v α n Vec explicit: w a v Vec.cons b w Vec.cons = explicit: h a b ="
   s" ' h by-cases by-rfl" tactic-ran -> 0 }T
T{ s" Nat implicit: n Nat n Vec explicit: v Nat explicit: x Nat explicit: y Nat explicit: z v x y Tri.mk v x z Tri.mk = explicit: h y z ="
   s" ' h by-cases by-rfl" tactic-ran -> 0 }T
T{ s" Type implicit: α Nat implicit: n α explicit: a α explicit: b α n Vec explicit: v α n Vec explicit: w a v Vec.cons b w Vec.cons = explicit: h v w ="
   s" ' h by-cases" tactic-ran -> 89 }T
lf-tac-forget

\ ---- 2. addImplicitTargets and mkElimApp on shapes cases never passes.
: info ( c-addr u -- info ) lfa-intern lf-menv-find lf-must lf-elim-info ;
: nlit ( n -- e ) lf-meta-nat-lit lf-must ;
T{ s" Nat.casesOn" info 2 nlit lf-elim-targets run-count -> 1 }T
T{ s" Nat.div.inductionOn" info 2 nlit ' lf-elim-targets code2 -> 99 }T
T{ s" Nat.casesOn" info s" Bool.true" lf-mk-const0 ' lf-elim-targets code2 -> 99 }T
T{ s" Eq.ndrec" info 2 nlit ' lf-elim-targets code2 -> 99 }T
T{ s" Vec.elimFree" info 2 nlit ' lf-elim-targets code2 -> 99 }T
: two ( -- run ) 0 2 nlit lf-run+ 3 nlit lf-run+ ;
T{ s" Nat.casesOn" info 0 0 ' lf-elim-app-n code3 -> 99 }T
T{ s" Nat.casesOn" info two 0 ' lf-elim-app-n code3 -> 99 }T
lf-tac-forget
.( prover-a-vec test.fs: all tests passed) cr
bye
