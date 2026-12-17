\ Unit tests of by-omega (batch O1: src/front/tactics/omega.fs, the
\ omega folder src/front/omega/, canonicalizer.fs, closure.fs and
\ meta-tactic/false-or-by-contra.fs) over omega's slice of Init in an
\ authoring run, by the classes of docs/development/TEST_COVERAGE_REVIEW.md:
\ 1. outcomes through LeanForth text (tests/support/tactic-text.fs):
\    accepted over Nat and Int (strict and weak bounds, equalities solved,
\    Nat subtraction's case split, a disjunction in a hypothesis split,
\    And, Not, Iff, ≠, min, max, if-then-else, / and % by a numeral, a
\    Nat cast, ∣, a pi goal, assumption first); Lean's 660 (no usable
\    constraint, a goal that is no proposition); not supported yet (99): a
\    hard equality (bmod, batch O2), a failure with constraints left (the
\    counterexample text);
\ 2. the hazard of the design (atoms by alpha-equivalence, not by the
\    node): one atom under two binders' bodies, f x in two hypotheses;
\    the canonicalizer's keys (implicit arguments passed over) and canon's
\    hit and miss;
\ 3. stack effects: each T{ }T checks the depth;
\ 4. the closure's universes (Closure's collectLevel): each parameter met
\    renamed u_i in the order met, given back as the level arguments; a
\    level metavariable not supported yet; no room for u_i's level: full;
\ 6. resources: one run through text with every heap allocation refused
\    in turn: the answer or full, never another error.
\ Nothing here accepts a theorem: only the kernel's check does.
require ../../../support/tester.fs
include ../../../support/heap-watch.fs
include ../../../support/meta-sweeps.fs
require ../../../../src/load/checker.fs
require ../../../../src/load/front.fs
require ../../../../src/cli/check-lf.fs
require ../../../support/tactic-text.fs
decimal

4000000 lf-term-capacity! drop  100000 lf-cref-capacity! drop
T{ s" tests/front/omega-slice.ndjson" true lfc-library-open -> outcome-ok }T
T{ s" tests/front/omega-slice.elab.ndjson" lfc-elab-file! lfc-elab-read lfc-rooms
   -> outcome-ok outcome-ok }T
lf-author-begin
: made ( x outcome -- x ) ok? 0= abort" omega test: not made" ;
: ran ( c-addr u -- code ) s" by-omega" tactic-ran lf-tac-forget ;

\ ---- 1. Outcomes through text.
T{ s" Nat explicit: a  Nat explicit: b  a b < explicit: h  a 2 + b 1 + ≤" ran -> 0 }T
T{ s" Nat explicit: a  a 3 < explicit: h1  5 a < explicit: h2  False" ran -> 0 }T
T{ s" Nat explicit: a  2 a * 7 = explicit: h  False" ran -> 0 }T
T{ s" Int explicit: x  Int explicit: y  x y + 10 = explicit: h1  x y - 2 = explicit: h2  x 6 ="
   ran -> 0 }T
T{ s" Nat explicit: a  Nat explicit: b  a b - a ≤" ran -> 0 }T
T{ s" Nat explicit: a  a 2 < explicit: h  a 0 =  a 1 =  ∨" ran -> 0 }T
T{ s" Nat explicit: a  Nat explicit: b  a b <  b a <  ∨ explicit: h  a b ≠" ran -> 0 }T
T{ s" Nat explicit: a  Nat explicit: b  a b ≤  b a ≤  ∧ explicit: h  a b =" ran -> 0 }T
T{ s" Nat explicit: a  Nat explicit: b  a b ≤  b a ≤  ↔ explicit: h  a b ≤ explicit: h'  b a ≤"
   ran -> 0 }T
T{ s" Nat explicit: n  n 2 % 2 <" ran -> 0 }T
T{ s" Nat explicit: n  n 3 / 3 * n ≤" ran -> 0 }T
T{ s" Nat explicit: a  Nat explicit: b  a b Min.min a ≤" ran -> 0 }T
T{ s" Int explicit: x  Int explicit: y  x  x y Max.max ≤" ran -> 0 }T
T{ s" Nat explicit: n  3 n divides explicit: h  n 3 % 0 =" ran -> 0 }T
T{ s" Nat explicit: a  a 3 <  a 4 < →" ran -> 0 }T
T{ s" Nat explicit: a  a 3 < explicit: h  a 3 <" ran -> 0 }T   \ assumption
\ Two universes, u_1 and u_2 in the theorem, the helper's the other way
\ round (process meets α's type first): cases.lf's om_univ against Lean.
T{ s" _ Sort implicit: β  _ Sort implicit: α  β Nat → explicit: g  β explicit: y  α Nat → explicit: f  α explicit: x  x f y g + 1 < explicit: h  x f 0 ="
   ran -> 0 }T
\ The hazard: f x, two nodes or one, is one atom (by alpha-equivalence).
T{ s" Nat Nat → explicit: f  Nat explicit: x  x f 3 < explicit: h1  5 x f < explicit: h2  False"
   ran -> 0 }T
T{ s" True" ran -> 660 }T
T{ s" Prop explicit: p  p" ran -> 660 }T
T{ s" Int explicit: x  Int explicit: y  3 x * 5 y * + 1 = explicit: h1  0 x ≤ explicit: h2  x 1 ≤ explicit: h3  0 y ≤ explicit: h4  y 1 ≤ explicit: h5  False"
   ran -> 99 }T
T{ s" Nat explicit: a  Nat explicit: b  a b ≤ explicit: h  b a ≤" ran -> 99 }T

\ A goal that is no proposition: False.elim's goal False (falseOrByContra).
: nat ( -- t ) s" Nat" lf-mk-const0 ;
T{ nat mv-natural lf-mvar-new made lf-goal-false-or-by-contra lf-goal-type
   s" False" lf-meta-const-named? -> true }T

\ ---- 2. The canonicalizer: @id Nat x and @id (@id Type Nat) x have one
\ key (the implicit argument passed over) and are defeq (isDefEqArgs
\ compares implicit arguments at default transparency): one entry;
\ @List.nil Nat and @List.nil Int one key, not defeq: two; x twice: one.
: binder ( type c-addr u -- fvar )
  lfa-intern swap lf-lctx-local made tuck swap 0 lf-local-new made
  lf-mctx-view swap lf-view-push made lf-mctx-view! ;
nat s" x" binder constant fx
: id-a ( -- e ) s" id" fx 1 lf-mk-app-m ;
: id-type ( -- e ) s" id" nat 1 lf-mk-app-m ;
: id-b ( -- e ) id-a lf-meta-head id-type fx 2 lf-mk-app-n ;
T{ id-a id-b lf-canon-key= -> true }T
T{ id-a fx lf-canon-key= -> false }T
T{ id-a 0 lf-canon nip id-b swap lf-canon run-count swap id-a lf-meta-eqv made -> 1 true }T
: nil-of ( type -- e ) s" List.nil" lf-level-zero-node lf-mk-const1 swap lf-mk-app ;
: nil-n ( -- e ) nat nil-of ;
: nil-i ( -- e ) s" Int" lf-mk-const0 nil-of ;
T{ nil-n nil-i lf-canon-key= -> true }T
T{ nil-n 0 lf-canon nip nil-i swap lf-canon run-count swap nil-i lf-meta-eqv made -> 2 true }T
T{ fx 0 lf-canon nip fx swap lf-canon run-count swap fx = -> 1 true }T

\ ---- 4. The closure's universes: HAdd.hAdd.{c, a, c} meets c, then a.
: u-param ( c-addr u -- level ) lfa-intern lf-level-param 0= abort" omega test: no level" ;
: u-at ( i -- level ) lf-universe-name lf-level-param 0= abort" omega test: no level" ;
: hadd ( l1 l2 l3 -- e ) >r >r >r s" HAdd.hAdd" r> r> r> 3 lf-mk-const ;
: false-t ( -- t ) s" False" lf-mk-const0 ;
: c-a-c ( -- e ) s" c" u-param s" a" u-param s" c" u-param hadd ;
T{ false-t c-a-c lf-value-type-closure ( fvars ) drop nip  1 u-at 2 u-at 1 u-at hadd
   lf-meta-eqv made -> true }T
T{ lf-closure-universes drop 2@ swap 1 lf-universe-name 2 lf-universe-name d= -> true }T
\ The level arguments, c then a (equal by name: a level is no shared node).
: arg-names ( l1 l2 2 -- n2 n1 2 ) >r lf-level-first@ swap lf-level-first@ r> ;
T{ lf-closure-level-args arg-names -> s" a" lfa-intern s" c" lfa-intern 2 }T
: throw-code ( outcome -- n ) lf-meta-throw-base swap - ;
: closed-code ( type value -- n ) ['] lf-value-type-closure catch >r 2drop r> ;
T{ false-t lf-level-mvar-new made s" id" rot lf-mk-const1 closed-code
   -> outcome-unsupported throw-code }T
\ u_3's level refused (the level store full): full, nothing else.
lf-level-capacity constant level-room
: a-b-c ( -- e ) s" a" u-param s" b" u-param s" c" u-param hadd ;
: no-room ( type value -- outcome n ) lf-level-count @ lf-level-capacity! >r closed-code r> swap ;
T{ false-t a-b-c no-room level-room lf-level-capacity!
   -> outcome-ok outcome-full throw-code outcome-ok }T

\ ---- 6. Resources: one omega run through text, every heap allocation
\ refused in turn (3,968 runs, about 140 s on gforth): the answer or full.
: frames-anew ( -- )
  om-frames sweep-slab-anew lfa-brackets sweep-slab-anew ;
' frames-anew sweep-slabs-xt !
: p-omega ( x -- code outcome )
  drop s" Nat explicit: a  0 a ≤" s" by-omega" text-full ;
T{ 0 ' p-omega heap-sweep swept? -> true }T
lf-tac-forget
.( omega test.fs: all tests passed) cr
bye
