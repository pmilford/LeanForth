\ Unit tests of prover batch A over the patterns slice of Init
\ (tests/front/patterns-slice.ndjson) in an authoring run: by-cases and
\ by-cases-with (tactics/cases.fs) through text, with the goal equations
\ library under them (ctor-app.fs, meta-tactic/injection.fs and
\ unify-eq.fs, elim.fs's index targets, tactic-alts.fs's equations),
\ generalize at[ * ] (goal.fs's lf-local-hyps) and by-paren; the
\ library's words also called on goals and terms built here; every heap
\ allocation refused in turn at the end.
require ../../../support/tester.fs
include ../../../support/heap-watch.fs
include ../../../support/meta-sweeps.fs
require ../../../../src/load/checker.fs
require ../../../../src/load/front.fs
require ../../../../src/cli/check-lf.fs
require ../../../support/tactic-text.fs
decimal

4000000 lf-term-capacity! drop  100000 lf-cref-capacity! drop
T{ s" tests/front/patterns-slice.ndjson" true lfc-library-open -> outcome-ok }T
T{ s" tests/front/patterns-slice.elab.ndjson" lfc-elab-file! lfc-elab-read lfc-rooms
   -> outcome-ok outcome-ok }T
lf-author-begin
: made ( x outcome -- x ) ok? 0= abort" prover-a test: not made" ;
lf-meta-throw-base outcome-rejected - constant thrown-rejected
lf-meta-throw-base outcome-unsupported - constant thrown-unsupported
: authored ( code -- n ) dup lf-author-throw = if drop lf-author-code lf-tac-forget then ;
: code1 ( x xt -- code ) catch dup if nip then authored ;

: s-or ( -- c-addr u ) s" Prop explicit: p Prop explicit: q p q ∨ explicit: h q p ∨" ;
\ ---- 1. Refusals: an alternative not provided (207), not needed (645,
\ Lean's text), no inductive type (646), a target that is no free
\ variable or a let (99), and the alternatives a goal block refuses.
T{ s-or s" ' h by-cases-with | inl hp => ' Or.inr ' hp $ by-exact by-end" tactic-ran -> 207 }T
T{ s" Nat explicit: a 0 a 1 + = explicit: h False" s" ' h by-cases-with | refl => by-rfl by-end"
   tactic-ran -> 645 }T
T{ s" Nat Nat → explicit: f True" s" ' f by-cases" tactic-ran -> 646 }T
\ An alternative not needed stops there (tal-logged throws): its block
\ never runs, as Lean's applyAltStx returns at unusedAlt; 645, not the
\ "no goals" (90) its steps would give (review of prover batch A, 6).
T{ s" Nat explicit: a 0 a 1 + = explicit: h False" s" ' h by-cases-with | refl => by-rfl by-rfl by-end"
   tactic-ran -> 645 }T
T{ s" Nat Nat → explicit: f Nat explicit: a Nat explicit: b a f b f = explicit: h True"
   s" ' h by-cases by-trivial" tactic-ran -> 644 }T
T{ s" Nat explicit: a True" s" a 1 + by-cases by-trivial by-trivial" tactic-ran -> 99 }T
\ Constructors that differ of a type whose ctorIdx the slice lacks
\ (Option.ctorIdx: Lean's "Missing", which Init never meets): a Meta
\ refusal, not supported yet (93).
T{ s" Nat explicit: a a Option.some Option.none = explicit: h False" s" ' h by-cases"
   tactic-ran -> 93 }T
: ran-code ( c-addr u c-addr' u' -- code ) tactic-ran lf-tac-forget ;
T{ s" Nat explicit: a True" s" 3 by-have: b a by-intro: c ' b by-cases by-trivial by-trivial"
   ran-code 0<> -> true }T
lf-tac-forget

\ ---- 2. by-cases-with and by-cases through text: each accepted.
T{ s-or s" ' h by-cases-with | inl hp => ' Or.inr ' hp $ by-exact | inr hq => ' Or.inl ' hq $ by-exact by-end"
   tactic-ran -> 0 }T
T{ s-or s" ' h by-cases by-right by-assumption by-left by-assumption" tactic-ran -> 0 }T
T{ s" Nat explicit: n n 0 = 0 n < ∨"
   s" n by-cases-with | zero => by-left by-rfl | succ m => by-right ' Nat.succ_pos ' m $ by-exact by-end"
   tactic-ran -> 0 }T
\ Eq (both sides free variables: the newer one substituted), Nat.le (an
\ index target, Eq and HEq equations), List.Mem (injection), an offset
\ equation and constructors that differ.
T{ s" Nat explicit: a Nat explicit: b a b = explicit: h b a =" s" ' h by-cases by-rfl" tactic-ran
   -> 0 }T
T{ s" Nat explicit: a Nat explicit: b b a = explicit: h b a =" s" ' h by-cases by-rfl" tactic-ran
   -> 0 }T
T{ s" Nat explicit: a Nat explicit: b a b ≤ explicit: h a b 1 + ≤"
   s" ' h by-cases-with | refl => ' Nat.le_succ ' a $ by-exact | step k => ' Nat.le.step ' Nat.le.step ' k $ $ by-exact by-end"
   tactic-ran -> 0 }T
T{ s" Nat explicit: x Nat explicit: y Nat List explicit: l x y l List.cons List.Mem explicit: h x y = x l List.Mem ∨"
   s" ' h by-cases-with | head as => by-left by-rfl | tail b h' => by-right ' h' by-exact by-end"
   tactic-ran -> 0 }T
T{ s" Nat explicit: a Nat explicit: b a 1 + b 1 + = explicit: h a b =" s" ' h by-cases by-rfl"
   tactic-ran -> 0 }T
T{ s" Nat explicit: a Nat explicit: b a 1 + b 3 + = explicit: h a b 2 + =" s" ' h by-cases by-rfl"
   tactic-ran -> 0 }T
T{ s" Nat explicit: a Nat explicit: b a 3 + b 1 + = explicit: h a 2 + b =" s" ' h by-cases by-rfl"
   tactic-ran -> 0 }T
T{ s" Nat explicit: a 0 a 1 + = explicit: h False" s" ' h by-cases" tactic-ran -> 0 }T
\ An alternative its equations close, not written: no error (Nat.le's
\ step for a ≤ 0).
T{ s" Nat explicit: a a 0 ≤ explicit: h a 0 =" s" ' h by-cases-with | refl => by-rfl by-end"
   tactic-ran -> 0 }T
T{ s" Nat explicit: a a 1 + 0 = explicit: h False" s" ' h by-cases" tactic-ran -> 0 }T
\ An equation of two equal terms (a defeq pair, skipped), and of two
\ constructor applications with no offset (Nat.succ written as such).
T{ s" Nat explicit: a a a = explicit: h True" s" ' h by-cases by-trivial" tactic-ran -> 0 }T
T{ s" Nat explicit: a Nat explicit: b a Nat.succ b Nat.succ = explicit: h a b ="
   s" ' h by-cases by-rfl" tactic-ran -> 0 }T

\ ---- 3. generalize at[ * ] (every hypothesis) and by-paren.
T{ s" Nat explicit: a a 32 = explicit: h 32 a ="
   s" 32 by-generalize: x at[ * ] ' Eq.symm ' h $ by-exact" tactic-ran -> 0 }T
T{ s" Prop explicit: p Prop explicit: q p explicit: hp q explicit: hq p q ∧"
   s" by-constructor by-paren ' hp by-exact ' hq by-exact by-end" tactic-ran -> 0 }T
T{ s" Prop explicit: p p explicit: hp p" s" by-paren by-end" tactic-ran -> 85 }T
lf-tac-forget

\ ---- 3b. induction .. generalizing[ ]: m taken and introduced again in
\ each case (by-induction-with, by-induction); the reader's refusals (no
\ induction before it or a list already, 650; _ among the names, 651;
\ none, 460; a value left, 86); a variable the target depends on (648),
\ one taken already, automatically or named before (649), an unknown
\ name (455).
: s-gen ( -- c-addr u ) s" Nat explicit: n Nat explicit: m m n = explicit: h n m =" ;
T{ s-gen s" n by-induction-with generalizing[ m ] | zero => ' Eq.symm ' h $ by-exact | succ k ih => ' Eq.symm ' h $ by-exact by-end"
   tactic-ran -> 0 }T
T{ s-gen s" n by-induction generalizing[ m ] by-case: zero => ' Eq.symm ' h $ by-exact by-end by-case: succ k ih => ' Eq.symm ' h $ by-exact by-end"
   tactic-ran -> 0 }T
T{ s-gen s" ' h by-exact generalizing[ m ]" tactic-ran -> 650 }T
T{ s-gen s" n by-cases generalizing[ m ]" tactic-ran -> 650 }T
T{ s-gen s" n by-induction generalizing[ m ] generalizing[ m ]" tactic-ran -> 650 }T
T{ s-gen s" n by-induction-with | zero => by-rfl generalizing[ m ] by-end" tactic-ran -> 650 }T
T{ s-gen s" n by-induction generalizing[ _ ]" tactic-ran -> 651 }T
T{ s-gen s" n by-induction generalizing[ ]" tactic-ran -> 460 }T
T{ s-gen s" n by-induction m generalizing[ m ]" tactic-ran -> 86 }T
T{ s" Type explicit: α α List explicit: l l l =" s" l by-induction generalizing[ α ]"
   tactic-ran -> 648 }T
T{ s-gen s" n by-induction generalizing[ h ]" tactic-ran -> 649 }T
T{ s-gen s" n by-induction generalizing[ m m ]" tactic-ran -> 649 }T
T{ s-gen s" n by-induction generalizing[ z ]" tactic-ran -> 455 }T
lf-tac-forget

\ ---- 4. The library on terms built here.
: nat ( -- t ) s" Nat" lf-mk-const0 ;
: nlit ( n -- e ) lf-meta-nat-lit lf-must ;
: head? ( d c-addr u -- flag ) lfa-intern swap lf-menv-name = ;
T{ 0 nlit lf-lit-to-ctor lf-meta-head-name drop s" Nat.zero" lfa-intern = -> true }T
T{ 3 nlit lf-lit-to-ctor lf-meta-head-name drop s" Nat.succ" lfa-intern = -> true }T
T{ nat lf-lit-to-ctor nat lf-eqv! -> true }T
T{ 2 nlit lf-ctor-app? -rot drop s" Nat.succ" head? -> true true }T
T{ nat lf-ctor-app? -> false }T
T{ 2 nlit lf-ctor-app'? -rot drop s" Nat.succ" head? -> true true }T
T{ 0 nlit lf-ctor-app'? -rot drop s" Nat.zero" head? -> true true }T
T{ nat lf-ctor-app'? -> false }T
T{ 5 nlit lf-match-ctor-app? swap s" Nat.succ" head? -> true true }T
T{ nat lf-match-ctor-app? -> false }T
T{ s" Nat.succ" lfa-intern lf-menv-find lf-must dup lf-ctor-cidx swap lf-ctor-fields -> 1 1 }T
\ No constructor application: a function that is no constructor, a
\ constructor not fully applied; through whnf: Nat.add 0 1 is one.
: add01 ( -- e ) s" Nat.add" lf-mk-const0 0 nlit lf-mk-app 1 nlit lf-mk-app ;
T{ s" Nat.add" lf-mk-const0 2 nlit lf-mk-app lf-ctor-app? -> false }T
T{ s" Nat.succ" lf-mk-const0 lf-ctor-app? -> false }T
T{ add01 lf-match-ctor-app? swap s" Nat.succ" head? -> true true }T
T{ add01 lf-ctor-app'? -rot drop s" Nat.succ" head? -> true true }T
\ A constant the environment lacks: no constructor application.
T{ s" Nat.notDeclared" lf-mk-const0 lf-ctor-app? -> false }T
\ litToCtor of Int values (Int.ofNat n; below 0 Int.negSucc (-n - 1); -0
\ Int.ofNat 0) and of a Fin value (Fin.mk n (v mod n) and Lean's proof).
: raw ( u -- e ) lf-nat-lit made ;
: int ( -- t ) s" Int" lf-mk-const0 ;
: ofn ( t u -- e ) >r s" OfNat.ofNat" 0 1 lf-mk-const swap lf-mk-app r> raw lf-mk-app int lf-mk-app ;
: neg ( e -- e' ) >r s" Neg.neg" 0 1 lf-mk-const int lf-mk-app int lf-mk-app r> lf-mk-app ;
: ctor-arg ( e -- name n )   \ litToCtor's head and its argument's value
  lf-lit-to-ctor dup lf-meta-head-name drop swap lf-term-second@ lf-nat-value? drop lf-lit-cell ;
T{ int 3 ofn ctor-arg swap s" Int.ofNat" lfa-intern = -> 3 true }T
T{ int 3 ofn neg ctor-arg swap s" Int.negSucc" lfa-intern = -> 2 true }T
T{ int 0 ofn neg ctor-arg swap s" Int.ofNat" lfa-intern = -> 0 true }T
: fin5 ( -- t ) s" Fin" lf-mk-const0 5 nlit lf-mk-app ;
: fin-arg ( e i -- n ) lf-meta-app-arg lf-nat-value? drop lf-lit-cell ;
: fin-ctor ( e -- name n v ) lf-lit-to-ctor dup lf-meta-head-name drop over 0 fin-arg rot 1 fin-arg ;
T{ fin5 7 ofn fin-ctor rot s" Fin.mk" lfa-intern = -> 5 2 true }T
T{ fin5 7 ofn lf-ctor-app? -rot drop s" Fin.mk" head? -> true true }T
lf-tac-forget

\ ---- 4b. The library on goals built here: injectionCore's refusals
\ (640, 641, and a non-homogeneous HEq) and its HEq start; unifyEq?'s
\ refusal (643), a defeq pair skipped, a cyclic equation (acyclic, not
\ ported: 99); mkNoConfusion's trivial case (fun P => P) and refusals;
\ generalizeTargetsEq's count check; heq_of_eq; induction on Nat.le
\ (two targets: not supported yet, 99).
: binder ( type c-addr u -- fvar )
  lfa-intern swap lf-lctx-local made tuck swap 0 lf-local-new made
  lf-mctx-view swap lf-view-push made lf-mctx-view! ;
: goal-of ( type -- goal ) 0 lf-mctx-view lf-goal-new made ;
: true-t ( -- t ) s" True" lf-mk-const0 ;
: succ ( e -- e' ) s" Nat.succ" lf-mk-const0 swap lf-mk-app ;
nat s" a" binder constant fa
nat s" b" binder constant fb
nat s" hn" binder constant fhn
fa fb lf-mk-eq s" hab" binder constant fhab
fa succ fb succ lf-mk-heq s" hs" binder constant fhs
fa true-t lf-mk-heq s" hx" binder constant fhx
fa succ fa succ lf-mk-eq s" hss" binder constant fhss
fa fa succ lf-mk-eq s" hc" binder constant fhc
: inj-in ( fvar -- goal' n true | false ) true-t goal-of swap lf-goal-injection-core ;
T{ fhn ' inj-in code1 fhab ' inj-in code1 fhx ' inj-in code1 -> 640 641 640 }T
T{ fhs inj-in rot drop -> 1 true }T
: ueq-in ( fvar -- goal' n true | false ) true-t goal-of swap lf-goal-unify-eq ;
T{ fhn ' ueq-in code1 -> 643 }T
T{ fhss ueq-in rot drop -> 0 true }T
T{ fhc ' ueq-in code1 -> thrown-unsupported }T
: nc-in ( h -- e ) true-t swap lf-mk-no-confusion ;
: zero ( -- t ) s" Nat.zero" lf-mk-const0 ;
T{ zero lf-mk-eq-refl nc-in lf-infer! lf-term-pi? -> true }T
T{ fhn ' nc-in code1 true-t lf-mk-eq-refl ' nc-in code1 fhab ' nc-in code1
   -> thrown-rejected thrown-rejected thrown-rejected }T
: gte-in ( fvar -- goal' ) true-t goal-of true-t rot 0 swap lf-run+ lf-goal-generalize-targets-eq ;
T{ fa ' gte-in code1 -> thrown-unsupported }T
T{ fhab lf-mk-heq-of-eq lf-infer! lf-heq-app? -> true }T
\ isOffset? of a + 0 is (a, 0): constructorApp'? gives none.
T{ fa 0 nlit lf-meta-nat-add lf-must lf-ctor-app'? -> false }T
\ getLocalHyps leaves out an implementation detail.
lf-local-hyps run-count constant hyps#
: detail-binder ( type c-addr u -- fvar )
  lfa-intern swap lf-lctx-local made tuck swap lf-local-impl-detail lf-local-new made
  lf-mctx-view swap lf-view-push made lf-mctx-view! ;
nat s" aux" detail-binder drop
T{ lf-local-hyps run-count -> hyps# }T
T{ s" Nat explicit: a Nat explicit: b a b ≤ explicit: h True" s" ' h by-induction by-trivial"
   tactic-ran -> 99 }T
lf-tac-forget

\ ---- 5. Resources: cases through text, every heap allocation refused
\ in turn: the answer or full.
: frames-anew ( -- )
  mug-frames sweep-slab-anew mue-frames sweep-slab-anew mij-frames sweep-slab-anew
  cnc-frames sweep-slab-anew mit-frames sweep-slab-anew mea-frames sweep-slab-anew
  mes-frames sweep-slab-anew tce-frames sweep-slab-anew lfa-brackets sweep-slab-anew ;
' frames-anew sweep-slabs-xt !
: p-cases ( x -- code outcome )
  drop s" Nat explicit: x Nat explicit: y Nat List explicit: l x y l List.cons List.Mem explicit: h x y = x l List.Mem ∨"
  s" ' h by-cases-with | head as => by-left by-rfl | tail b h' => by-right ' h' by-exact by-end"
  text-full ;
T{ 0 ' p-cases heap-sweep swept? -> true }T
lf-tac-forget
.( prover-a test.fs: all tests passed) cr
bye
