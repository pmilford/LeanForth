\ Unit tests of simp family slice 1 (plan row FE9): front/aux-lemma.fs
\ (Lean's mkAuxLemma, mkUniqueName and inferDefEqAttr), the origins and
\ erasure of simp/theorems.fs, the global mode of simp/preprocess.fs
\ (lf-simp-add-const), the items -' and '* of simp/args.fs, telescope.fs's
\ lf-forall-open and meta-tactic/goal.fs's lf-prop-hyps, over the simp
\ slice and its format-4.1 data, by the classes of
\ docs/development/TEST_COVERAGE_REVIEW.md:
\ 1. outcomes: helpers named THM._simp_1_k, one counter a theorem, a
\    file's or the library's name skipped, made once for the same key
\    (type, defeq flag, universe parameters) and again for another; the
\    counter kept when a failed alternative drops its helper; not
\    supported outside a theorem (99); preprocess's shapes (Iff, Not,
\    Bool, And, True) and Lean's 502, 503 and 506; erased rules, erase
\    of a missing rule (nothing), un-erase on add, the converse erased;
\    '* and -' h after it, -' h before it (99); a constant whose type is
\    no proposition unsupported;
\ 2. interfaces: lf-rfl-proof?'s answers, lf-defeq-tag? (a helper's, the
\    data's, a text theorem's unsupported), the origin words, a
\    helper's tag inferred strictly (n = n and id n = n tagged, as pinned
\    Lean's mkAuxLemma; n + 0 = n not supported yet, 93);
\    lf-forall-open through a Not, lf-meta-const-own, lf-prop-hyps
\    without an implementation detail, the export's order;
\ 3. resources: the helper cache, the tactic saves and the origins each
\    limited in turn, every heap allocation of a helper's run refused in
\    turn, a full name table and no room for a level: the answer or full.
\ The end-to-end runs against pinned Lean are check.py's. Nothing here
\ accepts a theorem: only the kernel's check does.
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
: made ( x outcome -- x ) ok? 0= abort" simp-5: not made" ;
: outcome-of ( i*x xt -- outcome ) catch dup if lf-meta-outcome then ;
: decl ( c-addr u -- d ) lfa-intern lf-menv-find made ;
\ The helpers handed to the kernel, counted; a name among the file's
\ declarations.
variable handed
: handed+ ( decl -- ) drop 1 handed +! ;
' handed+ is lf-front-aux-handed
: ran ( c-addr u c-addr' u' -- code ) 0 handed ! tactic-ran ;
: text-ran ( c-addr u -- code ) 0 handed ! lf-author-begin lf-author-text drop lf-author-code ;
: helper? ( c-addr u -- flag ) lfa-intern lfa-decl-find dup if nip then ;
: not-lt ( -- c-addr u ) s" Nat explicit: a Nat explicit: b a b < Not explicit: h b a ≤" ;
: aa ( -- c-addr u ) s" Nat explicit: a a a =" ;

\ ---- A probe tactic: probe-xt run inside the proof, the goal kept.
variable probe-xt  ' noop probe-xt !
: probe ( i -- ) drop probe-xt @ execute ;
tac-shape-plain lf-tactic: by-probe constant tac-k-probe
' probe tac-k-probe lf-tactic-action!
create got 12 cells allot
: got! ( d rfl i -- ) 2* cells got + 2! ;
: got@ ( i -- d rfl ) 2* cells got + 2@ ;
: az ( -- d ) s" Nat.add_zero" decl ;
\ A helper restating Nat.add_zero, proved by it, for the source src.
: helper ( src defeq -- d rfl )
  2>r az lf-menv-type s" Nat.add_zero" lf-mk-const0 2r> lf-aux-simp lf-aux-lemma ;

\ ---- 1. Outside a theorem's proof (a definition's): not supported yet.
T{ s" def u Nat explicit: a Nat explicit: b a b < Not explicit: h b a ≤ := by by-simp-only[ ' Nat.not_lt <- ] by-assumption end u"
   text-ran lf-tac-forget handed @ -> 99 0 }T

\ ---- 1. Names, the counter and the cache (AuxLemma.lean:43-79): the same
\ key once; defeq true another helper, its tag set; another source's
\ universe parameters another; the counter one a helper.
: p-cache ( -- )
  az false helper 0 got!  az false helper 1 got!  az true helper 2 got!
  s" congrArg" decl false helper 3 got! ;
' p-cache probe-xt !
T{ aa s" by-probe by-rfl" ran handed @ -> 0 3 }T
T{ 0 got@ 1 got@ d= 0 got@ nip 2 got@ nip 3 got@ nip -> true false true false }T
T{ 0 got@ drop 2 got@ drop = 0 got@ drop 3 got@ drop = 2 got@ drop 3 got@ drop =
   -> false false false }T
T{ s" t._simp_1_1" helper? s" t._simp_1_2" helper? s" t._simp_1_3" helper?
   s" t._simp_1_4" helper? -> true true true false }T
\ A helper's tag is its own (the cache's), the data's for a library
\ theorem; a text theorem's not supported.
: p-tags ( -- ) az true helper drop lf-defeq-tag? 0 0 got! ;
' p-tags probe-xt !
T{ aa s" by-probe by-rfl" ran 0 got@ drop -> 0 true }T
T{ s" Nat.not_lt" decl lf-defeq-tag? -> false }T
T{ s" t" decl ' lf-defeq-tag? outcome-of nip -> outcome-unsupported }T
s" t" decl constant d-t
d-t false lf-simp-decl-origin constant o-t   \ no data: a text origin, t's own
\ A file's t._simp_1_1 is taken (mkUniqueName's isConflict): skipped.
\ (The slice's helpers of Init are all private: no text theorem can be
\ named after their theorems, so a library name taken is not tested.)
: p-one ( -- ) az false helper 0 got! ;
' p-one probe-xt !
T{ s" theorem t._simp_1_1 Nat explicit: a a a = := by by-rfl end t._simp_1_1 theorem t Nat explicit: a a a = := by by-probe by-rfl end t"
   text-ran s" t._simp_1_2" helper? -> 0 true }T
\ The name table full when a helper is named: full, never another answer.
variable name-cap
: p-name-full ( -- )
  lf-name-capacity name-cap ! 999 aux aux-idx ! lf-name-count @ lf-name-capacity! drop
  lf-aux-simp ['] lf-aux-decl-name catch name-cap @ lf-name-capacity! drop throw drop ;
' p-name-full probe-xt !
T{ aa s" by-probe by-rfl" text-full nip -> outcome-full }T   lf-tac-forget

\ ---- 1. Rules through helpers (simp's ← and non-Eq rules): one helper,
\ two, the same rule twice once; a failed alternative's helper dropped,
\ the counter kept (_simp_1_2).
T{ not-lt s" by-simp-only[ ' Nat.not_lt <- ] by-assumption" ran handed @ s" t._simp_1_1" helper?
   -> 0 1 true }T
T{ s" Nat explicit: a Nat explicit: b Nat explicit: c b c = explicit: h a b + a c + ="
   s" by-simp-only[ ' Nat.add_left_cancel_iff ' Nat.add_left_cancel_iff ] by-assumption" ran
   handed @ -> 0 1 }T
: first-text ( -- c-addr u )
  s" by-first | by-simp-only[ ' Nat.not_lt <- ] by-done | by-simp-only[ ' Nat.not_lt <- ] by-assumption by-end" ;
T{ not-lt first-text ran handed @ s" t._simp_1_1" helper? s" t._simp_1_2" helper?
   -> 0 2 false true }T
\ The dropped helper's visible text is cut with it (review M2, r06): no
\ stale text naming a reused record.
: visible? ( c-addr u -- flag ) lfa-intern lf-menv-find? dup if nip then ;
T{ s" t._simp_1_1" visible? s" t._simp_1_2" visible? -> false true }T
\ The helpers' hand-over mode ends with the helper (review M2, r11): a
\ definition after a theorem that made one is still refused for an
\ unused universe parameter (75).
T{ s" theorem t1 Nat explicit: a Nat explicit: b a b < Not explicit: h b a ≤ := by by-simp-only[ ' Nat.not_lt <- ] by-assumption end t1 def d universe u Prop := True end d"
   text-ran lf-tac-forget -> 75 }T
\ The export writes a helper once, before its theorem (export.fs's
\ lfx-helpers; addDecl, AuxLemma.lean:64): of t1, its helper and t2 the
\ helper's record first.
variable helper-in  variable first-thm  variable thms
: num-after ( c-addr u k-addr k-u -- n )
  dup >r search 0= abort" simp-5: no key" r> /string 0 0 2swap >number 2drop d>s ;
: line-has? ( c-addr u k-addr k-u -- c-addr u flag ) 2over 2swap search nip nip ;
: helper-line ( c-addr u -- c-addr u )
  s\" \"str\":\"_simp_1_1\"" line-has? if 2dup s\" {\"in\":" num-after helper-in ! then ;
: thm-line ( c-addr u -- c-addr u )
  s\" {\"thm\":" line-has? 0= if exit then 1 thms +!
  first-thm @ 0< if 2dup s\" \"name\":" num-after first-thm ! then ;
: order-sink ( c-addr u -- outcome ) helper-line thm-line 2drop outcome-ok ;
: two-thms ( -- c-addr u )
  s" theorem t1 Nat explicit: a Nat explicit: b a b < Not explicit: h b a ≤ := by by-simp-only[ ' Nat.not_lt <- ] by-assumption end t1 theorem t2 Nat explicit: a a a = := by by-rfl end t2" ;
T{ two-thms text-ran -> 0 }T
T{ -1 helper-in ! -1 first-thm ! 0 thms ! ' order-sink lf-author-export-reached
   first-thm @ helper-in @ = thms @ -> outcome-ok true 3 }T
\ Preprocess's shapes from a library rule: a Not (eq_false), a Ne, an
\ Iff, a rule to True (eq_true); Lean's 503 and 502 for ← on them, 506
\ for a variable equal to itself.
T{ s" Nat explicit: a a a < explicit: h False" s" by-simp-only[ ' Nat.lt_irrefl ] at[ h ]" ran
   -> 0 }T
T{ s" Nat explicit: n n Nat.succ 0 = explicit: h False" s" by-simp-only[ ' Nat.succ_ne_zero ] at[ h ]"
   ran -> 0 }T
T{ s" Nat explicit: a a a ≤" s" by-simp-only[ ' Nat.le_refl ]" ran -> 0 }T
T{ s" Nat explicit: a a a < Not" s" by-simp-only[ ' Nat.lt_irrefl <- ]" ran lf-tac-forget -> 503 }T
T{ aa s" by-simp-only[ ' Nat.le_refl <- ]" ran lf-tac-forget -> 502 }T
T{ s" theorem r Nat explicit: n n n = := by by-rfl end r theorem t Nat explicit: a a a = := by by-simp-only[ ' r ] end t"
   text-ran lf-tac-forget -> 506 }T
\ checkBadRewrite runs in global mode only (review M2, r12): a
\ hypothesis a = a is no 506 (pinned Lean accepts simp only [h, k] with
\ h : a = a, k : a = b): h is a perm rule whose rewrite of a gives a,
\ passed over before acLt, so k rewrites and the goal closes (slice 4b).
T{ s" Nat explicit: a Nat explicit: b a a = explicit: h a b = explicit: k a b ="
   s" by-simp-only[ ' h ' k ]" ran lf-tac-forget -> 0 }T
\ <- on a rule with Lean's defeq tag: its helper tagged, defeq := inv and
\ the source's tag (SimpTheorems.lean:467-469; review M2, r01).
T{ s" Nat explicit: a Nat explicit: b a b Nat.succ + 7 = explicit: h a b + Nat.succ 7 ="
   s" by-simp-only[ ' Nat.add_succ <- ] ' h by-exact" ran s" t._simp_1_1" decl lf-defeq-tag?
   -> 0 true }T
\ Bool hypotheses: ¬ b = true and ¬ b = false (Bool.of_not_eq_true,
\ Bool.of_not_eq_false); an And's two parts.
T{ s" Bool explicit: b b Bool.true = Not explicit: h b Bool.false =" s" by-simp-only[ ' h ]" ran
   -> 0 }T
\ (The slice lacks Bool.of_not_eq_false: its proof names an unknown
\ constant, 93; Init has it.)
T{ s" Bool explicit: b b Bool.false = Not explicit: h b Bool.true =" s" by-simp-only[ ' h ]" ran
   lf-tac-forget -> 93 }T
T{ s" Prop explicit: p Prop explicit: q p q ∧ explicit: h q" s" by-simp-only[ ' h ]" ran -> 0 }T

\ ---- 2. lf-rfl-proof? (isRflProofCore): Eq.refl, rfl, Eq.symm of one;
\ a free variable, a type no Eq, a pi with no lambda: false.
lf-tac-forget
s" Nat" lf-mk-const0 constant nat
: binder-as ( type c-addr u flags -- fvar )
  >r lfa-intern swap lf-lctx-local made tuck swap r> lf-local-new made
  lf-mctx-view swap lf-view-push made lf-mctx-view! ;
: binder ( type c-addr u -- fvar ) 0 binder-as ;
nat s" x" binder constant x0
: x=x ( -- e ) x0 x0 lf-mk-eq ;
: refl ( e -- e' ) s" Eq.refl" rot 1 lf-mk-app-m ;
T{ x=x x0 refl lf-rfl-proof? -> true }T
T{ x=x s" rfl" lf-mk-const0 nat lf-mk-app x0 lf-mk-app lf-rfl-proof? -> true }T
T{ x=x s" Eq.symm" x0 refl 1 lf-mk-app-m lf-rfl-proof? -> true }T
T{ x=x x=x s" hx" binder lf-rfl-proof? -> false }T
T{ s" True" lf-mk-const0 x0 refl lf-rfl-proof? -> false }T
T{ az lf-menv-type s" Nat.add_zero" lf-mk-const0 lf-rfl-proof? -> false }T
T{ x=x s" Nat.add_zero" lf-mk-const0 x0 lf-mk-app lf-rfl-proof? -> s" Nat.add_zero" decl lf-defeq-tag? }T

\ ---- 2. inferDefEqAttr's strict tag of a helper proved by Eq.refl, as
\ pinned Lean's mkAuxLemma (inferRfl) gives it: ∀ n, n = n and ∀ n,
\ id n = n tagged (id is implicit_reducible, Prelude.lean:131). Lean
\ tags ∀ n, n + 0 = n too: the comparison at implicit transparency
\ unfolds n + 0 by isDefEqProjInst (defeq.fs, simp batch 5 B), one
\ helper made, tagged.
create n-cell 0 ,
: n-of ( fvar -- ) n-cell ! ;
: n@ ( -- fvar ) n-cell @ ;
: lhs ( type -- e ) ['] n-of lf-forall-open lf-eq? drop rot drop drop ;
: lam-n ( e -- e' ) n-cell 1 lf-mk-lambda-fvars ;
: all-n ( e -- e' ) n-cell 1 lf-mk-forall-fvars ;
: rfl-helper ( type value -- rfl ) az false lf-aux-simp lf-aux-lemma nip ;
: n=n-helper ( lhs -- rfl ) n@ lf-mk-eq all-n n@ refl lam-n rfl-helper ;
: p-strict-in ( -- )
  az lf-menv-type lhs drop n@ n=n-helper 0 0 got!
  s" id" n@ 1 lf-mk-app-m n=n-helper 0 1 got! ;
: p-strict ( -- ) ['] p-strict-in lf-with-new-locals ;
' p-strict probe-xt !
T{ aa s" by-probe by-rfl" ran handed @ -> 0 2 }T
T{ 0 got@ drop 1 got@ drop -> true true }T
: p-add0-in ( -- ) az lf-menv-type dup lhs refl lam-n rfl-helper 0 2 got! ;
: p-add0 ( -- ) ['] p-add0-in lf-with-new-locals ;
' p-add0 probe-xt !
T{ aa s" by-probe by-rfl" ran handed @ 2 got@ drop -> 0 1 true }T
\ ∀ n, n % 0 = n is not tagged: pinned Lean's strict check (withImplicit
\ isDefEq, DefEqAttrib.lean:169) answers false for Nat.mod_zero (probe of
\ 2026-12-10); the helper made.
: p-rfl-in ( c-addr u -- ) decl lf-menv-type dup lhs refl lam-n rfl-helper 0 3 got! ;
: p-mod0 ( -- ) s" Nat.mod_zero" ['] p-rfl-in lf-with-new-locals ;
' p-mod0 probe-xt !
T{ aa s" by-probe by-rfl" ran handed @ 3 got@ drop -> 0 1 false }T
\ ∀ n, n * 0 = 0 is tagged (review of simp batch 5, B2, which read pinned
\ Lean's answer as false): Lean tags Nat.mul_zero and a theorem
\ n * 0 = 0 := rfl defeq, and its strict check answers true (probe of
\ 2026-12-10, defeqAttr.hasTag and DefEqAttrib.lean:169's withImplicit
\ isDefEq). The step, as Lean's trace shows it: n * 0 =?= 0 fails on its
\ heads, then isDefEqProjInst (ExprDefEq.lean:2356) unfolds HMul.hMul's
\ instance to Mul.mul n 0 and Nat.mul n 0, an instance-reducible
\ definition whose smart unfolding gives 0. Lean answers false at
\ reducible transparency, true at instances, implicit and default.
: p-mul0 ( -- ) s" Nat.mul_zero" ['] p-rfl-in lf-with-new-locals ;
' p-mul0 probe-xt !
T{ aa s" by-probe by-rfl" ran handed @ 3 got@ drop -> 0 1 true }T
: mul0-sides ( -- lhs rhs )
  s" Nat.mul_zero" decl lf-menv-type ['] n-of lf-forall-open lf-eq? drop rot drop ;
: mul0-at ( mode i -- ) >r >r mul0-sides ['] lf-defeq! r> lf-meta-at 0 r> got! ;
: p-mul0-modes-in ( -- )
  lf-tr-reducible 0 mul0-at  lf-tr-instances 1 mul0-at
  lf-tr-implicit 2 mul0-at  lf-tr-default 3 mul0-at ;
: p-mul0-modes ( -- ) ['] p-mul0-modes-in lf-with-new-locals ;
' p-mul0-modes probe-xt !
T{ aa s" by-probe by-rfl" ran 0 got@ drop 1 got@ drop 2 got@ drop 3 got@ drop
   -> 0 false true true true }T
\ A strict check that cannot finish (one step of fuel) stops the run
\ before the helper is made (91, fuel spent): none handed.
: p-starved-in ( -- )
  s" Nat.mul_zero" decl lf-menv-type dup lhs refl lam-n 1 lf-defeq-fuel! rfl-helper drop ;
: p-starved ( -- ) ['] p-starved-in lf-with-new-locals ;
' p-starved probe-xt !
T{ aa s" by-probe by-rfl" ran handed @ 0 lf-defeq-fuel! -> 91 0 }T

\ ---- 2. lf-forall-open through a Not (a pi once reduced): one local,
\ the body False.
variable opened
: opened+ ( fvar -- ) drop 1 opened +! ;
: open-not ( -- body ) 0 opened ! s" True" lf-mk-const0 lf-mk-not ['] opened+ lf-forall-open ;
T{ ' open-not lf-with-new-locals lf-meta-false? opened @ -> true 1 }T

\ ---- 2. lf-prop-hyps ('* 's hypotheses): a proposition's local, not an
\ implementation detail's (an auxDecl).
: true-t ( -- e ) s" True" lf-mk-const0 ;
lf-prop-hyps run-count constant hyps0
true-t s" hp" binder drop  true-t s" hd" lf-local-aux-decl binder-as drop
T{ lf-prop-hyps run-count hyps0 - -> 1 }T
lf-tac-forget

\ ---- 2. lf-meta-const-own: Eq.refl at its own universe u, its type the
\ declaration's; with no room for a level, full (a room sweep).
s" Eq.refl" decl constant d-refl
T{ d-refl lf-meta-const-own made lf-infer! d-refl lf-menv-type lf-meta-eqv -> true outcome-ok }T
: p-own ( d -- x outcome ) lf-meta-const-own ;
' lf-levels sweep-store-xt !
T{ d-refl ' p-own room-sweep swept? -> true }T
' lf-terms sweep-store-xt !

\ ---- 2. Preprocess's Bool rules: Bool.of_not_eq_true's right side
\ false, Bool.of_not_eq_false's true.
T{ 1 spp-bool-rhs s" Bool.false" lf-meta-const-named? 2 spp-bool-rhs s" Bool.true" lf-meta-const-named?
   -> true true }T

\ ---- 1. lf-simp-add-const of a constant whose type is no proposition
\ (Nat.succ : Nat -> Nat): unsupported (Lean's "Expected a proposition"
\ is not ported). simp [d]'s item unfolds such a d (simp/args.fs), so
\ the word is called directly.
: add-succ ( -- ) s" Nat.succ" decl true false lf-simp-add-const ;
T{ lf-simp-set-new ' add-succ outcome-of -> outcome-unsupported }T

\ ---- 1. A helper's binder kinds (converter batch 1d): a constant's stored
\ type may hold another declaration's kinds (lean4export's one node for
\ types equal up to kinds), where the data's binder_kinds record has
\ Lean's. Nat.le_of_sub_le_sub_right's record says 1 1 1 0 0 and its
\ stored type 1 0 0 0 0: they differ, and a helper made from it is not
\ supported yet; Eq.refl has no record, so its own type agrees, and read
\ against the record its second binder differs.
s" Nat.le_of_sub_le_sub_right" decl constant d-bk
: kinds-of ( t d -- flag ) spp spp-source ! spp-kinds-differ? ;
T{ d-bk lf-menv-type d-bk kinds-of d-refl lf-menv-type d-refl kinds-of -> true false }T
T{ d-refl lf-menv-type d-bk kinds-of -> true }T
: help-bk ( -- ) d-bk spp spp-source ! 0 d-bk lf-menv-type spp-helped ;
T{ ' help-bk outcome-of -> outcome-unsupported }T

\ ---- 1. Lemmas hidden from the default set (simp/hidden.fs, check
\ --simp-hide; converter batch 1d): a file of names, a private one's
\ number part among them, each a data declaration; a name the data lacks,
\ an empty line, an empty part, a file that is not there: not ok, and lf-simp-hidden#
\ counts what was read before; a default-set lemma hidden is passed over
\ (rewrite.fs's sr-hidden?), any other is not.
: hide ( c-addr u -- outcome ) lf-simp-hidden-clear lf-simp-hide-file ;
: data-decl ( c-addr u -- d ) decl lf-menv-elab 0= abort" data-decl" ;
T{ s" tests/front/tactics/simp-5/hide.txt" hide lf-simp-hidden# -> outcome-ok 3 }T
T{ s" imp_self" data-decl lf-simp-hidden? s" Nat.le_of_sub_le_sub_right" data-decl lf-simp-hidden?
   s" implies_true" data-decl lf-simp-hidden? -> true true false }T
: lemma-of ( d -- i ) simp-lemma-count 0 ?do i simp-lemma-origin over = if drop i unloop exit then loop
  true abort" lemma-of" ;
: thm-of ( c-addr u -- t ) data-decl lemma-of lf-simp-data-entry lf-must ;
T{ false s" imp_self" thm-of sr-skip? false s" implies_true" thm-of sr-skip? -> true false }T
T{ s" tests/front/tactics/simp-5/hide-unknown.txt" hide lf-simp-hidden# -> outcome-invalid 1 }T
T{ s" tests/front/tactics/simp-5/hide-empty-line.txt" hide lf-simp-hidden# -> outcome-invalid 1 }T
\ A name with an empty part (Nat. is not Nat; review of batches 1d-1e, L3).
T{ s" tests/front/tactics/simp-5/hide-empty-part.txt" hide lf-simp-hidden# -> outcome-invalid 1 }T
T{ s" tests/front/tactics/simp-5/no-such-file.txt" hide ok? lf-simp-hidden# -> false 0 }T
T{ lf-simp-hidden-clear lf-simp-hidden# s" imp_self" data-decl lf-simp-hidden? -> 0 false }T
\ Every heap allocation of a read refused in turn (the reader's buffer,
\ the memo's table and entries): full, or the same answer.
: hide-run ( x -- x outcome ) drop 0 s" tests/front/tactics/simp-5/hide.txt" lf-simp-hide-file ;
: hidden-anew ( -- ) sh-set memo-free ;
' hidden-anew sweep-slabs-xt !
T{ 0 ' hide-run heap-sweep swept? -> true }T
\ A line past the reader's first buffer (hide-long.txt, 300 bytes): its
\ growth refused is full; unrefused, the name is unknown (invalid).
: hide-long-run ( x -- x outcome ) drop 0 s" tests/front/tactics/simp-5/hide-long.txt" lf-simp-hide-file ;
T{ 0 hide-long-run nip -> outcome-invalid }T
T{ 0 ' hide-long-run heap-sweep swept? -> true }T
' noop sweep-slabs-xt !  lf-simp-hidden-clear

\ ---- 2. Origins and erasure in an empty set (SimpTheorems.lean:599-690).
lf-simp-set-new
az false lf-simp-decl-origin constant o-az
az true lf-simp-decl-origin constant o-az'
T{ o-az lf-simp-lemma? o-az lf-simp-erased? o-az o-az' = -> false false false }T
T{ az true lf-simp-add-decl o-az lf-simp-lemma? -> true }T
T{ o-az lf-simp-erase o-az lf-simp-lemma? o-az lf-simp-erased? -> false true }T
T{ o-az lf-simp-unerase o-az lf-simp-erased? -> false }T
\ A missing rule: nothing changes (Lean's warning only).
T{ o-az' lf-simp-erase o-az' lf-simp-erased? o-az' lf-simp-lemma? -> false false }T
\ The converse in the set: erasing the rule erases it.
T{ lf-simp-set-new az true o-az' lf-simp-add-decl-as o-az lf-simp-erase o-az' lf-simp-erased?
   o-az lf-simp-erased? -> true false }T
\ eraseFwdIfBwd: adding the converse erases the rule.
T{ lf-simp-set-new az true lf-simp-add-decl az true o-az' lf-simp-add-decl-as
   o-az lf-simp-lemma? o-az lf-simp-erased? o-az' lf-simp-lemma? -> false true true }T
\ Each .stx origin its own; a .fvar origin no declaration's.
T{ lf-simp-stx-origin lf-simp-stx-origin = -> false }T
T{ x0 lf-simp-fvar-origin dup lf-simp-erase lf-simp-erased? -> false }T
\ A text theorem's origin (no data): no rule of the set, nothing erased.
T{ o-t so-kind o-t so-key d-t = o-t lf-simp-erase o-t lf-simp-erased?
   -> so-k-text true false }T
\ The one encoding (simp-set-data.fs, review M4): key, kind and inv back.
T{ 12345 so-k-stx true lf-simp-origin dup so-key over so-kind rot so-inv?
   -> 12345 so-k-stx true }T
T{ 7 so-k-data false lf-simp-origin dup 0< swap so-decl? 7 so-k-fvar true lf-simp-origin so-decl?
   -> false true false }T
\ The kind's three bits (so-k-unfold, 5, back whole), a text origin a
\ declaration's (toUnfold keys it), a .stx origin none, a left-out
\ lemma's origin not data declaration 0's, and the converse inv flipped
\ (re-check L-b, L-d).
T{ 9 so-k-unfold false lf-simp-origin dup so-kind swap so-key -> so-k-unfold 9 }T
T{ o-t so-decl-kind? lf-simp-stx-origin so-decl-kind? -> true false }T
T{ -1 sth-v-origin 0 so-k-data false lf-simp-origin = -> false }T
T{ o-az so-converse o-az' = o-az' so-converse o-az = -> true true }T

\ ---- 1. -' and '* (elabSimpArgs, Elab/Tactic/Simp.lean:411-471): '*
\ adds the propositions, -' h after it drops h; -' h before '* not
\ supported (99), -' NAME <- not supported (99); erased then given again.
: pq ( -- c-addr u ) s" Prop explicit: p Prop explicit: q p explicit: hp q explicit: hq p" ;
T{ pq s" by-simp-only[ '* ]" ran -> 0 }T
T{ pq s" by-simp-only[ '* -' hq ]" ran -> 0 }T
T{ pq s" by-simp-only[ -' hq '* ]" ran lf-tac-forget -> 99 }T
\ simp at h without h's own rule (eraseTheorem, Main.lean:886): '* 's
\ rule of h is not used on h (else h is True ∧ True, 96), hq's is; with
\ h alone, no progress (500).
T{ s" Prop explicit: p Prop explicit: q q explicit: hq p q ∧ explicit: h p True ∧"
   s" by-simp-only[ '* ] at[ h ] ' h by-exact" ran -> 0 }T
T{ s" Nat explicit: a Nat explicit: b a b = explicit: h a b =" s" by-simp-only[ '* ] at[ h ]"
   ran lf-tac-forget -> 500 }T
\ h's rule back after h's simp (re-check R2): the target closed by it;
\ h2 rewritten with h1's rule.
T{ s" Prop explicit: p p explicit: h p" s" by-simp-only[ '* ] at[ h |- ]" ran -> 0 }T
T{ s" Prop explicit: p Prop explicit: q Prop explicit: r p q ∧ explicit: h1 q r ∧ explicit: h2 True r ∧"
   s" by-simp-only[ '* ] at[ h1 h2 ] ' h2 by-exact" ran -> 0 }T
\ A hypothesis a tactic made: -' h after '* drops it, so nothing is left
\ to rewrite p (Lean's "no progress"); an item no name: 99.
T{ s" Prop explicit: p p p →" s" by-intro: h by-simp-only[ '* -' h ]" ran lf-tac-forget
   -> 500 }T
: p-erase-num ( -- ) syn-k-num 0 syn-new drop sar-erase-node ;
' p-erase-num probe-xt !
T{ aa s" by-probe by-rfl" ran lf-tac-forget -> 99 }T
T{ not-lt s" by-simp-only[ -' Nat.not_lt <- ] by-assumption" ran lf-tac-forget -> 99 }T
T{ s" Nat explicit: a Nat explicit: b a b = explicit: h a 0 + b ="
   s" by-simp-only[ -' Nat.add_zero ' Nat.add_zero ] ' h by-exact" ran -> 0 }T
\ Given, erased and given again: un-erased (review M2, r03).
T{ s" Nat explicit: a Nat explicit: b a b = explicit: h a 0 + b ="
   s" by-simp-only[ ' Nat.add_zero -' Nat.add_zero ' Nat.add_zero ] ' h by-exact" ran -> 0 }T
\ A forward rule after its converse erases the converse too
\ (eraseFwdIfBwd, SimpTheorems.lean:634; review M2, r08).
T{ not-lt s" by-simp-only[ ' Nat.not_lt <- ' Nat.not_lt ] at[ h ] by-assumption" ran -> 0 }T
T{ not-lt s" by-simp-only[ ' Nat.not_lt <- -' Nat.not_lt ] by-assumption" ran lf-tac-forget
   -> 500 }T
T{ s" Nat explicit: a Nat explicit: b a 0 + b = explicit: h a 0 + b ="
   s" by-simp[ -' Nat.add_zero ' h ]" ran -> 0 }T

\ ---- 3. The helper cache, the saves and the origins each limited in
\ turn, and every heap allocation of a helper's run refused in turn (the
\ slabs given back first): the answer or full.
: p-aux ( x -- code outcome ) drop aa s" by-probe by-rfl" text-full ;
' p-cache probe-xt !
' aux-cache sweep-slab-xt !   T{ 0 ' p-aux slab-sweep swept? -> true }T   lf-tac-forget
: p-first ( x -- code outcome ) drop not-lt first-text text-full ;
' aux-saves sweep-slab-xt !   T{ 0 ' p-first slab-sweep swept? -> true }T   lf-tac-forget
: p-star ( x -- code outcome ) drop pq s" by-simp-only[ '* -' hq ]" text-full ;
\ The origins' memo given back before each pass, so that its table's and
\ entries' allocations are refused in turn.
: origins-anew ( -- ) simp-origins memo-free ;
' origins-anew sweep-slabs-xt !
T{ 0 ' p-star heap-sweep swept? -> true }T   lf-tac-forget
\ With a location: the flags put back after h's simp refused in turn too
\ (memo! may allocate for a key it holds; re-check L-e).
: p-star-at ( x -- code outcome )
  drop s" Prop explicit: p Prop explicit: q q explicit: hq p q ∧ explicit: h p True ∧"
  s" by-simp-only[ '* ] at[ h ] ' h by-exact" text-full ;
T{ 0 ' p-star-at heap-sweep swept? -> true }T   lf-tac-forget
: aux-anew ( -- ) aux-cache sweep-slab-anew origins-anew ;
' aux-anew sweep-slabs-xt !
T{ 0 ' p-first heap-sweep swept? -> true }T   lf-tac-forget
' noop sweep-slabs-xt !
\ The saves' cuts (review L1): a count above the store's or the texts'
\ cuts nothing; one below the store's base (0) stops there, as does a
\ cut of the texts to none.
T{ lfa-decl-count dup 1+ lfa-decls-cut lfa-decl-count = -> true }T
T{ lf-menv-texts# dup 1+ lf-menv-texts-cut lf-menv-texts# = -> true }T
T{ -1 lfa-decls-cut lfa-decl-count 0 lf-menv-texts-cut lf-menv-texts# -> 0 0 }T
.( simp-5 test.fs: all tests passed) cr
bye
