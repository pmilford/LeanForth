\ Unit tests of simp_all (simp family slice 4b, plan row 9.4.8z19):
\ src/front/simp/simp-all.fs's lf-goal-simp-all (Lean's SimpAll.main),
\ src/front/tactics/simp-all.fs's three spellings, and the words the
\ slice added elsewhere: meta-must.fs's lf-with-cut, simp/goal.fs's
\ lf-apply-simp-result, simp/theorems.fs's lf-simp-other-origin, simp/
\ main.fs's contextual refusals (lf-with-simp-contextual) and simp/
\ args.fs's simp_all items (-' h without '*, '* refused). Classes
\ (docs/development/TEST_COVERAGE_REVIEW.md): 1 outcomes (closed, a new
\ goal, no progress 509, unsolved, 515, not supported 99), 2 malformed
\ input (an assigned goal), 3 stack effects, 4 whole runs through the
\ text, 5 resources (slab and heap sweeps), 6 state (simp's set emptied,
\ the entries and frames given back, the hypotheses' order), 7
\ regression pins. The runs against pinned Lean are check.py's. Nothing
\ here accepts a theorem: only the kernel's check does.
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
: made ( x outcome -- x ) ok? 0= abort" simp-all test: not made" ;
: nat ( -- t ) s" Nat" lf-mk-const0 ;
: c0 ( c-addr u -- e ) lf-mk-const0 ;
: decl ( c-addr u -- d ) lfa-intern lf-menv-find made ;
: binder ( type c-addr u -- fvar )
  lfa-intern swap lf-lctx-local made tuck swap 0 lf-local-new made
  lf-mctx-view swap lf-view-push made lf-mctx-view! ;
: goal ( type -- g ) 0 lf-mctx-view lf-goal-new made ;
: eqv? ( a b -- flag ) lf-meta-eqv made ;
: head? ( e c-addr u -- flag ) rot lf-meta-head -rot lf-meta-const-named? ;
: thrown ( x xt -- outcome ) catch ?dup if nip lf-meta-outcome else drop outcome-ok then ;
: code-of ( x xt -- code ) catch dup if nip then ;
: only-rule ( c-addr u -- ) lf-simp-only-set decl true lf-simp-add-decl ;
: simp-all-goal ( g -- g' | 0 ) lf-goal-simp-all ;
: drained? ( -- flag ) sal-entries slab-count sal-frames slab-count or 0= ;

nat s" a" binder constant a0   nat s" b" binder constant b0
0 lf-term-symbolic-sort lf-made! constant prop0
prop0 s" p" binder constant p0   prop0 s" q" binder constant q0
lf-mctx-view constant view0   \ a b p q: no hypothesis
: anew ( -- ) view0 lf-mctx-view! ;
create a-cell a0 ,
: a+0 ( -- e ) s" Nat.add_zero" decl lf-menv-type a-cell 1
  lf-meta-instantiate-forall made lf-eq? drop rot drop drop ;
: false0 ( -- e ) s" False" c0 ;

\ ---- 1, 6. lf-goal-simp-all: h : a = b closes a = b (of_eq_true); hp : p
\ with the target q: no progress, 509, the goal left open; the entries
\ and frames given back either way.
anew  a0 b0 lf-mk-eq s" h" binder drop
lf-simp-only-set
a0 b0 lf-mk-eq goal constant g1
T{ g1 simp-all-goal g1 lf-instantiate! s" of_eq_true" head? drained? -> 0 true true }T
anew  p0 s" hp" binder drop
lf-simp-only-set
q0 goal constant g2
T{ g2 ' simp-all-goal code-of 0<> lf-author-code g2 lf-goal-assigned? drained? -> true 509 false true }T
lf-tac-forget
\ 2. An assigned goal: checkNotAssigned's refusal (invalid).
T{ g1 ' simp-all-goal thrown drained? -> outcome-invalid true }T

\ ---- 1, 6. A new goal, the hypotheses' order (#2334): h1 : a + 0 = b
\ becomes a = b, h2 : q stays; from the first changed entry on each is
\ asserted again, in order, and the old ones cleared: a b p q h1' h2'.
\ A hypothesis that becomes True is cleared; one that is False closes
\ the goal by False.elim.
: nth-type ( g i -- T ) swap lf-goal-view swap lf-view-fvar lf-fvar-type ;
anew  a+0 b0 lf-mk-eq s" h1" binder drop  q0 s" h2" binder drop
s" Nat.add_zero" only-rule
p0 goal constant g3
g3 simp-all-goal constant g3'
T{ g3' g3 = g3 lf-goal-assigned? g3' lf-goal-view lf-view-count -> false true 6 }T
T{ g3' 4 nth-type a0 b0 lf-mk-eq eqv? g3' 5 nth-type q0 eqv? -> true true }T
anew  a+0 a0 lf-mk-eq s" h" binder drop
s" Nat.add_zero" only-rule
T{ p0 goal simp-all-goal lf-goal-view lf-view-count -> 4 }T
anew  false0 s" hf" binder drop
lf-simp-only-set
p0 goal constant g5
T{ g5 simp-all-goal g5 lf-instantiate! s" False.elim" head? -> 0 true }T

\ ---- 5. The rounds' bound (sal-rounds-max; Lean's loop has none but
\ maxHeartbeats): h1 : a + 0 = b with the target p takes two rounds (h1
\ changes, then nothing): with two allowed a new goal (a b p q h1'), with
\ one not supported (99), the entries and frames given back.
anew  a+0 b0 lf-mk-eq s" h1" binder drop
: rounds ( n -- g' | 0 ) s" Nat.add_zero" only-rule p0 goal swap lf-goal-simp-all-rounds ;
T{ 2 rounds lf-goal-view lf-view-count 1 ' rounds thrown drained? -> 5 outcome-unsupported true }T
T{ sal-rounds-max 1000 = -> true }T

\ ---- 1, 3. lf-apply-simp-result (applySimpResult, Main.lean:807-822):
\ T' False closes the goal by False.elim, of Eq.mp's proof or of the
\ value itself (false); else the new value and T' (true): val when T' is
\ T and there is no proof, @id T' val when it is not, Eq.mp T T' h val
\ with a proof.
anew  q0 s" hq" binder constant hq   q0 p0 lf-mk-eq s" hqp" binder constant hqp
false0 s" hf" binder constant hf   q0 false0 lf-mk-eq s" hqf" binder constant hqf
T{ p0 goal hq q0 q0 lf-simp-none lf-apply-simp-result -> hq q0 true }T
T{ p0 goal hq q0 p0 lf-simp-none lf-apply-simp-result rot s" id" head? -rot -> true p0 true }T
T{ p0 goal hq q0 p0 hqp lf-apply-simp-result rot s" Eq.mp" head? -rot -> true p0 true }T
p0 goal constant gf1
T{ gf1 hf false0 dup lf-simp-none lf-apply-simp-result gf1 lf-instantiate! lf-term-second@
   -> false hf }T
p0 goal constant gf2
T{ gf2 hq q0 false0 hqf lf-apply-simp-result gf2 lf-instantiate! dup s" False.elim" head?
   swap lf-term-second@ s" Eq.mp" head? -> false true true }T

\ ---- 3, 6. meta-must.fs's lf-with-cut: xt's stack effect passed on,
\ the slab cut back to its count before however xt ends.
: claim2 ( -- ) 2 sal-entries slab-claim lf-must drop ;
: add-claim ( a b -- c ) claim2 + ;
: claim-throw ( -- ) claim2 -77 throw ;
1 sal-entries slab-claim lf-must drop
T{ 2 3 sal-entries ' add-claim lf-with-cut sal-entries slab-count -> 5 1 }T
T{ sal-entries ' claim-throw ' lf-with-cut catch nip nip sal-entries slab-count -> -77 1 }T
0 sal-entries slab-cut

\ ---- 1, 7. lf-simp-other-origin: Origin.other, a new number each call
\ (one counter with .stx's), not erased when made.
T{ lf-simp-other-origin dup so-kind swap lf-simp-erased? -> so-k-other false }T
T{ lf-simp-stx-origin so-key lf-simp-other-origin so-key swap - -> 1 }T

\ ---- 1, 6. Contextual (simp_all's ConfigCtx.contextual): off outside, on
\ inside lf-with-simp-contextual and off again however it ends; a binder
\ whose domain is a proposition and an arrow between two propositions
\ refused there only (withNewLemmas, implies_congr_ctx: not ported).
T{ lf-simp-contextual? ' lf-simp-contextual? lf-with-simp-contextual lf-simp-contextual?
   -> false true false }T
: ctx-throw ( -- ) -78 throw ;
T{ ' ctx-throw ' lf-with-simp-contextual catch nip lf-simp-contextual? -> -78 false }T
: ctx ( x xt -- flag ) lf-with-simp-contextual ;
T{ p0 ' sm-proof-binder? ctx  nat ' sm-proof-binder? ctx  p0 sm-proof-binder?
   -> true false false }T
p0 q0 lf-term-pi lf-made! constant p->q   nat p0 lf-term-pi lf-made! constant n->p
p0 nat lf-term-pi lf-made! constant p->n
T{ p->q ' sm-ctx-arrow? ctx  n->p ' sm-ctx-arrow? ctx  p->n ' sm-ctx-arrow? ctx
   p->q sm-ctx-arrow? -> true false false false }T
\ simpLambda's binder (sm-bind) under contextual: fun h : p => a + 0, a
\ lambda over a proof, refused (99); without contextual its body is
\ simplified: fun h : p => a.
anew  p0 s" hl" binder  create hl-cell ,
: fun-hl ( e -- lam ) hl-cell 1 lf-mk-lambda-fvars ;
a+0 fun-hl constant fun-p
: simp-fun ( e -- e' ) s" Nat.add_zero" only-rule lf-simp-max-steps lf-simp drop ;
: ctx-simp-fun ( e -- e' ) ['] simp-fun lf-with-simp-contextual ;
T{ fun-p ' ctx-simp-fun thrown lf-simp-contextual? -> outcome-unsupported false }T
T{ fun-p simp-fun a0 fun-hl eqv? -> true }T
lf-simp-set-new

\ ---- 5. lf-goal-simp-all at h : a = b: its frames and its entries
\ (sal-frames, sal-entries) limited in turn, and every heap allocation
\ refused in turn (the slabs made anew first): 0 (closed), or full.
\ (Before the text runs, whose lf-tac-forget forgets the locals above.)
anew  a0 b0 lf-mk-eq s" hs" binder drop
: all-h ( -- x ) lf-simp-only-set a0 b0 lf-mk-eq goal simp-all-goal ;
: p-sa ( x -- x' outcome )
  drop ['] all-h catch ?dup if lf-meta-outcome 0 swap else outcome-ok then ;
: sa-anew ( -- )
  sal-frames sweep-slab-anew sal-entries sweep-slab-anew
  sr-frames sweep-slab-anew sr-cands sweep-slab-anew sr-xs sweep-slab-anew
  simp-thms sweep-slab-anew sweep-view-anew ;
' sal-frames sweep-slab-xt !   T{ 0 ' p-sa slab-sweep swept? -> true }T
' sal-entries sweep-slab-xt !  T{ 0 ' p-sa slab-sweep swept? -> true }T
sweep-keep-view ' sa-anew sweep-slabs-xt !
T{ 0 ' p-sa heap-sweep swept? -> true }T
' noop sweep-slabs-xt !
lf-simp-set-new

\ ---- 1, 4, 6. The three spellings as text: simp's set emptied and the
\ entries and frames given back after each, accepted or refused.
: emptied ( c-addr u c-addr' u' -- code n flag )
  tactic-ran lf-simp-thms# drained? lf-tac-forget ;
: ran ( c-addr u c-addr' u' -- code ) tactic-ran lf-tac-forget ;
: hab ( -- c-addr u ) s" Nat explicit: a Nat explicit: b  a b = explicit: h  a b =" ;
T{ hab s" by-simp-all-only[ ]" emptied -> 0 0 true }T
T{ s" Prop explicit: p Prop explicit: q  p explicit: h  q" s" by-simp-all-only[ ]" emptied
   -> 509 0 true }T
: pq ( -- c-addr u ) s" Prop explicit: p Prop explicit: q  p True ∧ explicit: h  q explicit: hq  p q ∧" ;
T{ pq s" by-simp-all" emptied -> 0 0 true }T
T{ s" Prop explicit: p  p True ∧ explicit: h  p p ∧" s" by-simp-all[ ' and_self ]" emptied
   -> 0 0 true }T
\ simp_all's brackets: -' h erases h's rule and entry without '*
\ (eraseLocal): a = b stays (509), and so does h, which Nat.add_zero
\ would change (509); hq's rule erased leaves the target q (89); '* is
\ Lean's parse error 515, before any item is applied.
T{ hab s" by-simp-all-only[ -' h ]" emptied -> 509 0 true }T
T{ s" Nat explicit: a Nat explicit: b  a 0 + b = explicit: h  Prop explicit: p  p"
   s" by-simp-all-only[ ' Nat.add_zero -' h ]" ran -> 509 }T
T{ pq s" by-simp-all[ -' hq ]" ran -> 89 }T
T{ hab s" by-simp-all-only[ '* ]" emptied -> 515 0 true }T
T{ hab s" by-simp-all-only[ -' h '* ]" emptied -> 515 0 true }T
\ 7. The goal closed is the goal so far: h2 becomes False in the second
\ round, after the target changed in the first (check.py's sa_late).
T{ s" Nat explicit: a Nat explicit: b  Prop explicit: p  b a = ¬ explicit: h2  a 0 + b = explicit: h1  p a 0 + 0 = ∨"
   s" by-simp-all-only[ ' Nat.add_zero ' not_true_eq_false ]" ran -> 0 }T
\ Not supported yet (99), contextual: an arrow between two propositions.
T{ s" Nat explicit: a  Prop explicit: p  a 0 + a = p → explicit: h  p"
   s" by-simp-all-only[ ' Nat.add_zero ]" ran -> 99 }T

\ ---- 5. A by-simp-all-only[ ] run as text, every heap allocation refused in turn.
: p-text ( x -- code outcome ) drop hab s" by-simp-all-only[ ]" text-full ;
T{ 0 ' p-text heap-sweep swept? -> true }T
lf-tac-forget

.( simp-all test.fs: all tests passed) cr
bye
