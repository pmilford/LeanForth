\ Unit tests of simp's default discharger (plan row 9.4.8z19, simp family
\ slice 3a; src/front/simp/discharge.fs, on rewrite.fs's hook
\ lf-simp-discharge) over the simp slice and its format-4.1 data, by the
\ classes of docs/development/TEST_COVERAGE_REVIEW.md (check.py beside
\ this file compares the proofs with pinned Lean's node for node):
\ 1. outcomes: the hook unsupported before discharge.fs is loaded;
\    lf-simp-eqn-hyp? true and false for each part of
\    isEqnThmHypothesis; a condition proved by a rule of the list, two
\    discharges deep, not proved (the rule skipped, no error), three deep
\    (refused at maxDischargeDepth); dischargeRfl at a metavariable side
\    and at none; an equation theorem's hypothesis by the newest local of
\    the run's context, by none (unsupported); Meta.unfold's run: no
\    discharge;
\ 2. state: the discharge depth 0 again after each run and after a throw;
\ 3. resources: every heap allocation of a run that discharges refused
\    in turn: full or the answer.
\ Nothing here accepts a theorem: only the kernel's check does.
include ../../../support/heap-watch.fs
require ../../../support/tester.fs
include ../../../support/meta-sweeps.fs
require ../../../../src/load/checker.fs
\ rewrite.fs alone first, so its hook's own answer is kept before
\ discharge.fs (front.fs) replaces it.
require ../../../../src/front/simp/rewrite.fs
' lf-simp-discharge defer@ constant disch-none
require ../../../../src/load/front.fs
require ../../../../src/cli/check-lf.fs
require ../../../support/tactic-text.fs
decimal

4000000 lf-term-capacity! drop  100000 lf-cref-capacity! drop
T{ s" tests/front/simp-slice.ndjson" true lfc-library-open -> outcome-ok }T
lf-author-begin
T{ s" tests/front/simp-slice.elab.ndjson" lfc-elab-file! lfc-elab-read lfc-rooms
   -> outcome-ok outcome-ok }T
: made ( x outcome -- x ) ok? 0= abort" simp-disch: not made" ;
: nat ( -- t ) s" Nat" lf-mk-const0 ;
: false-t ( -- t ) s" False" lf-mk-const0 ;
: binder ( type c-addr u -- fvar )
  lfa-intern swap lf-lctx-local made tuck swap 0 lf-local-new made
  lf-mctx-view swap lf-view-push made lf-mctx-view! ;
: arrow ( a b -- t ) lf-term-pi lf-made! s" a" lfa-intern lf-binder-named ;
: forall1 ( e fvar -- t ) here swap , 1 lf-mk-forall-fvars ;
: simp ( e -- e' h ) lf-simp-max-steps lf-simp ;
: thrown ( x xt -- outcome ) catch ?dup if nip lf-meta-outcome else 2drop outcome-ok then ;
: hyp+ ( fvar -- ) false lf-simp-stx-origin lf-simp-add-term ;   \ simp only [h]
nat s" x" binder constant x0   nat s" y" binder constant y0
x0 x0 lf-mk-eq constant x=x
x=x lf-infer! constant prop

\ ---- 1. The hook as rewrite.fs leaves it, no discharger loaded:
\ unsupported, never a condition proved or skipped.
: hook-none ( -- flag ) x0 prop disch-none execute ;
T{ ' hook-none catch lf-meta-outcome -> outcome-unsupported }T

\ ---- 1. isEqnThmHypothesis: every binder's domain an equation or used
\ by its body, the last body False.
nat s" n" binder constant n0
T{ x=x false-t arrow lf-simp-eqn-hyp? -> true }T
T{ x0 n0 lf-mk-eq false-t arrow n0 forall1 lf-simp-eqn-hyp? -> true }T
\ n's domain Nat is no equation and False does not use it; p is none
\ either; the last body p, not False; no pi at all.
prop s" p" binder constant p0
T{ false-t n0 forall1 lf-simp-eqn-hyp? p0 false-t arrow lf-simp-eqn-hyp? -> false false }T
T{ x=x p0 arrow lf-simp-eqn-hyp? x=x lf-simp-eqn-hyp? false-t lf-simp-eqn-hyp?
   -> false false false }T

\ ---- 2. A condition proved by a rule of the list, two discharges deep
\ (q needs p by h1, p needs r by h2, r is True by hr), the depth back to
\ 0; three deep (s by h3) refused: q stays, no error.
prop s" q" binder constant q0   prop s" r" binder constant r0
prop s" s" binder constant s0
p0 q0 arrow s" h1" binder constant h1   r0 p0 arrow s" h2" binder constant h2
s0 r0 arrow s" h3" binder constant h3   r0 s" hr" binder constant hr
s0 s" hs" binder constant hs
lf-simp-set-new h1 hyp+ h2 hyp+ hr hyp+
T{ q0 simp drop lf-meta-true? dis-depth @ -> true 0 }T
lf-simp-set-new h1 hyp+ h2 hyp+ h3 hyp+ hs hyp+
T{ q0 simp dis-depth @ -> q0 lf-simp-none 0 }T
\ Not proved: h1 alone, p stays p (no rfl, no True): skipped.
lf-simp-set-new h1 hyp+
T{ q0 simp -> q0 lf-simp-none }T
\ One discharge deep is allowed at depth 1 (h1 with hp), none at 2.
p0 s" hp" binder constant hp
lf-simp-set-new h1 hyp+ hp hyp+
T{ q0 ' simp 1 dis-depth cell-with drop lf-meta-true? -> true }T
T{ q0 ' simp 2 dis-depth cell-with -> q0 lf-simp-none }T

\ ---- 3. dischargeRfl: an equation with a metavariable at the head of a
\ side is closed by rfl (the metavariable assigned); with none, or no
\ equation, nothing.
nat mv-natural lf-mvar-new made constant ?m
: rfl-of ( e -- p true | false ) ['] dis-rfl lf-with-simp-meta ;
T{ x=x rfl-of p0 rfl-of -> false false }T
T{ ?m x0 lf-mk-eq rfl-of swap lf-meta-head s" rfl" lf-meta-const-named? ?m lf-instantiate!
   -> true true x0 }T
\ A metavariable side that does not fit (?j, y already, against x): none.
\ Under a ∀ the telescope's variable is abstracted: fun n => rfl ?k.
nat mv-natural lf-mvar-new made constant ?j   0 ?j y0 lf-mvar-assign made drop
nat mv-natural lf-mvar-new made constant ?k
T{ ?j x0 lf-mk-eq rfl-of -> false }T
T{ nat ?k ?k lf-mk-eq arrow rfl-of swap lf-term-tag@ lf-tag-lam = -> true true }T
\ Through a run: hrfl's condition x = ?b, simplified, stays; rfl assigns
\ ?b := x, and the proof is Eq.mpr (x = ?b) (x = ?b) (Eq.refl _) (rfl x).
: decl ( c-addr u -- d ) lfa-intern lf-menv-find made ;
: plus0 ( x -- e )   \ x + 0, Nat.add_zero's left side at x
  here swap , >r s" Nat.add_zero" decl lf-menv-type r> 1 lf-meta-instantiate-forall made
  lf-eq? drop rot drop drop ;
nat s" a" binder constant a0   nat s" b" binder constant b0
a0 b0 lf-mk-eq  a0 plus0 b0 lf-mk-eq  arrow  here a0 , b0 , 2 lf-mk-forall-fvars
  s" hrfl" binder constant hrfl
lf-simp-set-new hrfl hyp+
T{ x0 plus0 simp swap x0 lf-meta-eqv drop swap lf-instantiate! lf-term-second@
   lf-meta-head s" Eq.mpr" lf-meta-const-named? -> true true }T

\ ---- 4. An equation theorem's hypothesis (x = x → False): the newest
\ local of the run's context whose type fits, h0b before h0a; when no
\ local fits, Lean's unifyEq? (not ported): unsupported, and the depth
\ back to 0 after the throw.
x=x false-t arrow constant ne
ne s" h0a" binder constant h0a   ne s" h0b" binder constant h0b
ne p0 arrow s" hne" binder constant hne
lf-simp-set-new hne hyp+
T{ p0 simp nip lf-instantiate! lf-term-second@ -> h0b }T
x0 y0 lf-mk-eq false-t arrow p0 arrow s" hne2" binder constant hne2
lf-simp-set-new hne2 hyp+
T{ p0 ' simp thrown dis-depth @ -> outcome-unsupported 0 }T

\ ---- 5. In Meta.unfold's run (main.fs's sm-unfold set) no discharge:
\ the stop answers true there (its nested simp would be unfold's own, so
\ the hook asks it with the field set and then discharges as ever).
variable unfold-stop
: in-unfold ( x type -- flag )
  sm sm-unfold @ 1 sm sm-unfold ! dis-stopped? unfold-stop ! sm sm-unfold !
  lf-simp-discharge-default ;
' lf-simp-discharge defer@ constant disch0
lf-simp-set-new h1 hyp+ hp hyp+
' in-unfold is lf-simp-discharge
T{ q0 simp drop lf-meta-true? unfold-stop @ -> true true }T
disch0 is lf-simp-discharge
T{ q0 simp drop lf-meta-true? dis-stopped? -> true false }T

\ ---- 6. Every heap allocation of a run that discharges two deep refused
\ in turn: full or the answer.
: simp-pass ( e -- e' outcome )
  ['] simp catch ?dup 0= if drop outcome-ok exit then
  nip -1 swap dup lf-meta-thrown? 0= if throw then lf-meta-outcome ;
lf-simp-set-new h1 hyp+ h2 hyp+ hr hyp+
T{ q0 ' simp-pass heap-sweep nip dis-depth @ -> 0 0 }T

.( simp-disch test.fs: all tests passed) cr
bye
