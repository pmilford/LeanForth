\ Unit tests of the front end's isDefEq (plan FE1c; src/front/defeq.fs)
\ and its helpers (term-eqv.fs, prop-quick.fs, assign-check.fs,
\ nat-offset.fs, fun-info.fs) over the Init slice, with the variables of
\ tests/front/defeq-cases.fs: every outcome of lf-meta-defeq -- ok with
\ true and false, unsupported, invalid (no term, a loose bound variable,
\ an ill-typed term), exhausted (the fuel), full (each heap allocation
\ refused in turn) -- what each helper answers, and that a call leaves
\ no mark open, no new depth and no assignment when its answer is not
\ true. Every T{ }T checks the data stack's depth.
\ tests/front/check_defeq.py compares the answers with pinned Lean's.
include ../support/tester.fs
include ../support/heap-watch.fs
include ../support/meta-sweeps.fs
require ./defeq-cases.fs

: dq ( t s -- flag outcome ) lf-meta-defeq ;
: inst ( t -- t' ) lf-instantiate-mvars drop ;
: same ( a b -- flag ) lf-meta-eqv drop ;
\ A mark of the test's own around a case that assigns, and its rollback.
: own-mark ( -- ) lf-mctx-mark 2drop ;
: own-back ( -- ) lf-mctx-latest lf-mctx-rollback drop ;
: free? ( mvar -- flag ) lf-mvar-value dup if nip 0= else drop true then ;
: chk ( mvar addr n v -- v' flag outcome ) >r lf-meta-pattern! r> lf-meta-check-assignment ;

\ More variables: a let out of ?n's scope, a free variable whose type
\ holds ?n, metavariables in ?n's context whose type holds ?n (?w) or
\ that is delayed (?d), one whose context adds j (?z), a level
\ metavariable ?u and ?M : Sort (?u + 1), a dead free variable.
: anon ( type -- fvar ) lf-lctx-local made in-view ;
nat fk lf-lctx-let made in-view constant fl
lv1 1 s" Eq" cn nat app ?n app ?n app anon constant fq
: n-view ( -- view ) ?n lf-mvar-view drop ;
: at-n ( type -- mvar ) mv-natural n-view lf-mvar-new-at made ;
0 s" Fin" cn ?n app at-n constant ?w
nat at-n constant ?d
: j-local ( -- local ) lf-mctx-view dup fj lf-view-find drop lf-view-local ;
: view+j ( -- view ) n-view j-local lf-view-push made ;
nat mv-natural view+j lf-mvar-new-at made constant ?z
lf-level-mvar-new made constant ?u
?u lf-level-succ must sort mv-natural lf-mvar-new made constant ?M
: dead-fvar ( -- fvar ) lf-term-base lf-term-count @ + nat lf-lctx-local made swap lf-lctx-drop ;
dead-fvar constant fdead
create xs 2 cells allot  fj xs !  fk xs cell+ !
create xk 1 cells allot  fk xk !
create xq 1 cells allot  fq xq !
create xaj 2 cells allot  fa xaj !  fj xaj cell+ !
0 s" String" cn anon constant fstr   0 s" String.Pos.Raw" cn anon constant fspr
lf-lctx-count @ constant lctx0
\ The local context and view clean? expects: as here, or (clean-here) as
\ when a later section starts.
2variable clean-at
: clean-here ( -- ) lf-lctx-count @ lf-mctx-view clean-at 2! ;
clean-here
\ No mark open, no new depth, the local context as before.
: clean-from? ( count view -- flag )
  lf-mctx-view = swap lf-lctx-count @ = and lf-mctx-marks 0= and lf-mctx-depth 0= and ;
: clean? ( -- flag ) clean-at 2@ clean-from? ;
: ofnat ( n -- t ) >r l0 1 s" OfNat.ofNat" cn nat app r@ nlit app
  0 s" instOfNatNat" cn r> nlit app app ;
: hadd ( a b -- t ) >r >r l0 l0 l0 3 s" HAdd.hAdd" cn nat app nat app nat app
  l0 1 s" instHAdd" cn nat app 0 s" instAddNat" cn app app r> app r> app ;
: pair ( a b -- t ) >r >r l0 l0 2 s" Prod.mk" cn nat app nat app r> app r> app ;
: nat-add ( a b -- t ) >r >r 0 s" Nat.add" cn r> app r> app ;
lf-defeq-elab lf-defeq-flags!

\ ---- Every outcome.
T{ fk fk dq fk fx dq -> true outcome-ok false outcome-ok }T
\ Unsupported: isDefEqNat's reduceNat? of 2 ^ 300 (checkExponent).
: nat-pow ( a b -- t ) >r >r 0 s" Nat.pow" cn r> app r> app ;
: pow300 ( -- t s ) 2 nlit 300 nlit nat-pow 5 nlit ;
T{ fp 0 proj fa dq pow300 dq -> false outcome-ok false outcome-unsupported }T
T{ -1 fk dq fk -1 dq -> false outcome-invalid false outcome-invalid }T
T{ 0 bv fk dq -> false outcome-invalid }T
T{ fs fk app fx dq -> false outcome-invalid }T
T{ 1 lf-defeq-fuel! succ fk app succ fx app dq 0 lf-defeq-fuel! -> false outcome-exhausted }T
T{ 2 lf-defeq-fuel! fk fk dq 0 lf-defeq-fuel! -> true outcome-ok }T
T{ clean? -> true }T

\ ---- lf-defeq-why (simp batch 2, B1): the step that refused an
\ unsupported answer (isDefEqNat's reduceNat?: 2 ^ 300 =?= 5); empty
\ after true, false and invalid (an invalid call after an unsupported
\ one too); "a Meta step" when no step named itself (the record set by
\ hand, then put back).
: why= ( c-addr u -- flag ) lf-defeq-why compare 0= ;
T{ pow300 dq s" reduceNat?" why= -> false outcome-unsupported true }T
T{ fk fk dq lf-defeq-why nip fk fx dq lf-defeq-why nip -> true outcome-ok 0 false outcome-ok 0 }T
T{ pow300 dq 2drop -1 fk dq lf-defeq-why nip -> false outcome-invalid 0 }T
: unnamed? ( -- flag )
  df df-why @ 0 df df-why ! outcome-unsupported df df-outcome ! s" a Meta step" why=
  swap df df-why ! outcome-ok df df-outcome ! ;
T{ unnamed? -> true }T
\ isOffset? of a sum whose HAdd instance is no Nat's node for node (?hi):
\ matchesInstance, isDefEq at instances one depth deeper (simp batch 2,
\ B2), on either side, reaches instHAdd's constructor against ?hi there:
\ structure eta with fields, its own name. An offset past a cell is
\ isOffset?'s.
: hadd-i ( a b inst -- t ) >r >r >r l0 l0 l0 3 s" HAdd.hAdd" cn nat app nat app nat app
  r> app r> app r> app ;
l0 l0 l0 3 s" HAdd" cn nat app nat app nat app mv-natural lf-mvar-new made constant ?hi
T{ fk 1 ofnat ?hi hadd-i succ fk app dq s" isDefEqEtaStruct (fields)" why=
   succ fk app fk 1 ofnat ?hi hadd-i dq s" isDefEqEtaStruct (fields)" why=
   -> false outcome-unsupported true false outcome-unsupported true }T
T{ succ 0 s" Nat.add" cn fk app -1 nlit app app succ fk app dq
   s" isDefEqOffsetNat (isOffset?)" why= -> false outcome-unsupported true }T

\ ---- Answers kept or rolled back: a true answer keeps its assignments,
\ a false or failed one none (checkpointDefEq).
T{ own-mark ?n fk dq ?n inst fk = own-back -> true outcome-ok true }T
T{ own-mark fa fb pair fa ?n pair dq ?n free? own-back -> true outcome-ok false }T
T{ ?n free? ?n fa pair fb fb pair dq ?n free? -> true false outcome-ok true }T
T{ own-mark ?n fb pair fa fb pair dq ?n inst own-back -> true outcome-ok fa }T
T{ ?n fp 0 proj pair fa fb pair dq ?n free? clean? -> false outcome-ok true true }T
T{ ?n 2 nlit 300 nlit nat-pow pair fa 5 nlit pair dq ?n free? clean?
   -> false outcome-unsupported true true }T
T{ own-mark lf-mctx-marks fk ?n dq 2drop lf-mctx-marks own-back -> 1 1 }T
T{ ?n succ ?n app dq ?n free? -> false outcome-ok true }T

\ ---- Quick checks, binders, eta, proof irrelevance.
T{ l0 sort l0 sort dq l0 sort lv1 sort dq -> true outcome-ok false outcome-ok }T
T{ 2 nlit 2 nlit dq 2 nlit 3 nlit dq -> true outcome-ok false outcome-ok }T
T{ punit lv2 1 s" PUnit" cn dq -> false outcome-ok }T
T{ nat 0 bv lam l0 sort 0 bv lam dq -> false outcome-ok }T
T{ nat>nat nat>nat dq nat>nat nat l0 sort tpi dq -> true outcome-ok false outcome-ok }T
T{ nat fu 0 bv app lam fu dq fu nat fu 0 bv app lam dq -> true outcome-ok true outcome-ok }T
T{ own-mark nat ?t 0 bv app lam succ dq ?t inst succ = own-back -> true outcome-ok true }T
T{ fe fc dq fe lv1 1 s" Eq.refl" cn nat app fa app dq -> true outcome-ok false outcome-ok }T
T{ nat fk fx let fx dq fg nat fs 0 bv app lam dq -> true outcome-ok true outcome-ok }T
T{ fv fw dq fv lv1 1 s" PUnit.unit" cn dq -> true outcome-ok true outcome-ok }T
\ Implicit arguments are compared after the explicit ones, but compared.
: refl ( type -- t ) lv1 1 s" Eq.refl" cn swap app fa app ;
T{ nat refl l0 l0 2 s" Prod" cn nat app nat app refl dq -> false outcome-ok }T

\ ---- Assignment: scope, types, patterns, first-order approximation.
T{ ?n fj dq ?r fj dq ?n nat dq -> false outcome-ok false outcome-ok false outcome-ok }T
T{ own-mark ?t fj app succ fj app dq ?t inst succ = own-back -> true outcome-ok true }T
T{ own-mark ?t fj app succ fk app dq ?t inst nat succ fk app lam same own-back
   -> true outcome-ok true }T
T{ ?t fj app fu fj app dq nat ?t 0 bv app lam fu dq -> false outcome-ok false outcome-ok }T
T{ own-mark ?y fk app fk app fk fk nat-add dq ?y inst 0 s" Nat.add" cn same own-back
   -> true outcome-ok true }T
T{ 0 lf-defeq-flags! ?t fk app succ fk app dq lf-defeq-elab lf-defeq-flags! -> false outcome-ok }T
T{ ?t fk app ?t fx app dq ?t 2 nlit app succ fk app dq -> false outcome-ok false outcome-ok }T
\ First-order approximation unfolds v when it fails (processAssignment-
\ FOApprox's loop, ExprDefEq.lean:1374): ?t 2 against id (Nat.succ 2)
\ fails as it is (2 against Nat.succ 2), then id unfolds and ?t :=
\ Nat.succ; against Nat.add k k, whose smart unfolding is stuck on k,
\ nothing unfolds: false (constApprox off); against the constant
\ instAddNat, no application, it unfolds to Add.mk Nat.add, which fails
\ and unfolds no further: false, ?t left free.
: id-nat ( e -- t ) >r lv1 1 s" id" cn nat app r> app ;
T{ own-mark ?t 2 nlit app succ 2 nlit app id-nat dq ?t inst succ same own-back
   -> true outcome-ok true }T
T{ ?t 2 nlit app fk fk nat-add dq ?t free? -> false outcome-ok true }T
T{ ?t 2 nlit app 0 s" instAddNat" cn dq ?t free? -> false outcome-ok true }T
\ ?ad Nat.add against the constant instAddNat: no application, it
\ unfolds to Add.mk Nat Nat.add, whose first-order approximation holds:
\ ?ad := Add.mk Nat (Lean's loop, as above).
nat nat>nat tpi l0 1 s" Add" cn nat app tpi mv-natural lf-mvar-new made constant ?ad
T{ own-mark ?ad 0 s" Nat.add" cn app 0 s" instAddNat" cn dq ?ad inst l0 1 s" Add.mk" cn nat app
   same own-back -> true outcome-ok true }T
\ ?o, synthetic opaque and made after ?n, is out of ?n's scope (Lean: false).
T{ own-mark ?n ?h dq ?n inst own-back ?n ?o dq -> true outcome-ok ?h false outcome-ok }T
T{ ?o fk dq -> false outcome-ok }T
T{ own-mark ?n 2 nlit dq ?n inst 2 nlit same own-back -> true outcome-ok true }T
T{ deeper ?n fk dq shallower -> false outcome-ok }T

\ ---- whnfCore and Nat offsets (Lean's mkOffset: k + 1, not Nat.succ k).
T{ 0 s" Nat" cn fk lam fk app fk dq -> true outcome-ok }T
T{ own-mark succ ?h app succ succ fk app app dq ?h inst fk 1 ofnat hadd same own-back
   -> true outcome-ok true }T
T{ succ fk app 0 nlit dq 0 nlit zero dq 1 nlit zero dq
   -> false outcome-ok true outcome-ok false outcome-ok }T
T{ own-mark succ ?h app 3 nlit dq ?h inst 2 ofnat same own-back clean? -> true outcome-ok true true }T
T{ 2 nlit 300 nlit nat-pow 5 nlit dq -> false outcome-unsupported }T
\ FE1's acceptance case (S2 merge B's smart unfolding after lazy delta):
\ Nat.succ ?h against 0 + (k + 1) assigns ?h := Nat.add 0 k, as Lean.
T{ own-mark succ ?h app 0 ofnat fk 1 ofnat hadd hadd dq ?h inst
   0 s" Nat.add" cn 0 ofnat app fk app same own-back -> true outcome-ok true }T

\ ---- Transparency: a definition is a delta candidate at default only;
\ there lazy delta (S2 merge A) finds that neither constant unfolds (each
\ has a `_sunfold`, so a constant alone stays) and they differ.
T{ lf-tr-reducible lf-defeq-mode! 0 s" Nat.add" cn 0 s" Nat.mul" cn dq
   lf-tr-default lf-defeq-mode! -> false outcome-ok }T
T{ 0 s" Nat.add" cn 0 s" Nat.mul" cn dq -> false outcome-ok }T
\ isDefEqProjInst at instances transparency unfolds only a class's
\ projection (isProjInst, WHNF.lean:755): Nat.add is none, and the bare
\ constant has no unfolding (smart unfolding), so false, as Lean.
T{ lf-tr-instances lf-defeq-mode! 0 s" Nat.add" cn fk dq lf-tr-default lf-defeq-mode!
   -> false outcome-ok }T
\ A class projection's side unfolds there (simp batch 5 B): k + x
\ against Nat.add k x at instances, HAdd.hAdd to Add.add Nat instAddNat
\ k x, then Add.add to Nat.add k x: true, either way round; against
\ Nat.add x k false; at reducible nothing unfolds: false.
: at-inst ( t s -- flag outcome ) lf-tr-instances lf-defeq-mode! dq lf-tr-default lf-defeq-mode! ;
T{ fk fx hadd fk fx nat-add at-inst fk fx nat-add fk fx hadd at-inst clean?
   -> true outcome-ok true outcome-ok true }T
T{ fk fx hadd fx fk nat-add at-inst lf-tr-reducible lf-defeq-mode! fk fx hadd fk fx nat-add dq
   lf-tr-default lf-defeq-mode! -> false outcome-ok false outcome-ok }T
\ A head no declaration names (a malformed term): type inference refuses
\ it before the late step, invalid.
0 s" LeanForthNone" lf-name-str drop lf-name-generation @ lv-pairs 0 lf-cref-new must
  lf-cterm-new must drop constant unk
T{ lf-tr-instances lf-defeq-mode! unk fk dq lf-tr-default lf-defeq-mode!
   -> false outcome-invalid }T
T{ own-mark lf-tr-none lf-defeq-mode! ?n fk dq own-back own-mark lf-tr-all lf-defeq-mode!
   ?n fk dq own-back lf-tr-default lf-defeq-mode! -> true outcome-ok true outcome-ok }T

\ ---- Flags: constApprox answers unsupported where Lean would act;
\ isDefEqStuckEx raises the stuck signal where Lean throws it (two heads
\ neither side assigns, ExprDefEq.lean:2118), every mark rolled back;
\ isDefEqGuarded answers false for it alone; outcome-sane, at the Meta
\ layer's exits, makes it invalid. A read-only metavariable's arguments.
: with-flags ( t s flags -- flag outcome )
  lf-defeq-flags! dq lf-defeq-elab lf-defeq-flags! ;
: guarded ( t s -- flag outcome )
  lf-defeq-elab lf-defeq-stuck or lf-defeq-flags! lf-meta-defeq-guarded
  lf-defeq-elab lf-defeq-flags! ;
T{ ?t fk app ?t fx app lf-defeq-elab lf-defeq-const or with-flags
   -> false outcome-unsupported }T
T{ ?t fk app succ fk app lf-defeq-const with-flags s" processAssignment (constApprox)" why=
   -> false outcome-unsupported true }T
T{ ?o fk lf-defeq-elab lf-defeq-stuck or with-flags -> false lf-meta-stuck }T
T{ ?o fk lf-defeq-elab lf-defeq-stuck or with-flags outcome-sane -> false outcome-invalid }T
T{ ?o fk guarded clean? own-mark ?n fk guarded ?n lf-mvar-value nip own-back
   -> false outcome-ok true true outcome-ok true }T
T{ pow300 guarded -1 fk guarded
   -> false outcome-unsupported false outcome-invalid }T
\ A configuration scope (meta-config.fs, Lean's withConfig): saved and
\ given back whole.
T{ lf-meta-config lf-tr-none lf-defeq-mode! 0 lf-defeq-flags! lf-defeq-flags lf-defeq-mode
   2swap lf-meta-config! lf-meta-config -> 0 lf-tr-none lf-defeq-elab lf-tr-default }T
T{ lf-defeq-univ lf-meta-flag? lf-defeq-opaque lf-meta-flag? lf-meta-default lf-defeq-univ =
   -> true false true }T
\ The budget (meta-config.fs): each comparison spends a step; none left
\ is exhausted.
T{ 1 lf-meta-budget! succ fk app succ fx app dq lf-meta-budget
   lf-meta-default-budget lf-meta-budget! -> false outcome-exhausted 0 }T
T{ deeper ?t fk app ?t fx app dq shallower -> false outcome-ok }T
\ processAssignment' retries with whnf: ?n =?= Nat.rec _ ?n _ Nat.zero
\ fails the occurs check, but its whnf is ?n itself.
: rec-n ( -- t ) rec nat nat lam app ?n app nat nat 0 bv lam lam app zero app ;
T{ ?n rec-n dq ?n free? -> true outcome-ok true }T
\ Eta: fun y => k against k, whose type is no pi.
T{ nat fk lam fk dq -> false outcome-ok }T

\ ---- Helpers. Lean's ==, etaExpanded?, names.
T{ 0 s" Nat" cn nat lf-meta-eqv punit lv2 1 s" PUnit" cn lf-meta-eqv
   -> true outcome-ok false outcome-ok }T
T{ fk fx lf-meta-eqv -1 fk lf-meta-eqv -> false outcome-ok false outcome-invalid }T
T{ 0 s" Nat.add" cn 0 s" Nat.mul" cn lf-meta-eqv -> false outcome-ok }T
T{ nat fu 0 bv app lam lf-meta-eta-expanded -> fu true outcome-ok }T
T{ nat 0 bv lam lf-meta-eta-expanded rot drop -> false outcome-ok }T
\ getNumHeadLambdas (lf-head-lambdas) counts through annotations above
\ and between the lambdas (review simp-family-2 M1); etaExpanded?'s
\ lambdas stop at one.
: an ( t -- t' ) lf-annot-match lf-annot ok? 0= abort" annotation" ;
: lam-an-lam ( -- t ) nat nat 0 bv lam an lam an ;
T{ lam-an-lam lf-head-lambdas nat 0 bv lam lf-head-lambdas fu lf-head-lambdas -> 2 1 0 }T
T{ lam-an-lam lf-term-lam? lam-an-lam eq-lams nip -> false 0 }T
T{ lam-an-lam lf-annot-strip eq-lams nip -> 1 }T
T{ succ s" Nat.succ" lf-meta-const-named? succ s" Nat" lf-meta-const-named? -> true false }T
T{ fk s" Nat" lf-meta-const-named? succ s" succ" lf-meta-const-named? -> false false }T
\ isTrue and isFalse: the constant True, False; no other constant or term.
T{ 0 s" True" cn lf-meta-true? 0 s" False" cn lf-meta-true? fk lf-meta-true? -> true false false }T
T{ 0 s" False" cn lf-meta-false? succ lf-meta-false? fk lf-meta-false? -> true false false }T
\ Names of any number of parts (core/statement-match.fs's lf-name-dotted?).
: abc ( -- id )
  0 s" A" lf-name-str drop s" B" lf-name-str drop s" C" lf-name-str drop ;
T{ s" A.B.C" abc lf-meta-name? s" B.C" abc lf-meta-name? s" X.A.B.C" abc lf-meta-name?
   -> true false false }T
T{ fu fk app fx app lf-meta-head lf-lb-undef lf-lb-true lf-lb-false -> fu 2 1 0 }T
\ isPropQuick, isProofQuick, isAlwaysZero.
T{ fe lf-meta-proof-quick fk lf-meta-proof-quick 0 bv lf-meta-proof-quick
   -> lf-lb-true outcome-ok lf-lb-false outcome-ok lf-lb-undef outcome-ok }T
T{ eqab lf-meta-prop-quick nat lf-meta-prop-quick nat 0 bv lam lf-meta-prop-quick
   -> lf-lb-true outcome-ok lf-lb-false outcome-ok lf-lb-false outcome-ok }T
T{ l0 lf-meta-always-zero? lv1 lf-meta-always-zero? -> true outcome-ok false outcome-ok }T
\ checkAssignment and mkLambdaFVars.
T{ ?n xs 0 fk chk ?n xs 0 fj chk
   -> fk true outcome-ok fj false outcome-ok }T
T{ ?n xs 0 succ ?n app chk rot drop ?r xs 1 fj chk
   -> false outcome-ok fj true outcome-ok }T
T{ xs 1 succ fj app lf-meta-mk-lambda xs 1 fk lf-meta-mk-lambda swap nat fk lam same
   -> succ outcome-ok outcome-ok true }T
T{ ?n fk lf-mvar-sees? ?n fj lf-mvar-sees? -> true false }T
\ evalNat, isOffset?, mkOffset.
T{ 3 nlit lf-meta-eval-nat zero succ swap app lf-meta-eval-nat -> 3 true outcome-ok 1 true outcome-ok }T
T{ 2 ofnat 3 ofnat hadd lf-meta-eval-nat fk lf-meta-eval-nat -> 5 true outcome-ok 0 false outcome-ok }T
T{ l0 1 s" OfNat.ofNat" cn nat app 2 nlit app fk app lf-meta-eval-nat -> 0 false outcome-ok }T
: nat-op ( a b c-addr u -- t ) 0 -rot cn rot app swap app ;
T{ 2 nlit 1 nlit s" Nat.sub" nat-op lf-meta-eval-nat -> 1 true outcome-ok }T
T{ 2 nlit 3 nlit s" Nat.mul" nat-op lf-meta-eval-nat -> 6 true outcome-ok }T
\ evalNat's arms (simp batch 2, B2): Nat's a - b is 0 when b is larger,
\ a / 0 is 0, a % 0 is a; a product or power past a cell unsupported;
\ an exponent above 256 has no value (checkExponent).
: ev ( a b c-addr u -- n flag outcome ) 2>r nlit swap nlit swap 2r> nat-op lf-meta-eval-nat ;
T{ 2 5 s" Nat.sub" ev 7 2 s" Nat.div" ev 7 0 s" Nat.div" ev
   -> 0 true outcome-ok 3 true outcome-ok 0 true outcome-ok }T
T{ 7 2 s" Nat.mod" ev 7 0 s" Nat.mod" ev 3 4 s" Nat.pow" ev 0 0 s" Nat.pow" ev
   -> 1 true outcome-ok 7 true outcome-ok 81 true outcome-ok 1 true outcome-ok }T
T{ 2 257 s" Nat.pow" ev 2 64 s" Nat.pow" ev 2 63 s" Nat.pow" ev
   -> 0 false outcome-ok 0 false outcome-unsupported 1 63 lshift true outcome-ok }T
T{ 1 62 lshift 4 s" Nat.mul" ev 2 1 s" Nat.add" ev -> 0 false outcome-unsupported 3 true outcome-ok }T
\ A sum past a cell is unsupported, never wrapped.
T{ -1 1 s" Nat.add" ev -> 0 false outcome-unsupported }T
\ Op.op _ i a b, Pow.pow _ _ i a b and HOp.hOp _ _ _ i a b with Nat's
\ instances; any other instance leaves no value (Lean's guard).
: inst0 ( c-addr u -- t ) 0 -rot cn ;
: op4 ( a b inst c-addr u -- t ) 2>r l0 1 2r> cn nat app swap app rot app swap app ;
: hinst ( inst c-addr u -- t ) 2>r l0 1 2r> cn nat app swap app ;
: h-head ( c-addr u -- f ) 2>r l0 l0 l0 3 2r> cn nat app nat app nat app ;
: op6 ( a b inst c-addr u -- t ) h-head swap app rot app swap app ;
T{ 7 nlit 2 nlit s" instSubNat" inst0 s" Sub.sub" op4 lf-meta-eval-nat
   7 nlit 2 nlit s" instMulNat" inst0 s" Mul.mul" op4 lf-meta-eval-nat
   -> 5 true outcome-ok 14 true outcome-ok }T
T{ 7 nlit 2 nlit s" Nat.instDiv" inst0 s" Div.div" op4 lf-meta-eval-nat
   7 nlit 2 nlit s" Nat.instMod" inst0 s" Mod.mod" op4 lf-meta-eval-nat
   7 nlit 2 nlit s" instNatPowNat" inst0 s" NatPow.pow" op4 lf-meta-eval-nat
   -> 3 true outcome-ok 1 true outcome-ok 49 true outcome-ok }T
T{ 7 nlit 2 nlit s" instMulNat" inst0 s" Sub.sub" op4 lf-meta-eval-nat
   7 nlit 2 nlit fx s" Mul.mul" op4 lf-meta-eval-nat -> 0 false outcome-ok 0 false outcome-ok }T
T{ 7 nlit 2 nlit s" instSubNat" inst0 s" instHSub" hinst s" HSub.hSub" op6 lf-meta-eval-nat
   7 nlit 2 nlit s" instMulNat" inst0 s" instHSub" hinst s" HSub.hSub" op6 lf-meta-eval-nat
   7 nlit 2 nlit s" instSubNat" inst0 s" instHMul" hinst s" HSub.hSub" op6 lf-meta-eval-nat
   -> 5 true outcome-ok 0 false outcome-ok 0 false outcome-ok }T
\ Powers: instPowNat _ instNatPowNat, and instHPow _ _ of it.
: pow-inst ( -- i ) l0 1 s" instPowNat" cn nat app s" instNatPowNat" inst0 app ;
: pow-head ( -- f ) l0 l0 2 s" Pow.pow" cn nat app nat app ;
: pow5 ( a b i -- t ) pow-head swap app rot app swap app ;
: hpow-inst ( i -- i' ) >r l0 l0 2 s" instHPow" cn nat app nat app r> app ;
T{ 2 nlit 5 nlit pow-inst pow5 lf-meta-eval-nat
   2 nlit 5 nlit s" instNatPowNat" inst0 pow5 lf-meta-eval-nat
   -> 32 true outcome-ok 0 false outcome-ok }T
T{ 2 nlit 5 nlit pow-inst hpow-inst s" HPow.hPow" op6 lf-meta-eval-nat
   2 nlit 5 nlit s" instNatPowNat" inst0 hpow-inst s" HPow.hPow" op6 lf-meta-eval-nat
   -> 32 true outcome-ok 0 false outcome-ok }T
\ An annotation is its term (Lean's .mdata).
T{ 4 nlit lf-annot-match lf-annot made 3 nlit s" Nat.add" nat-op lf-meta-eval-nat -> 7 true outcome-ok }T
\ An operation has its operands evaluated as Lean's arms do:
\ an unassigned metavariable or a free variable among them, at any
\ depth, leaves no value (review M1 of simp-sl1a-1: ?n * 0).
: mul0 ( a -- t ) 0 nlit s" Nat.mul" nat-op ;
T{ ?n mul0 lf-meta-eval-nat fk 2 nlit s" Nat.sub" nat-op lf-meta-eval-nat
   -> 0 false outcome-ok 0 false outcome-ok }T
T{ 2 nlit ?n nat-add mul0 lf-meta-eval-nat -> 0 false outcome-ok }T
\ match_expr reads an assigned metavariable as its value; an application
\ of one (?f is assigned a lambda) is not ported.
T{ own-mark ?h 3 nlit dq ?h 2 nlit nat-add lf-meta-eval-nat own-back
   -> true outcome-ok 5 true outcome-ok }T
T{ ?f lf-meta-eval-nat ?f fk app lf-meta-eval-nat -> 0 false outcome-ok 0 false outcome-unsupported }T
\ So the theorem's pattern unifies on either side (tryTheoremCore puts it
\ on the left).
T{ own-mark ?n mul0 fk mul0 dq ?n inst fk same own-back -> true outcome-ok true }T
T{ own-mark fk mul0 ?n mul0 dq ?n inst fk same own-back -> true outcome-ok true }T
\ evalNat's work slab refused at each size (slab-sweep): full, never
\ another value.
: eval-pass ( e -- n outcome ) lf-meta-eval-nat nip ;
' no-stack sweep-slab-xt !
T{ 2 ofnat 3 ofnat hadd ' eval-pass slab-sweep swept? -> true }T
T{ succ fk app lf-meta-offset fk 2 ofnat hadd lf-meta-offset -> fk 1 true outcome-ok fk 2 true outcome-ok }T
T{ fk lf-meta-offset 2swap 2drop -> false outcome-ok }T
T{ fk 0 lf-meta-mk-offset zero 3 lf-meta-mk-offset swap 3 ofnat same
   -> fk outcome-ok outcome-ok true }T
: add-nat ( a b -- t ) l0 1 s" Add.add" cn nat app 0 s" instAddNat" cn app
  rot app swap app ;
T{ 2 nlit 3 nlit add-nat lf-meta-eval-nat fk 2 nlit s" Nat.add" nat-op lf-meta-offset
   -> 5 true outcome-ok fk 2 true outcome-ok }T
T{ fk 2 nlit add-nat succ swap app lf-meta-offset -> fk 3 true outcome-ok }T
\ An inner addition without a value is the offset's base.
: off-sk ( e -- s k ) lf-meta-offset 2drop ;
T{ fk fx s" Nat.add" nat-op dup succ swap app off-sk rot rot = -> 1 true }T
\ An instance that is not Nat's node for node: Lean asks isDefEq.
: hadd-by ( inst a b -- t ) >r >r >r l0 l0 l0 3 s" HAdd.hAdd" cn nat app nat app nat app
  r> app r> app r> app ;
T{ fx fk 2 nlit hadd-by lf-meta-offset 2swap 2drop -> false outcome-unsupported }T
\ A Nat.succ layer inside an offset already at 2^64 - 1 is unsupported,
\ never dropped.
T{ succ fk app -1 nlit s" Nat.add" nat-op lf-meta-offset 2swap 2drop
   -> false outcome-unsupported }T
\ The instance test's constants refused at each room of the term store
\ (room-sweep), and its comparison's work slab at each size (slab-sweep):
\ full or the answer, never another.
: off-pass ( e -- flag outcome ) lf-meta-offset 2swap 2drop ;
fx fk 2 nlit hadd-by constant foreign-sum
T{ foreign-sum ' off-pass room-sweep swept? -> true }T
' eq-pairs sweep-slab-xt !
T{ foreign-sum ' off-pass slab-sweep swept? -> true }T
\ HPow.hPow whose instance is no instHPow has no value (Lean's guard).
T{ 2 nlit 5 nlit pow-inst s" HPow.hPow" op6 lf-meta-eval-nat -> 0 false outcome-ok }T
\ A literal beyond a cell (2^64) has no cell value: evalNat, an offset's
\ addend and isDefEqOffsetNat's evalNat of either side answer
\ unsupported, naming the step, never a guess.
create two64 0 , 1 ,
: big ( -- t ) two64 2 lf-hterm-lit must drop ;
: big-mul ( -- t ) big 2 nlit s" instMulNat" inst0 s" instHMul" hinst s" HMul.hMul" op6 ;
: off-why ( flag outcome -- flag outcome flag ) s" isDefEqOffsetNat (evalNat)" why= ;
T{ big lf-meta-eval-nat fk big s" Nat.add" nat-op lf-meta-offset 2swap 2drop
   -> 0 false outcome-unsupported false outcome-unsupported }T
T{ 3 nlit big-mul dq off-why big-mul 3 nlit dq off-why
   -> false outcome-unsupported true false outcome-unsupported true }T
T{ succ fk app big-mul dq off-why big-mul succ fk app dq off-why
   -> false outcome-unsupported true false outcome-unsupported true }T
T{ succ fk app fk big s" Nat.add" nat-op dq s" isDefEqOffsetNat (isOffset?)" why=
   -> false outcome-unsupported true }T
\ isProp, getFunInfoNArgs, isClassQuick?.
T{ eqab lf-meta-is-prop nat lf-meta-is-prop -> true outcome-ok false outcome-ok }T
T{ succ 1 lf-meta-fun-info 0 lf-meta-param -> 1 outcome-ok lf-binder-default false }T
T{ nat l0 sort lf-meta-class-none? fk lf-meta-class-none? -> nat true true }T
T{ nat lf-meta-class-none? -> false }T
\ isClass? of a definition head (fun-info.fs's fi-not-class): Nat.add,
\ which whnf with reducible transparency leaves, no class; without
\ elaboration data its reducibility is unknown: unsupported.
: imp-head ( c-addr u -- flag outcome ) menv-name lf-binder-implicit swap lf-kind-instance? ;
T{ s" Nat.add" imp-head -> false outcome-ok }T
T{ 0 lf-menv-stage! s" Nat.add" imp-head menv-lib lf-menv-stage! -> false outcome-unsupported }T
\ (A projection's type is inferred since S2 merge B: p.0 : Nat is no proof.)
T{ fk lf-meta-is-prop fp 0 proj lf-meta-is-prop -> false outcome-ok false outcome-ok }T
T{ fs 1 lf-meta-fun-info ?t 1 lf-meta-fun-info fp 0 proj 1 lf-meta-fun-info
   -> 0 outcome-ok 1 outcome-ok 0 outcome-ok }T
: hadd3 ( -- f ) l0 l0 l0 3 s" HAdd.hAdd" cn ;
T{ hadd3 6 lf-meta-fun-info 0 lf-meta-param 3 lf-meta-param 5 lf-meta-param
   -> 6 outcome-ok lf-binder-implicit false lf-binder-instance false lf-binder-default false }T
\ Higher-order out-parameters by Lean's rule (FunInfo.lean:86-88,
\ 119-132; simp batch 4, task F; flags as data, simp batch 5, task C):
\ the telescope's records filled by hand, fu : Nat -> Nat explicit, then
\ h; the scan's outcome, fu's higherOrderOutParam and h's
\ dependsOnHigherOrderOutParam. h : Eq fu fu has fu, a function, as an
\ argument, but Eq is no class: no flag. h : HAdd Nat Nat fu, an
\ instance, has fu at HAdd's out-parameter position 2: fu's flag; h,
\ entered before its own flags, depends on none (Lean's order); under an
\ implicit binder h is an instance too (isClass?, not the binder,
\ FunInfo.lean:90-111); fu at position 0, no out-parameter: none. h
\ leaves the local context at the end.
: ho-params-x ( h kind x -- )
  fi-params slab-clear lf-binder-default 0 fi-push drop 0 fi-push drop ;
: hadd-k ( -- c ) l0 l0 l0 3 s" HAdd" cn ;
: ho-run-x ( type kind x -- outcome ho0 dep1 )
  lf-term-mark >r >r swap lf-lctx-local made swap r> ho-params-x
  fi-hos r> lf-lctx-drop 0 lf-param-ho? 1 lf-param-ho-dep? ;
: ho-run ( type kind -- outcome ho0 dep1 ) fu ho-run-x ;
: eq-fu ( -- t ) lv1 1 s" Eq" cn nat>nat app fu app fu app ;
T{ eq-fu lf-binder-implicit ho-run lf-lctx-count @ -> outcome-ok false false lctx0 }T
T{ hadd-k nat app nat app fu app lf-binder-instance ho-run lf-lctx-count @
   -> outcome-ok true false lctx0 }T
T{ hadd-k nat app nat app fu app lf-binder-implicit ho-run -> outcome-ok true false }T
T{ hadd-k fu app nat app nat app lf-binder-instance ho-run -> outcome-ok false false }T
\ An explicit h is no instance (FunInfo.lean:111): no flag. A function
\ at the out-parameter position that is no parameter of the telescope
\ (fvars.idxOf? none, FunInfo.lean:129): no flag.
T{ hadd-k nat app nat app fu app lf-binder-default ho-run -> outcome-ok false false }T
: hadd-other ( -- outcome ho0 dep1 )
  lf-term-mark >r nat>nat lf-lctx-local made hadd-k nat app nat app swap app
  lf-binder-instance ho-run r> lf-lctx-drop ;
T{ hadd-other lf-lctx-count @ -> outcome-ok false false lctx0 }T
\ Nor is it a hit of the any-position pass: isInstance, which cannot
\ decide Eq.ndrec (below), is not asked (no flag, ok).
: ndrec-other ( -- outcome ho0 dep1 )
  lf-term-mark >r nat>nat lf-lctx-local made lv1 lv1 2 s" Eq.ndrec" cn swap app
  lf-binder-implicit ho-run r> lf-lctx-drop ;
T{ ndrec-other lf-lctx-count @ -> outcome-ok false false lctx0 }T
\ Lean's order (FunInfo.lean:86-88): fu, g0 : Eq fu fu, h : HAdd Nat Nat
\ fu an instance, g1 : Eq fu fu. A parameter depends on the flags made
\ before it is entered: g0, entered before h flags fu, does not; g1 does
\ (the flags as pinned Lean's getFunInfo sets them on GetElem.getElem's
\ valid and h, tests/front/simp-meta.fs).
: ho-push ( x kind -- ) 0 fi-push drop ;
: ho4-params ( g0 h g1 -- )
  fi-params slab-clear fu lf-binder-default ho-push rot lf-binder-default ho-push
  swap lf-binder-instance ho-push lf-binder-default ho-push ;
: ho4-locals ( -- g0 h g1 )
  eq-fu lf-lctx-local made hadd-k nat app nat app fu app lf-lctx-local made
  eq-fu lf-lctx-local made ;
: ho4 ( -- outcome ho0 dep1 dep2 dep3 )
  lf-term-mark >r ho4-locals ho4-params fi-hos r> lf-lctx-drop
  0 lf-param-ho? 1 lf-param-ho-dep? 2 lf-param-ho-dep? 3 lf-param-ho-dep? ;
T{ ho4 lf-lctx-count @ -> outcome-ok true false false true lctx0 }T
\ Whether an earlier parameter's type is a pi is whnf's at least at
\ default transparency (FunInfo.lean:131): fn : Not (a = b), Not a
\ regular definition whose value is a pi, at HAdd's out-parameter
\ position is flagged under reducible transparency too. (The review
\ proposed InvImage r f, whose value is a lambda, no pi.)
: not-run ( -- outcome ho0 dep1 )
  lf-term-mark >r 0 s" Not" cn eqab app lf-lctx-local made
  hadd-k nat app nat app over app lf-binder-instance rot ho-run-x r> lf-lctx-drop ;
T{ ' not-run lf-with-reducible lf-lctx-count @ -> outcome-ok true false lctx0 }T
\ An implicit h whose head isClass? cannot decide (Eq.ndrec, a reducible
\ definition that isClassExpensive? would unfold, not ported; as
\ DecidableEq, which the slice lacks) with fu among its arguments:
\ isInstance's refusal passes on, never read as no flag (the telescope
\ is filled by hand, its types not checked).
T{ lv1 lv1 2 s" Eq.ndrec" cn fu app lf-binder-implicit ho-run lf-lctx-count @
   -> outcome-unsupported false false lctx0 }T
\ isProofQuick through a head's arguments: Eq.refl's type ends in Prop,
\ id's in its type argument (Nat, never zero), HAdd.hAdd's in an outParam.
: id-k ( -- t ) lv1 1 s" id" cn nat app fk app ;
T{ nat refl lf-meta-proof-quick id-k lf-meta-proof-quick fk fx hadd lf-meta-proof-quick
   -> lf-lb-true outcome-ok lf-lb-false outcome-ok lf-lb-false outcome-ok }T
T{ fu fk app lf-meta-proof-quick nat fe lam fk app lf-meta-proof-quick ?h lf-meta-proof-quick
   -> lf-lb-false outcome-ok lf-lb-true outcome-ok lf-lb-false outcome-ok }T
T{ nat eqab tpi lf-meta-prop-quick nat fk eqab let lf-meta-prop-quick fu fk app lf-meta-prop-quick
   -> lf-lb-true outcome-ok lf-lb-true outcome-ok lf-lb-undef outcome-ok }T
\ The tag sets (review F3 of 2026-11-18): a pi or a sort is no proof, a
\ lambda or a sort no proposition; a let and a lambda are passed to their
\ bodies by isProofQuick.
T{ nat nat tpi lf-meta-proof-quick nat lf-meta-proof-quick
   -> lf-lb-false outcome-ok lf-lb-false outcome-ok }T
T{ nat lf-meta-prop-quick nat fk lam lf-meta-prop-quick
   -> lf-lb-false outcome-ok lf-lb-false outcome-ok }T
T{ nat fk fe let lf-meta-proof-quick nat fe lam lf-meta-proof-quick
   -> lf-lb-true outcome-ok lf-lb-true outcome-ok }T
\ evalNat's operations, a table per number of arguments (nat-offset.fs,
\ review F10): each count's table, a known name with a count of no
\ table, and a term with no arguments.
: k-args ( f n -- t ) 0 ?do fk app loop ;
T{ 0 s" Nat.sub" cn 2 k-args no-op 0 s" Sub.sub" cn 4 k-args no-op
   0 s" Pow.pow" cn 5 k-args no-op 0 s" HPow.hPow" cn 6 k-args no-op
   -> 1 2 1 4 5 5 5 6 }T
T{ 0 s" Pow.pow" cn 4 k-args no-op 0 s" Nat.sub" cn 9 k-args no-op
   fk no-op 0 s" Nat.pred" cn 2 k-args no-op -> -1 -1 -1 -1 }T
: lmax ( a b -- l ) lf-level-tag-max lf-level-binary drop ;
: limax ( a b -- l ) lf-level-tag-imax lf-level-binary drop ;
T{ l0 l0 lmax lf-meta-always-zero? lv1 l0 limax lf-meta-always-zero? l0 lv1 lmax lf-meta-always-zero?
   -> true outcome-ok true outcome-ok false outcome-ok }T
\ Lean's == by content: the slice's Nat and Sort 1 against the store's.
: input-nat ( -- t ) s" Nat.succ" menv-decl lf-menv-type lf-term-first@ ;
: input-type ( -- t ) s" Nat" menv-decl lf-menv-type ;
T{ input-nat nat lf-meta-eqv input-type lv1 sort lf-meta-eqv input-type l0 sort lf-meta-eqv
   -> true outcome-ok true outcome-ok false outcome-ok }T
T{ fp 0 proj fp 1 proj lf-meta-eqv -> false outcome-ok }T
\ ctxApprox as configured (review N1 of 2026-11-18): read where it is
\ used, so lf-meta-with's scope sets it and gives it back.
: ctx-on ( -- ) lf-defeq-flags lf-defeq-ctx or lf-defeq-flags! ;
: ctx-off ( -- ) lf-defeq-flags lf-defeq-ctx invert and lf-defeq-flags! ;
T{ ctx-off ' ac-approx? lf-defeq-ctx lf-tr-default lf-meta-with ac-approx? -> true false }T
\ checkAssignment's refusals: an out-of-scope let variable, a variable
\ out of scope inside a beta-redex or under ctxApprox, hasCtxLocals.
T{ ?n xs 0 fl chk rot drop ?n xs 0 nat fj lam fk app
   chk rot drop -> false outcome-unsupported false outcome-unsupported }T
T{ ctx-on ?n xs 0 ?t fj app chk rot drop
   ctx-off ?n xk 1 ?h chk
   -> false outcome-unsupported ?h false outcome-ok }T
T{ ?n xs 0 nat fk fj let chk rot drop -> false outcome-ok }T
\ mkLambdaFVars: an xi in a metavariable's scope (elimMVarDeps) or a let
\ between the xi: not ported.
T{ xk 1 ?n lf-meta-mk-lambda xaj 2 fk lf-meta-mk-lambda
   -> -1 outcome-unsupported -1 outcome-unsupported }T

\ ---- Pins of the fe1c-3 review (2026-11-13).
\ Offsets and values are unsigned cells: 2^63, 2^64 - 1 and sums past
\ 2^63 are values; a sum past 2^64 has no cell (unsupported).
1 62 lshift constant q62
: sum3 ( -- t ) q62 ofnat q62 ofnat hadd q62 ofnat hadd ;
T{ sum3 lf-meta-eval-nat -> q62 3 * true outcome-ok }T
T{ succ ?h q62 ofnat hadd q62 ofnat hadd q62 ofnat hadd app lf-meta-offset
   -> ?h q62 3 * 1+ true outcome-ok }T
T{ own-mark succ ?h app max-n 1+ nlit dq ?h inst max-n ofnat same own-back
   -> true outcome-ok true }T
T{ own-mark succ ?h app -1 nlit dq ?h inst -2 ofnat same own-back -> true outcome-ok true }T
T{ succ ?h 1 63 lshift ofnat hadd app 5 nlit dq ?h free? -> false outcome-ok true }T
T{ -1 nlit 1 nlit nat-add lf-meta-eval-nat -> 0 false outcome-unsupported }T
T{ fk -1 nlit nat-add succ swap app lf-meta-offset nip nip nip -> outcome-unsupported }T
T{ succ fk app -1 nlit nat-add lf-meta-offset nip nip nip -> outcome-unsupported }T
\ evalNat takes HAdd.hAdd only with instHAdd Nat instAddNat.
: inst-x ( -- inst ) l0 1 s" instHAdd" cn nat app fx app ;
T{ inst-x 2 nlit 3 nlit hadd-by lf-meta-eval-nat -> 0 false outcome-ok }T
\ Universe lists: == compares every level; isDefEq pair by pair, false
\ when one list ends first. HAdd.hAdd at two levels: proof irrelevance's
\ isProp of its type now gets its binders' levels through whnfD
\ (outParam, infer.fs, branch s2-tactics), then false, as Lean; a
\ definition with one list too long is unfolded on one side only (lazy
\ delta, S2 merge A: deltaDefinition's level count), then its levels
\ differ: false, as Lean.
: hadd-c ( l -- t ) >r l0 l0 r> 3 s" HAdd.hAdd" cn ;
T{ l0 hadd-c lv1 hadd-c lf-meta-eqv l0 hadd-c lv1 hadd-c dq
   -> false outcome-ok false outcome-ok }T
: prod-c ( l -- t ) >r l0 r> 2 s" Prod.mk" cn ;
T{ l0 prod-c lv1 prod-c dq l0 prod-c l0 1 s" Prod.mk" cn dq -> false outcome-ok false outcome-ok }T
T{ l0 1 s" OfNat.ofNat" cn l0 l0 2 s" OfNat.ofNat" cn dq -> false outcome-ok }T
\ String literals by their text.
: slit ( c-addr u -- t ) lf-str-new made drop ;
T{ s" ab" slit s" ab" slit dq s" ab" slit s" ac" slit dq -> true outcome-ok false outcome-ok }T
T{ s" ab" slit s" ab" slit lf-meta-eqv s" ab" slit s" ac" slit lf-meta-eqv
   -> true outcome-ok false outcome-ok }T
\ ?n =?= n + k: first-order approximation without arguments fails (no
\ unfolding needed), and processAssignment' asks whnf, whose reduceNat?
\ has no value for ?n (withNatValue, S2 merge B): false, as Lean.
T{ ?n ?n fk nat-add dq ?n free? -> false outcome-ok true }T
\ checkAssignment: ?n in an xi's type, in a metavariable's type, through
\ a delayed assignment; ?z's context less j is a prefix of ?n's.
T{ ?n xq 1 fk chk -> fk false outcome-ok }T
\ Each xi's answer counts, not only the last's (review reuse-1a M2).
create xqk 2 cells allot  fq xqk !  fk xqk cell+ !
create xkq 2 cells allot  fk xkq !  fq xkq cell+ !
T{ ?n xqk 2 fk chk ?n xkq 2 fk chk -> fk false outcome-ok fk false outcome-ok }T
T{ ?n xs 0 ?w chk rot drop -> false outcome-ok }T
T{ own-mark ?d ?n 0 lf-mvar-delay ?n xs 0 ?d chk rot drop own-back
   -> outcome-ok false outcome-ok }T
T{ ctx-off ?n xs 1 ?z chk ?n xs 0 ?z chk rot drop
   -> ?z true outcome-ok false outcome-ok }T
\ Under ctxApprox Lean would give ?z a smaller context: not ported.
T{ ctx-on ?n xs 0 ?z chk rot drop ctx-off
   -> false outcome-unsupported }T
\ A stale metavariable, a free variable no longer in the context.
: stale ( -- mvar ) ?n lf-term-first@ ?n lf-term-second@ 1+ lf-mvar-leaf must ;
T{ stale xs 0 fk chk rot drop ?n xs 0 fdead chk rot drop
   -> false outcome-invalid false outcome-invalid }T
\ A stale metavariable inside the value has no context of its own: the
\ empty one stands in (assign-check.fs's ac-view), a sub-prefix of ?n's,
\ so the value passes; the current context in its place, longer than
\ ?n's, would fail it (re-check of batch 11, N2).
T{ ?n xs 0 stale chk rot drop ?n xs 0 succ stale app chk rot drop
   -> true outcome-ok true outcome-ok }T
\ A quasi-pattern (k is in ?t's scope) needs isTypeCorrect: unsupported.
T{ ?t fk app succ fk app lf-defeq-elab lf-defeq-quasi or with-flags
   s" processAssignment (quasi-pattern)" why= -> false outcome-unsupported true }T
\ processAssignment' after a level comparison that failed on a level
\ metavariable (Sort (?u + 1) against Prop: Lean's solve gives undef,
\ then false, LevelDefEq.lean:110-136, no assignment), retried with the
\ whnf of the value (a = b, a Prop again): false, ?M left free, as Lean.
: rec-prop ( -- t ) rec nat l0 sort lam app eqab app nat l0 sort 0 bv lam lam app zero app ;
T{ ?M rec-prop dq ?M free? ?u lf-level-mvar-value -> false outcome-ok true false }T
\ At reducible transparency an implicit argument is compared at implicit
\ (withImplicitConfig), where Nat.add and Nat.mul are delta candidates
\ (lazy delta, S2 merge A: neither constant unfolds, false); at reducible
\ they are not (false).
: refl-of ( name u -- t ) 0 -rot cn refl ;
T{ lf-tr-reducible lf-defeq-mode! s" Nat.add" refl-of s" Nat.mul" refl-of dq
   0 s" Nat.add" cn 0 s" Nat.mul" cn dq lf-tr-default lf-defeq-mode!
   -> false outcome-ok false outcome-ok }T
\ The instance argument of k + x compared at implicit: instHAdd Nat
\ instAddNat unfolds there to its constructor (true); at reducible alone
\ instHAdd stays, against HAdd.mk with fields: structure eta with fields
\ (unsupported; lf-defeq-why names it).
: hadd-mk ( -- inst ) l0 l0 l0 3 s" HAdd.mk" cn nat app nat app nat app
  nat nat l0 1 s" Add.add" cn nat app 0 s" instAddNat" cn app 1 bv app 0 bv app lam lam app ;
: inst-nat ( -- inst ) l0 1 s" instHAdd" cn nat app 0 s" instAddNat" cn app ;
T{ lf-tr-reducible lf-defeq-mode! inst-nat fk fx hadd-by hadd-mk fk fx hadd-by dq
   inst-nat hadd-mk dq lf-tr-default lf-defeq-mode! s" isDefEqEtaStruct (fields)" why=
   -> true outcome-ok false outcome-unsupported true }T
\ isDefEqOffsetNat's matchesInstance (simp batch 2, B2): HAdd.mk's
\ instance is Nat's at instances transparency, so k + 1 by it is an
\ offset on either side (?h := k; 3 against ?h + 1: ?h := 2); one that
\ adds u a is not (false, after lazy delta); 0 against k + 1 false; a
\ side with no offset and no value (u k, x) leaves it undecided.
: hmk1 ( a -- t ) hadd-mk swap 1 ofnat hadd-by ;
: hadd-u ( -- inst ) l0 l0 l0 3 s" HAdd.mk" cn nat app nat app nat app
  nat nat fu 1 bv app lam lam app ;
T{ own-mark fk hmk1 succ ?h app dq ?h inst fk same own-back -> true outcome-ok true }T
T{ own-mark succ ?h app fk hmk1 dq ?h inst fk same own-back clean? -> true outcome-ok true true }T
T{ own-mark 3 nlit ?h hmk1 dq ?h inst 2 ofnat same own-back -> true outcome-ok true }T
T{ hadd-u fk 1 ofnat hadd-by succ fk app dq 0 nlit fk hmk1 dq clean?
   -> false outcome-ok false outcome-ok true }T
T{ succ fk app fx dq 3 nlit fu fk app dq fu fk app 3 nlit dq
   -> false outcome-ok false outcome-ok false outcome-ok }T
\ The activation's cells and frames refused at each room: true or full.
: hmk-pass ( s -- flag outcome ) fk hmk1 swap dq ;
' de-cells sweep-slab-xt !
T{ succ fk app ' hmk-pass slab-sweep swept? -> true }T
' de-frames sweep-slab-xt !
T{ succ fk app ' hmk-pass slab-sweep swept? -> true }T
\ And the term store at each room (room-sweep): matchesInstance's
\ instance and ifNatExpr's Nat made, full or the answer.
fk hmk1 constant fk-hmk1
: hmk-room ( s -- flag outcome ) fk-hmk1 swap dq ;
T{ succ fk app ' hmk-room room-sweep swept? -> true }T
' no-vals sweep-slab-xt !
T{ 2 ofnat 3 ofnat hadd ' eval-pass slab-sweep swept? -> true }T
\ isDefEqMVarSelf: a read-only ?t (one depth deeper) is false even under
\ constApprox.
T{ deeper ?t fk app ?t fx app lf-defeq-elab lf-defeq-const or with-flags
   shallower -> false outcome-ok }T
\ Unification hints: a failure with a definition at the head might match
\ a hint. With data of Init alone (this slice's, elab-init-only?), whose
\ one hint is Not p =?= p -> False, a side whnf makes no Not application
\ has none: false, as Lean (branch s2-tactics); data of another library
\ (its modules counted two here, then put back): unsupported, never false.
: hint-dq ( -- flag outcome )
  lf-tr-reducible lf-defeq-mode! 0 s" Nat.add" cn fk dq lf-tr-default lf-defeq-mode! ;
T{ elab-init-only? hint-dq -> true false outcome-ok }T
T{ 2 elab elab-modules# ! hint-dq 1 elab elab-modules# ! s" tryUnificationHints" why=
   -> false outcome-unsupported true }T
\ A Not side has Init's hint as candidate (review of small tactics 2, B2;
\ simp batch 5 B): tryCandidate checks it at reducible with hints off,
\ under a checkpoint: Not ?p =?= ¬ a = b, then ?p → False =?= s. At
\ reducible, ¬ a = b against Iff (a = b) (a = b), either way round, is
\ false as Lean's (a = b → False =?= Iff .. fails, Iff being an inductive
\ type), with no assignment of ?r left; against a = b → False it is true,
\ either way round; against a = ?r → False true with ?r := b kept, and
\ against a = ?r → True false with ?r's assignment (made by the check of
\ the domains) rolled back; with the data of another library:
\ unsupported.
: red-hint ( t s -- flag outcome ) lf-tr-reducible lf-defeq-mode! dq lf-tr-default lf-defeq-mode! ;
: not-ab ( -- t ) 0 s" Not" cn eqab app ;
: iff-ab ( -- t ) 0 s" Iff" cn eqab app eqab app ;
: eq-r ( -- t ) lv1 1 s" Eq" cn nat app ?r app fa app ;
: iff-r ( -- t ) 0 s" Iff" cn eqab app eq-r app ;
: a=?r ( -- t ) lv1 1 s" Eq" cn nat app fa app ?r app ;
: ab-false ( -- t ) eqab 0 s" False" cn tpi ;
T{ not-ab iff-ab red-hint iff-ab not-ab red-hint -> false outcome-ok false outcome-ok }T
T{ not-ab iff-r red-hint ?r free? -> false outcome-ok true }T
T{ not-ab ab-false red-hint ab-false not-ab red-hint clean? -> true outcome-ok true outcome-ok true }T
T{ own-mark not-ab a=?r 0 s" False" cn tpi red-hint ?r inst fb same own-back
   -> true outcome-ok true }T
T{ not-ab a=?r 0 s" True" cn tpi red-hint ?r free? clean? -> false outcome-ok true true }T
\ Under unificationHints off (lf-meta-no-hints) no hint is tried: false.
T{ lf-defeq-elab lf-meta-no-hints or lf-defeq-flags! not-ab ab-false red-hint
   lf-defeq-elab lf-defeq-flags! -> false outcome-ok }T
T{ 2 elab elab-modules# ! not-ab iff-ab red-hint 1 elab elab-modules# !
   -> false outcome-unsupported }T
\ A constructor at the other side's head is rigid as an inductive type
\ is (Lean: a pi against a constructor application fails, and eta for
\ structures fails on the types; re-check of 2026-12-02, L1).
T{ not-ab 0 s" Nat.zero" cn red-hint -> false outcome-ok }T
\ A whnfR in the hint's check that runs out of budget passes exhaustion
\ on (re-check M1): with budget 3 exhausted, never another answer; each
\ budget from 1 to 6 gives exhaustion or the answer, false.
: hint-budget ( n -- flag outcome )
  lf-meta-budget! not-ab iff-ab red-hint lf-meta-default-budget lf-meta-budget! ;
T{ 3 hint-budget -> false outcome-exhausted }T
: budget-ok? ( n -- flag )
  hint-budget dup outcome-exhausted = if 2drop true else outcome-ok = swap 0= and then ;
T{ 1 budget-ok? 2 budget-ok? 4 budget-ok? 5 budget-ok? 6 budget-ok? -> true true true true true }T
\ The hint key's reduction (DiscrTree's reduceDT) running out of budget
\ passes exhaustion on, never taken as no candidate: with budget 4 it
\ runs out there, for ¬ a = b against Nat.zero and against a = b → False.
: zero-budget ( n -- flag outcome )
  lf-meta-budget! not-ab 0 s" Nat.zero" cn red-hint lf-meta-default-budget lf-meta-budget! ;
: false-budget ( n -- flag outcome )
  lf-meta-budget! not-ab ab-false red-hint lf-meta-default-budget lf-meta-budget! ;
T{ 4 zero-budget 4 false-budget -> false outcome-exhausted false outcome-exhausted }T
\ The hint's candidate under refusals: each heap allocation (heap-sweep),
\ the term store at each room (room-sweep: Not, False, ?p and ?p → False
\ made) and the machine's cells and frames at each size (slab-sweep, the
\ checkpoint's mark among them): true or full, never another answer.
ab-false constant ab-false-t
: hint-pass ( t -- flag outcome ) ab-false-t red-hint ;
T{ not-ab ' hint-pass heap-sweep swept? not-ab ' hint-pass room-sweep swept? -> true true }T
' de-cells sweep-slab-xt !
T{ not-ab ' hint-pass slab-sweep swept? -> true }T
' de-frames sweep-slab-xt !
T{ not-ab ' hint-pass slab-sweep swept? -> true }T
' mv-marks sweep-slab-xt !
T{ not-ab ' hint-pass slab-sweep swept? -> true }T
\ isDefEqProjInst under refusals: k + x against Nat.add k x at instances,
\ each heap allocation and each room of the term store refused in turn
\ while a side unfolds: true or full.
fk fx nat-add constant kx-add
: inst-pass ( t -- flag outcome ) kx-add at-inst ;
T{ fk fx hadd ' inst-pass heap-sweep swept? fk fx hadd ' inst-pass room-sweep swept?
   -> true true }T
\ 26 of Mathlib's 27 hints are keyed at a projection node (Lean's key
\ .proj; tests/front/unif-hints.lean, MF1): a side whose head is one may
\ match a hint, as may one whose head is a definition; a variable's
\ cannot.
: add-proj ( -- t ) 0 s" instAddNat" cn 0 s" Add" projn fk app fk app ;
T{ add-proj de-hint-key? 0 s" Nat.add" cn fk app de-hint-key? fk de-hint-key?
   -> true true false }T
\ Its twin, Nat.rec _ k _ ?o =?= Nat.add with the synthetic opaque ?o
\ read-only (one depth deeper), reaches isDefEqOnFailure stuck on ?o:
\ under isDefEqStuckEx the stuck signal (ExprDefEq.lean:2182) and no
\ hints, else the hints: none for data of Init alone (Nat.add's whnf is
\ no Not application), so false, as Lean (review s1-meta-a M1; branch
\ s2-tactics).
: rec-major ( major -- t ) >r rec nat nat lam app fk app nat nat fk lam lam app r> app ;
: hint-twin ( flags -- flag outcome )
  lf-tr-reducible lf-defeq-mode! deeper ?o rec-major 0 s" Nat.add" cn
  rot with-flags shallower lf-tr-default lf-defeq-mode! ;
T{ lf-defeq-elab lf-defeq-stuck or hint-twin lf-defeq-elab hint-twin
   -> false lf-meta-stuck false outcome-ok }T
\ With data of another library (its modules counted two, then put back)
\ the hints answer unsupported at Nat.add, so the twin shows that the
\ stuck signal skips them, as Lean's throw does: stuck, where the hints
\ alone answer unsupported.
T{ 2 elab elab-modules# ! lf-defeq-elab lf-defeq-stuck or hint-twin lf-defeq-elab hint-twin
   1 elab elab-modules# ! -> false lf-meta-stuck false outcome-unsupported }T
\ synthPending's hook (S1 appendix D; branch s1-synth sets it) on the
\ natural ?r : Nat, whose type might be a class, stuck in the same twin
\ under isDefEqStuckEx: a hook that fills it asks for Lean's retry, not
\ ported (unsupported); one that does not leaves the stuck signal.
: synth-yes ( mvar -- flag outcome ) drop true outcome-ok ;
: synth-no ( mvar -- flag outcome ) drop false outcome-ok ;
: synth-twin ( xt -- flag outcome )
  is lf-meta-synth-pending lf-tr-reducible lf-defeq-mode! deeper ?r rec-major
  0 s" Nat.add" cn lf-defeq-elab lf-defeq-stuck or with-flags shallower
  lf-tr-default lf-defeq-mode! ['] de-synth-later is lf-meta-synth-pending ;
T{ ' synth-yes synth-twin s" unstuckMVar" why= ' synth-no synth-twin
   -> false outcome-unsupported true false lf-meta-stuck }T
\ Inside a hint's check (¬ a = b against D → False, D stuck on a
\ metavariable) synthPending runs (a hook that fills ?r asks for the
\ retry, unstuckMVar: unsupported; one that does not, false) and the
\ stuck signal answers unsupported: Lean's isDefEqAppFallback would
\ catch it (simp batch 5 B).
: rec-false ( mvar -- t ) rec-major 0 s" False" cn tpi ;
: hint-pend ( xt -- flag outcome )
  is lf-meta-synth-pending lf-tr-reducible lf-defeq-mode! deeper not-ab ?r rec-false
  dq shallower lf-tr-default lf-defeq-mode! ['] de-synth-later is lf-meta-synth-pending ;
T{ ' synth-yes hint-pend s" unstuckMVar" why= clean? ' synth-no hint-pend clean?
   -> false outcome-unsupported true true false outcome-ok true }T
\ The hook runs in the activation's configuration (simp batch 6 C): with
\ unificationHints off inside the hint's check (SynthInstance.lean:967
\ keeps it), on outside it (synth-twin's activation).
variable seen-off
: synth-sees ( mvar -- flag outcome )
  drop lf-meta-no-hints lf-meta-flag? seen-off ! false outcome-ok ;
T{ ' synth-sees hint-pend seen-off @ ' synth-sees synth-twin seen-off @
   -> false outcome-ok true false lf-meta-stuck false }T
\ A call that starts with hints off (a synthesis inside a hint's check)
\ has no hint's check of its own: its stuck signal passes on.
T{ lf-defeq-elab lf-defeq-stuck or lf-meta-no-hints or hint-twin -> false lf-meta-stuck }T
: hint-stuck ( -- flag outcome )
  lf-tr-reducible lf-defeq-mode! deeper not-ab ?o rec-false lf-defeq-elab lf-defeq-stuck or
  with-flags shallower lf-tr-default lf-defeq-mode! ;
T{ hint-stuck s" tryUnificationHints (stuck)" why= clean? -> false outcome-unsupported true true }T
\ lf-defeq-why of a hook that refused: its own step (synthPending), or
\ the step of the nested unification that refused (reduceNat?); a hook
\ that answered leaves none.
: synth-nested ( mvar -- flag outcome ) drop pow300 dq ;
T{ ' de-synth-later synth-twin s" synthPending" why= ' synth-nested synth-twin
   s" reduceNat?" why= -> false outcome-unsupported true false outcome-unsupported true }T
\ getFunInfo's kinds come from the declared type: a store binder that
\ the binder table names may be another binder's (the store shares equal
\ nodes), so unsupported, here and through isDefEqArgs.
: imp! ( pi -- pi ) dup 0 lf-binder-implicit lf-pres-binder! drop ;
nat punit tpi imp! mv-natural lf-mvar-new made constant ?imp
T{ ?imp 1 lf-meta-fun-info nip ?imp fk app ?imp fx app dq s" getFunInfoNArgs" why=
   -> outcome-unsupported false outcome-unsupported true }T
\ Nor an input binder: Nat -> Nat made while the store shares nodes is the
\ slice's input node, whose record may be another binder's of the export
\ (review of simp batch 7, M1): unsupported, here and through
\ isDefEqArgs; in a node of its own (?t's type, as an authoring run
\ makes it) explicit.
nat nat tpi constant nat>nat-input
nat>nat-input mv-natural lf-mvar-new made constant ?tin
T{ nat>nat-input lf-term-input? ?tin 1 lf-meta-fun-info nip ?tin fk app ?tin fx app dq ?t 1 lf-meta-fun-info nip
   0 lf-meta-param -> true outcome-unsupported false outcome-unsupported outcome-ok
   lf-binder-default false }T
\ A constructor short of its arguments is no structure eta; a proof
\ argument is skipped (Lean's answer, though e and p.1 differ in type).
T{ fp 0 0 2 s" Prod.mk" cn nat app nat app fa app dq -> false outcome-ok }T
T{ fi fe app fi fp 0 proj app dq -> true outcome-ok }T

\ ---- Lazy delta (S2 merge A, defeq-delta.fs; check_defeq.py compares the
\ same cases with pinned Lean): the answers. One side unfolds (outParam
\ Type, either side); a reducible side (outParam ?n against Nat.add k x
\ assigns ?n); two names: class projections unpacked to the other side's
\ head (packedInstanceOf?), either side, through two of them, with an
\ assignment; one name: two applications by their arguments (tryHeuristic:
\ Nat.add ?n x against Nat.add k x), two constants at other levels both
\ unfolded (false); the side whose unfolding has the other's head (id Nat
\ (Nat.add ?n x) against Nat.add k x); a false answer leaves nothing
\ assigned. Since smart unfolding (S2 merge B) Nat.add k x does not
\ unfold (stuck on x), so these answers no longer tell lazy delta's
\ orders apart: "Lazy delta's order" below pins them.
: outp ( t -- t' ) >r lv1 1 s" outParam" cn r> app ;
: outp2 ( t -- t' ) >r lv2 1 s" outParam" cn r> app ;
: add-add ( a b -- t ) >r >r l0 1 s" Add.add" cn nat app 0 s" instAddNat" cn app r> app r> app ;
: id1 ( t -- t' ) >r lv1 1 s" id" cn nat app r> app ;
: assigns? ( flag outcome mvar t -- flag outcome same? ) >r inst r> same ;
T{ lv1 sort outp2 lv1 sort dq lv1 sort lv1 sort outp2 dq -> true outcome-ok true outcome-ok }T
T{ own-mark ?n outp fk fx nat-add dq ?n fk fx nat-add assigns? own-back clean?
   -> true outcome-ok true true }T
T{ fk fx hadd fk fx add-add dq fk fx add-add fk fx hadd dq fk fx hadd fk fx nat-add dq
   -> true outcome-ok true outcome-ok true outcome-ok }T
T{ own-mark ?n fx hadd fk fx add-add dq ?n fk assigns? own-back clean? -> true outcome-ok true true }T
T{ own-mark ?n fx nat-add fk fx nat-add dq ?n fk assigns? own-back clean?
   -> true outcome-ok true true }T
T{ lv1 1 s" id" cn lv2 1 s" id" cn dq -> false outcome-ok }T
T{ own-mark ?n fx nat-add id1 fk fx nat-add dq ?n fk assigns? own-back clean?
   -> true outcome-ok true true }T
T{ ?n outp nat dq ?n free? clean? nat outp fk dq -> false outcome-ok true true false outcome-ok }T
\ (k + x =?= x + k: Nat.add's smart unfolding is stuck on x, false as Lean;
\ S2 merge B.)
T{ fk fx hadd fx fk hadd dq clean? -> false outcome-ok true }T
\ Fuel: too few steps is exhausted, nothing left assigned; the
\ transparency of the call is back after it.
T{ 4 lf-defeq-fuel! ?n fx hadd fk fx add-add dq ?n free? clean? 0 lf-defeq-fuel!
   -> false outcome-exhausted true true }T
T{ lf-tr-implicit lf-defeq-mode! lv1 sort outp2 lv1 sort dq lf-defeq-mode
   lf-tr-default lf-defeq-mode! -> true outcome-ok lf-tr-implicit }T

\ ---- Lazy delta's order: which side unfolds, in what order, observed as
\ the terms a call unfolds (defeq-delta.fs's lf-delta-unfolded, Meta's
\ delta trace) and the term it assigns. Lean's steps
\ (ExprDefEq.lean:1632-1849), each pair as pinned Lean 4.35.0's
\ trace.Meta.isDefEq.delta showed it (run by hand, 2026-11-20; not part
\ of check_defeq.py): tryHeuristic compares id ?n against
\ id k by their arguments (a metavariable on a side), unfolding nothing,
\ and Nat.pred x against Nat.pred (id x) (a non-trivial definition):
\ only id x unfolds (unfoldRight id); unfoldComparingHeadsDefEq unfolds
\ id (Nat.pred ?n) alone, whose unfolding has Nat.pred k's head
\ (unfoldLeft id), never Nat.pred k; packedInstanceOf? unpacks k + x on
\ the left (unfoldLeft HAdd.hAdd: one unfolding), never Add.add k x;
\ unfoldReducibleDefEq unfolds the reducible outParam ?ty alone, on
\ either side (unfoldLeft, unfoldRight outParam), so ?ty := id Type Nat,
\ as Lean (unfolding id Type Nat too would assign Nat).
create unfolds 4 cells allot  variable #unfolds
: note-unfold ( e -- )
  #unfolds @ 4 < if #unfolds @ cells unfolds + ! else drop then 1 #unfolds +! ;
: traced ( t s -- flag outcome )
  0 #unfolds ! action-of lf-delta-unfolded >r ['] note-unfold is lf-delta-unfolded
  dq r> is lf-delta-unfolded ;
: unfolded ( i -- e ) cells unfolds + @ ;
: once? ( e -- flag ) #unfolds @ 1 = swap 0 unfolded same and ;
: pred ( t -- t' ) >r 0 s" Nat.pred" cn r> app ;
: id-type ( -- t ) lv2 1 s" id" cn lv1 sort app nat app ;
lv1 sort mv-natural lf-mvar-new made constant ?ty
T{ own-mark ?n id1 fk id1 traced ?n fk assigns? #unfolds @ own-back -> true outcome-ok true 0 }T
T{ fx pred fx id1 pred traced fx id1 once? -> true outcome-ok true }T
T{ own-mark ?n pred id1 fk pred traced ?n fk assigns? ?n pred id1 once? own-back
   -> true outcome-ok true true }T
T{ fk fx hadd fk fx add-add traced fk fx hadd once? -> true outcome-ok true }T
T{ own-mark ?n fx hadd fk fx add-add traced ?n fx hadd once? own-back -> true outcome-ok true }T
T{ own-mark ?ty outp id-type traced ?ty id-type assigns? ?ty outp once? own-back
   -> true outcome-ok true true }T
T{ own-mark id-type ?ty outp traced ?ty id-type assigns? ?ty outp once? own-back
   -> true outcome-ok true true }T
T{ clean? ?ty free? -> true true }T
\ unfoldDefEq without metavariables (ExprDefEq.lean:1748-1767): the side
\ of the greater definitional height unfolds first (ReducibilityHints.lt:
\ Nat.pred, 2, before id, 1), on either side, then the other: id x against
\ Nat.pred (Nat.succ x) unfolds Nat.pred (Nat.succ x), then id x (pinned
\ Lean's trace: unfoldRight Nat.pred, then unfoldLeft id; the sides
\ swapped, unfoldLeft Nat.pred, then unfoldRight id). After both sides
\ unfold, unfoldComparingHeadsDefEq (1726-1745) compares the left side as
\ it is with the right side's unfolding when that has the left side's
\ head: Function.comp (id Nat) (Nat.add k) x unfolds to id (Nat.add k x),
\ which is the left side itself, so two unfoldings (Lean: unfoldRight
\ Function.comp alone); comparing the two unfoldings would unfold id a
\ third time. Every answer is true either way (run by hand with pinned
\ Lean 4.35.0, 2026-11-20).
: twice? ( e0 e1 -- flag )
  1 unfolded same swap 0 unfolded same and #unfolds @ 2 = and ;
: succ-pred ( -- t ) succ fx app pred ;
: comp-id-add ( -- t )
  lv1 lv1 lv1 3 s" Function.comp" cn nat app nat app nat app
  lv1 1 s" id" cn nat app app 0 s" Nat.add" cn fk app app fx app ;
T{ fx id1 succ-pred traced succ-pred fx id1 twice? -> true outcome-ok true }T
T{ succ-pred fx id1 traced succ-pred fx id1 twice? -> true outcome-ok true }T
T{ fk fx nat-add id1 comp-id-add traced fk fx nat-add id1 comp-id-add twice?
   -> true outcome-ok true }T
T{ clean? -> true }T

\ ---- Resources: each allocation refused in turn gives full or the
\ answer, and leaves nothing behind.
: refused ( t s k -- flag outcome ) heap-refusals ! dq 0 heap-refusals ! ;
: offset-pair ( -- t s ) succ ?h app succ succ fk app app ;
: eta-pair ( -- t s ) nat ?t 0 bv app lam succ ;
variable fulls  variable pair-xt
: answer-sound? ( flag outcome -- ok? )
  dup outcome-full = if 2drop 1 fulls +! true else outcome-ok = and then ;
\ The k-th allocation refused: full or the true answer; once the test's
\ mark is rolled back, no mark, no depth and ?h and ?t free.
: refusal-sound? ( k -- flag )
  own-mark >r pair-xt @ execute r> refused answer-sound? own-back
  clean? and ?h free? and ?t free? and ;
: refusals-sound? ( xt -- flag )
  pair-xt ! 0 fulls ! true 300 1 do i refusal-sound? and loop ;
\ Through isDefEqArgs, under binders, and an assignment abstracted over
\ j (mkLambdaFVars): every path that allocates.
: args-pair ( -- t s ) fu ?h app fu fk app ;
: lam-pair ( -- t s ) nat ?t 0 bv app lam nat succ 0 bv app lam ;
: abs-pair ( -- t s ) ?t fj app succ fk fj nat-add app ;
T{ ' offset-pair refusals-sound? fulls @ 0> -> true true }T
T{ ' eta-pair refusals-sound? fulls @ 0> -> true true }T
T{ ' args-pair refusals-sound? fulls @ 0> -> true true }T
T{ ' lam-pair refusals-sound? fulls @ 0> -> true true }T
T{ ' abs-pair refusals-sound? fulls @ 0> -> true true }T
\ Through lazy delta: unfolding, whnfCore and the unpacked instance.
: delta-pair ( -- t s ) ?h fx hadd fk fx add-add ;
T{ ' delta-pair refusals-sound? fulls @ 0> -> true true }T
T{ own-mark args-pair dq own-back own-mark lam-pair dq own-back own-mark abs-pair dq own-back
   -> true outcome-ok true outcome-ok true outcome-ok }T
\ A rebuilt binder keeps its name and kind, or the call answers full
\ (instantiateMVars and instantiate1 copy the binder table's entry). The
\ new binder node is the first one past the table's room, so its entry
\ needs the heap, which each scan refuses in turn.
nat ?h tpi imp! constant pi-h
nat 1 bv tpi imp! constant pi-1
424242 nlit constant v1  434343 nlit constant v2
variable filler  5000000 filler !
: next-held? ( -- flag ) lf-term-base lf-term-count @ + lf-pres-held? ;
: to-edge ( -- ) begin next-held? while filler @ nlit drop 1 filler +! repeat ;
: implicit? ( t -- flag ) lf-pres-binder@ if nip lf-binder-implicit = else false then ;
: kept? ( t outcome -- flag )
  dup outcome-full = if 2drop true else ok? swap implicit? and then ;
: refused-inst ( k -- t outcome )
  own-mark ?h v1 lf-mvar-assign drop heap-refusals ! pi-h lf-instantiate-mvars
  0 heap-refusals ! own-back ;
: refused-i1 ( k -- t outcome )
  heap-refusals ! pi-1 v2 lf-meta-instantiate1 0 heap-refusals ! ;
: copies-sound? ( xt -- flag ) to-edge true 300 1 do i 2 pick execute kept? and loop nip ;
T{ ' refused-inst copies-sound? ' refused-i1 copies-sound? -> true true }T
T{ 0 refused-inst drop implicit? 0 refused-i1 drop implicit? clean? -> true true true }T
T{ own-mark offset-pair dq ?h free? own-back -> true outcome-ok false }T
\ A call frees what it allocates (its slabs keep their room).
T{ own-mark live-blocks @ offset-pair dq 2drop live-blocks @ = own-back clean? -> true true }T
\ The fed input as loading left it (S1 §1, trust point 3).
T{ lf-input-intact? -> true }T

\ kabstract's heads (review C3 of 2026-11-18): a literal by its value, as
\ Lean's HeadIndex .lit, also when the store shares no node (authoring
\ runs); a string by its text.
require ../../src/front/kabstract.fs
false lf-term-sharing!
: lit-of ( u -- t ) lf-hterm-cell 0= abort" lit" drop ;
: heads-apart ( t1 t2 -- same? apart? ) 2dup <> >r kab-heads= r> ;
T{ 2 lit-of 2 lit-of heads-apart 2 lit-of 3 lit-of kab-heads= -> true true false }T
T{ s" ab" slit s" ab" slit heads-apart s" ab" slit s" b" slit kab-heads=
   -> true true false }T
\ Every Sort is one head, HeadIndex .sort (review F2 of 2026-11-18): two
\ symbolic Sorts in nodes of their own, a concrete one against a symbolic
\ one, and Prop against Type; no Sort is a literal's or a pi's head.
: ssort ( level -- t ) lf-term-symbolic-sort 0= abort" sort" ;
: csort ( level -- t ) lf-term-sort 0= abort" sort" ;
T{ 0 ssort 0 ssort heads-apart 0 csort 0 ssort kab-heads= 0 ssort 0 csort kab-heads=
   -> true true true true }T
T{ 0 csort 1 csort heads-apart 0 csort 0 lit-of kab-heads= 2 lit-of 1 ssort kab-heads=
   -> true true false false }T
true lf-term-sharing!

\ simpAssignmentArg follows a let variable to its value (plan S3a moved
\ the let test to meta-spine.fs's lf-meta-let-fvar?): ?t gj =?= Nat.succ j
\ with gj := j is ?t j's pattern, ?t := Nat.succ (eta), as for ?t j above.
nat fj lf-lctx-let made in-view constant fgj
T{ own-mark ?t fgj app succ fj app dq ?t inst succ = own-back -> true outcome-ok true }T

\ mkLambdaFVars's refusals keep the caller's cells (review of
\ cleanup-families-3, H1): a binder whose type is a beta-redex,
\ (fun a : Type => a -> a) Nat, swept over every room for new terms. The
\ first run has no room for its type's head-beta; every refusal ends full
\ with the cell under the call in place.
lv1 sort 0 bv 1 bv tpi lam nat app lf-lctx-local made constant fbeta
create xbeta 1 cells allot  fbeta xbeta !
: lam-beta ( e -- lam outcome ) >r xbeta 1 r> lf-meta-mk-lambda ;
T{ 55 fk ' lam-beta room-sweep swept? -> 55 true }T

\ isDefEqEtaStruct's test of a constructor's inductive (de-induct-nonrec?,
\ isStructureLike; review of cleanup-families-3, L2): Prod.mk's is a
\ structure; with the inductive named in Prod.mk's record one that no
\ declaration has (data no export gives, put back after), false.
: prod-mk ( -- t ) l0 l0 2 s" Prod.mk" cn ;
: induct-at ( -- addr ) prod-mk lf-meta-const-decl drop lf-menv-data lf-ict-induct cells + ;
0 s" NoSuchStructure" lf-name-str drop constant nowhere
: nonrec-nowhere? ( -- flag )
  induct-at @ >r nowhere induct-at ! prod-mk de-induct-nonrec? r> induct-at ! ;
T{ prod-mk de-induct-nonrec? nonrec-nowhere? prod-mk de-induct-nonrec? -> true false true }T

\ isDefEqBinding's saved term mark and view (de-bind-save, lf-term-mark)
\ refused at each room of the machine's cells (slab-sweep): fun x => x
\ against fun x => (fun y => y) x, true, or full, never another answer.
: bind-pass ( s -- flag outcome ) nat 0 bv lam swap dq ;
' de-cells sweep-slab-xt !
T{ nat nat 0 bv lam 0 bv app lam ' bind-pass slab-sweep swept? -> true }T

\ ---- isDefEqProj (simp batch 2, B1; ExprDefEq.lean:2244-2322;
\ check_defeq.py compares these answers with pinned Lean's). Two
\ projections of one structure and field, by isDefEqProjDelta: one side
\ unfolds (id); both unfold and tryReduceProjs compares the fields alone
\ (true and its false twin); tryHeuristic assigns ?n (and its false
\ twin, nothing left assigned); another field or structure false; at
\ reducible id stays (false) but a class's projections are compared at
\ implicit transparency (withImplicitConfig: instAddNat unfolds, true).
: pr0 ( e -- t ) 0 proj ;
: idp ( e -- t ) >r lv1 1 s" id" cn l0 l0 2 s" Prod" cn nat app nat app app r> app ;
: spr ( e -- t ) 0 s" String.Pos.Raw" projn ;
: add0 ( e -- t ) 0 s" Add" projn ;
: inst-add ( -- t ) 0 s" instAddNat" cn ;
: id-add ( -- t ) lv1 1 s" id" cn l0 1 s" Add" cn nat app app inst-add app ;
: at-red ( t s -- flag outcome ) lf-tr-reducible lf-defeq-mode! dq lf-tr-default lf-defeq-mode! ;
0 s" Fin" cn 256 nlit app anon constant fv8
clean-here   \ since the let and the locals made above
T{ fp pr0 fp idp pr0 dq fa fb pair idp pr0 fa fk pair idp pr0 dq
   -> true outcome-ok true outcome-ok }T
T{ fa fb pair idp pr0 fk fb pair idp pr0 dq fp pr0 fp 1 proj dq fp pr0 fspr spr dq
   -> false outcome-ok false outcome-ok false outcome-ok }T
T{ fp pr0 fp spr dq -> false outcome-ok }T
T{ own-mark fa ?n pair idp pr0 fa fb pair idp pr0 dq ?n fb assigns? own-back clean?
   -> true outcome-ok true true }T
T{ fa ?n pair idp pr0 fb fb pair idp pr0 dq ?n free? clean? -> false outcome-ok true true }T
T{ fp pr0 fp idp pr0 at-red inst-add add0 id-add add0 at-red -> false outcome-ok true outcome-ok }T
\ Unsupported: under isDefEqStuckEx (type class resolution not told
\ apart); without defeq-delta.fs's isDefEqProjDelta (the deferred word
\ put back); projectCore? of a string literal (id String "ab" unfolded);
\ tryReduceProjs comparing Prod.mk a b with p (structure eta with fields).
: under-stuck ( t s -- flag outcome ) lf-defeq-elab lf-defeq-stuck or with-flags ;
: no-delta ( t s -- flag outcome )
  ['] de-proj-delta-none is de-proj-delta-x dq ['] dd-proj-delta is de-proj-delta-x ;
: id-str ( e -- t ) >r lv1 1 s" id" cn 0 s" String" cn app r> app ;
: str0 ( e -- t ) 0 s" String" projn ;
T{ fp pr0 fp idp pr0 under-stuck s" isDefEqProj (inTypeClassResolution)" why=
   -> false outcome-unsupported true }T
T{ fp pr0 fp idp pr0 no-delta s" isDefEqProjDelta (not loaded)" why= fp pr0 fp idp pr0 dq
   -> false outcome-unsupported true true outcome-ok }T
T{ s" ab" slit id-str str0 fstr str0 dq s" projectCore? (a string literal)" why=
   -> false outcome-unsupported true }T
\ (Both unfolded, the literals differ at once: isDefEqQuick false, then
\ tryReduceProjs.)
T{ s" ab" slit id-str str0 s" cd" slit id-str str0 dq s" projectCore? (a string literal)" why=
   -> false outcome-unsupported true }T
T{ fa fb pair idp pr0 fp pr0 dq s" isDefEqEtaStruct (fields)" why= clean?
   -> false outcome-unsupported true true }T
\ isDefEqSingleton: field 0 of String.Pos.Raw (one field) against k
\ assigns ?l := String.Pos.Raw.mk k, either side; one depth deeper ?l is
\ not assignable, and a free variable's field is no metavariable (false,
\ the hook of synthPending answering false: none is loaded); a class
\ (Add: ?ia's field against Nat.add) is never one; Prod has two fields;
\ a Nat (not String.Pos.Raw), a Nat projected as a structure and a name
\ without a declaration are malformed. With a parameter: ?bv : BitVec 8
\ against v : Fin 256 assigns ?bv := BitVec.ofFin 8 v (the type's
\ arguments, then v).
: spr-mk ( v -- t ) >r 0 s" String.Pos.Raw.mk" cn r> app ;
: no-synth ( t s -- flag outcome )
  ['] synth-no is lf-meta-synth-pending dq ['] de-synth-later is lf-meta-synth-pending ;
l0 1 s" Add" cn nat app mv-natural lf-mvar-new made constant ?ia
0 s" BitVec" cn 8 nlit app mv-natural lf-mvar-new made constant ?bv
: bv0 ( e -- t ) 0 s" BitVec" projn ;
: of-fin ( v -- t ) >r 0 s" BitVec.ofFin" cn 8 nlit app r> app ;
T{ own-mark ?l spr fk dq ?l fk spr-mk assigns? own-back clean? -> true outcome-ok true true }T
T{ own-mark fk ?l spr dq ?l fk spr-mk assigns? own-back clean? -> true outcome-ok true true }T
T{ deeper ?l spr fk no-synth shallower fspr spr fk no-synth ?l free?
   -> false outcome-ok false outcome-ok true }T
T{ ?ia add0 0 s" Nat.add" cn no-synth ?ia free? fp pr0 fa dq -> false outcome-ok true false outcome-ok }T
T{ own-mark ?bv bv0 fv8 dq ?bv fv8 of-fin assigns? own-back clean? -> true outcome-ok true true }T
\ getNonRecStructureCtor? with one field: none for Nat (no structure),
\ a name without a declaration or Prod (two fields); String.Pos.Raw.mk.
: ctor-of ( c-addr u -- ctor|0 ) menv-name de-single-ctor ;
T{ s" Nat" ctor-of nowhere de-single-ctor s" Prod" ctor-of s" String.Pos.Raw" ctor-of 0<>
   -> 0 0 0 true }T
T{ fk spr fx dq fk 0 s" Nat" projn fx dq fk 0 s" LeanForthNone" projn fx dq
   -> false outcome-invalid false outcome-invalid false outcome-invalid }T
\ The term store refused at each room (room-sweep) while ?l := String.Pos.Raw.mk k
\ is made: full or true, nothing left assigned.
?l spr constant ?l-spr
: single-room ( s -- flag outcome ) own-mark ?l-spr swap dq own-back ;
T{ fk ' single-room room-sweep swept? ?l free? -> true true }T
\ And the Meta budget at each size (its inferType and whnf spend it):
\ exhausted or true, nothing left assigned.
variable exhausts
: spent-sound? ( flag outcome -- ok? )
  dup outcome-exhausted = if 2drop 1 exhausts +! true else outcome-ok = and then ;
: single-budget ( k -- ok? )
  lf-meta-budget! own-mark ?l-spr fk dq own-back lf-meta-default-budget lf-meta-budget!
  spent-sound? ;
: budgets-sound? ( -- flag ) 0 exhausts ! true 80 1 do i single-budget and loop ;
T{ budgets-sound? exhausts @ 0> ?l free? -> true true true }T
\ With the type's arguments (?bv := BitVec.ofFin 8 v): the term store and
\ the constant references at each room, full or true.
?bv 0 s" BitVec" projn constant ?bv-0
: bv-room ( s -- flag outcome ) own-mark ?bv-0 swap dq own-back ;
T{ fv8 ' bv-room room-sweep swept? ?bv free? -> true true }T
' lf-crefs sweep-store-xt !
T{ fv8 ' bv-room room-sweep swept? ?bv free? -> true true }T
' lf-terms sweep-store-xt !
\ isDefEqStringLit (a string literal against String.ofList cs, not
\ ported): unsupported, either side.
: of-list ( -- t ) 0 s" String.ofList" cn fk app ;
T{ s" ab" slit of-list at-red s" isDefEqStringLit" why= of-list s" ab" slit at-red
   s" isDefEqStringLit" why= -> false outcome-unsupported true false outcome-unsupported true }T
\ Fuel: isDefEqDeltaStep spends a step of the call's fuel.
T{ 4 lf-defeq-fuel! fa fb pair idp pr0 fa fk pair idp pr0 dq 0 lf-defeq-fuel!
   -> false outcome-exhausted }T
\ Resources: each heap allocation refused in turn (unfolding, the
\ structures' projections, String.Pos.Raw.mk k), and each room of the
\ machine's frames (each activation's call): full or the answer, nothing
\ left behind.
: heur-pair ( -- t s ) fa ?h pair idp pr0 fa fb pair idp pr0 ;
: reduce-pair ( -- t s ) fa fb pair idp pr0 fa fk pair idp pr0 ;
: single-pair ( -- t s ) ?l spr fk ;
: bv-pair ( -- t s ) ?bv bv0 fv8 ;
T{ ' heur-pair refusals-sound? fulls @ 0> ' reduce-pair refusals-sound? fulls @ 0>
   -> true true true true }T
T{ ' single-pair refusals-sound? fulls @ 0> ?l free? ' bv-pair refusals-sound? fulls @ 0>
   -> true true true true true }T
: reduce-pass ( s -- flag outcome ) fa fb pair idp pr0 swap dq ;
' de-frames sweep-slab-xt !
T{ fa fk pair idp pr0 ' reduce-pass slab-sweep swept? -> true }T

\ ---- The branches simp batch 2's other cases leave unrun (its coverage
\ closing, simp-match-cover); Lean's answers read from ExprDefEq.lean.
\ isOffset?'s matchesInstance (one depth deeper) leaves ?hi free: k + 1
\ (by ?hi) against Nat.succ k stays unsupported as above.
T{ own-mark fk 1 ofnat ?hi hadd-i succ fk app dq ?hi free? own-back
   -> false outcome-unsupported true }T
\ isDefEqSingleton whnfs s's type at the call's transparency (inferType
\ runs at default or above): at reducible a type only default unfolds
\ has no constant S at its head, false (sTypeFn.isConstOf, 2314): id Type
\ String.Pos.Raw (head id) and (id (Type × Type) (String.Pos.Raw,
\ Nat)).1 (a projection at its head); the store refused at each room
\ (room-sweep) while s's type is inferred and whnf'd: full or false.
: spr-ty ( -- t ) 0 s" String.Pos.Raw" cn ;
: id-spr-ty ( -- t ) lv2 1 s" id" cn lv1 sort app spr-ty app ;
: types-pair ( -- t ) lv1 lv1 2 s" Prod.mk" cn lv1 sort app lv1 sort app spr-ty app nat app ;
: id-types ( -- t ) lv2 1 s" id" cn lv1 lv1 2 s" Prod" cn lv1 sort app lv1 sort app app ;
id-spr-ty anon constant fid-spr
id-types types-pair app pr0 anon constant fpr-spr
clean-here   \ since the locals made above
T{ fid-spr spr fk at-red fpr-spr spr fk at-red -> false outcome-ok false outcome-ok }T
\ So ?sx : id Type String.Pos.Raw is assigned String.Pos.Raw.mk k at
\ default, never at reducible (synthPending's hook answering false).
id-spr-ty mv-natural lf-mvar-new made constant ?sx
: red-no-synth ( t s -- flag outcome )
  ['] synth-no is lf-meta-synth-pending at-red ['] de-synth-later is lf-meta-synth-pending ;
T{ ?sx spr fk red-no-synth ?sx free? own-mark ?sx spr fk dq ?sx free? own-back
   -> false outcome-ok true true outcome-ok false }T
lv1 1 s" id" cn id-spr-ty app fid-spr app spr constant id-fid-0
: fid-room ( s -- flag outcome ) id-fid-0 swap at-red ;
T{ fk ' fid-room room-sweep swept? -> true }T
\ projectCore? of a constructor short of the field (Lean's none, 537):
\ an ill-typed pair inference lets through (inferType checks no
\ argument), Prod.mk Nat Nat a as id's argument; tryReduceProjs then
\ compares the structures, false.
: pmk ( a -- t ) >r l0 l0 2 s" Prod.mk" cn nat app nat app r> app ;
T{ fa pmk idp 1 proj fb pmk idp 1 proj dq -> false outcome-ok }T
\ A head no declaration names (getUnfoldableConst? throws): invalid,
\ in isDefEqDelta's stand-in when defeq-delta.fs is not loaded (either
\ side) and when isDefEqProjDelta meets it after id unfolds.
: no-dd ( t s -- flag outcome ) ['] de-delta-none is de-delta-x dq ['] dd-delta is de-delta-x ;
T{ fk unk no-dd unk fk no-dd unk idp pr0 fp pr0 dq
   -> false outcome-invalid false outcome-invalid false outcome-invalid }T
\ mvars.fs refuses ?d := k, ?d delayed-assigned: unsupported, never false.
T{ own-mark ?d ?n 0 lf-mvar-delay ?d fk dq s" assign (refused)" why= own-back
   -> outcome-ok false outcome-unsupported true }T
\ An instance-typed ?hi against a let on whose spine a metavariable is
\ (not ported): unsupported, before the types are compared.
T{ own-mark ?hi lf-mvar-mark-inst ?hi nat fk ?t 0 bv app let dq
   s" checkTypesAndAssign (a let)" why= own-back ?hi lf-mvar-inst?
   -> outcome-ok false outcome-unsupported true false }T
\ foApprox head-beta reduces v: ?t (k + 1) against (fun x => x + 1) (k + 1)
\ assigns ?t := Nat.succ; the store refused at each room, full or true.
?t succ fk app app constant fo-t
nat succ 0 bv app lam succ fk app app constant fo-v
T{ own-mark fo-t fo-v dq ?t inst succ same own-back -> true outcome-ok true }T
: fo-room ( s -- flag outcome ) own-mark fo-t swap dq own-back ;
T{ fo-v ' fo-room room-sweep swept? ?t free? -> true true }T
\ isDefEqDeltaStep's ranks (2214-2226): id against Function.comp (one
\ height, two names: unfoldBoth), true; id (1) against absurd (2): absurd
\ unfolds (.gt), then id, and the structures differ, false.
: prod-nn ( -- t ) l0 l0 2 s" Prod" cn nat app nat app ;
: id-nn ( -- t ) lv1 1 s" id" cn prod-nn app ;
: comp-id ( e -- t )
  >r lv1 lv1 lv1 3 s" Function.comp" cn prod-nn app prod-nn app prod-nn app
  id-nn app id-nn app r> app ;
0 s" Not" cn eqab app anon constant fne
: absurd-p ( -- t ) lv1 1 s" absurd" cn eqab app prod-nn app fe app fne app ;
T{ fp idp pr0 fp comp-id pr0 dq fp idp pr0 absurd-p pr0 dq -> true outcome-ok false outcome-ok }T
T{ fp idp pr0 absurd-p pr0 traced 2drop 0 unfolded absurd-p same -> true }T
\ A candidate that does not unfold (smart unfolding stuck on a variable:
\ List.toByteArray.loop l b): on the left, the right, both (2211-2231,
\ unknown), tryReduceProjs compares the structures, false.
0 s" ByteArray" cn anon constant fba
: list8 ( -- t ) l0 1 s" List" cn 0 s" UInt8" cn app ;
list8 anon constant fl8  list8 anon constant fl9
: loop8 ( l -- t ) >r 0 s" List.toByteArray.loop" cn r> app fba app 0 s" ByteArray" projn ;
: ba0 ( e -- t ) 0 s" ByteArray" projn ;
T{ fl8 loop8 fba ba0 dq fba ba0 fl8 loop8 dq fl8 loop8 fl9 loop8 dq
   -> false outcome-ok false outcome-ok false outcome-ok }T
\ whnfCore of an unfolding (ite's Decidable.casesOn, an auxiliary
\ recursor) with the store refused at each room, on either side: full
\ or false.
0 s" Decidable" cn eqab app anon constant fdec
clean-here   \ since the locals made above
lv1 1 s" ite" cn prod-nn app eqab app fdec app fp app fp app pr0 constant ite-0
fp idp pr0 constant id-0
T{ ite-0 id-0 dq id-0 ite-0 dq -> false outcome-ok false outcome-ok }T
: ite-left ( s -- flag outcome ) ite-0 swap dq ;
: ite-right ( s -- flag outcome ) id-0 swap dq ;
T{ id-0 ' ite-left room-sweep swept? ite-0 ' ite-right room-sweep swept? -> true true }T
\ Fuel at each size through isSimple's walk (Nat.pred x against
\ Nat.pred (id x)) and isDefEqProjDelta's steps: exhausted or true.
variable fuel-xt
: fuel-ok? ( n -- ok? ) lf-defeq-fuel! fuel-xt @ execute dq 0 lf-defeq-fuel! spent-sound? ;
: fuels-sound? ( xt -- flag ) fuel-xt ! 0 exhausts ! true 30 1 do i fuel-ok? and loop ;
: pred-pair ( -- t s ) fx pred fx id1 pred ;
T{ ' pred-pair fuels-sound? exhausts @ 0> ' reduce-pair fuels-sound? exhausts @ 0>
   -> true true true true }T
\ The size checks simp batch 2 left unrun (simp-match-final); Lean's
\ answers read from ExprDefEq.lean. unfoldBothDefEq's last arm (1713):
\ one name at both heads, a constant against an application, false
\ (dd-same); isDefEqArgs' sizes (425): Prod Nat against Prod Nat Nat,
\ no delta candidate, isDefEqApp false (de-args); isDefEqMVarSelf's
\ sizes (1954): ?t k against ?t, either way, false, ?t left free
\ (de-mvar-self).
: id-1 ( -- t ) lv1 1 s" id" cn ;
: prod-n ( -- t ) l0 l0 2 s" Prod" cn nat app ;
T{ id-1 id-1 nat app dq id-1 nat app id-1 dq -> false outcome-ok false outcome-ok }T
T{ prod-n prod-nn dq prod-nn prod-n dq -> false outcome-ok false outcome-ok }T
T{ own-mark ?t fk app ?t dq ?t ?t fk app dq ?t free? own-back
   -> false outcome-ok false outcome-ok true }T
\ no-name's refusal (nat-offset.fs): the name query's slab given back
\ before each run, so that its first claim allocates, and each heap
\ allocation refused in turn: Nat's constant (lf-meta-nat) or full.
: meta-nat ( e -- t outcome ) drop lf-meta-nat ;
: query-anew ( -- ) lf-name-query-cells sweep-slab-anew ;
T{ ' query-anew sweep-slabs-xt ! fk ' meta-nat heap-sweep ' noop sweep-slabs-xt ! swept?
   -> true }T
T{ clean? -> true }T

\ ---- isDefEqNat (simp batch 4, N; ExprDefEq.lean:237-249) and
\ reduceNat? alone (whnf.fs, lf-meta-reduce-nat?). check_defeq.py
\ compares the twins with pinned Lean.
: rn? ( e -- e' flag outcome ) lf-meta-reduce-nat? ;
: lit? ( e flag outcome -- n flag outcome ) rot lf-lit-cell -rot ;
: b-true ( -- t ) 0 s" Bool.true" cn ;
\ reduceNat?: Nat.succ, a binary operation, Nat.beq's Bool; an argument
\ put in whnf first (Nat.add 2 3, Nat.zero); none (e itself) for a free
\ variable or a metavariable in either argument, the second left alone
\ when the first has none; 2 ^ 300 unsupported; no term invalid.
T{ succ 7 nlit app rn? lit? 5 nlit 2 nlit s" Nat.sub" nat-op rn? lit?
   -> 8 true outcome-ok 3 true outcome-ok }T
T{ 3 nlit 3 nlit s" Nat.beq" nat-op rn? rot b-true = -rot -> true true outcome-ok }T
T{ succ 2 nlit 3 nlit nat-add app rn? lit? succ zero app rn? lit? -> 6 true outcome-ok 1 true outcome-ok }T
T{ succ fk app dup rn? 2swap = -rot -> true false outcome-ok }T
T{ succ ?r app dup rn? 2swap = -rot -> true false outcome-ok }T
T{ fk 2 nlit nat-add dup rn? 2swap = -rot 2 nlit fk nat-add dup rn? 2swap = -rot
   -> true false outcome-ok true false outcome-ok }T
T{ 2 nlit 300 nlit nat-pow rn? -1 lf-meta-reduce-nat?
   -> -1 false outcome-unsupported -1 false outcome-invalid }T
\ An argument whose whnf fails (2 ^ 300 as Nat.succ's argument, as the
\ first or the second of Nat.add's) passes the failure on.
: p300 ( -- t ) 2 nlit 300 nlit nat-pow ;
T{ succ p300 app rn? p300 2 nlit nat-add rn? 2 nlit p300 nat-add rn?
   -> -1 false outcome-unsupported -1 false outcome-unsupported -1 false outcome-unsupported }T
\ withNatValue's test before whnf: (fun x => 3) k holds a free variable,
\ so none, though its whnf is 3.
T{ succ nat 3 nlit lam fk app app dup rn? 2swap = -rot -> true false outcome-ok }T
\ lf-meta-nat-shape?: Nat.succ of one argument, an operation of two;
\ Nat.succ of two, a free variable, Nat.pred (no operation) none.
T{ succ fk app lf-meta-nat-shape? fk fk nat-add lf-meta-nat-shape? -> true true }T
T{ succ fk app fk app lf-meta-nat-shape? fk lf-meta-nat-shape? fk pred lf-meta-nat-shape?
   -> false false false }T
\ hasFVar or hasMVar (de-open?): a free variable, a metavariable, a
\ level metavariable in a Sort or a constant's universe arguments, deep
\ in an application; none in closed terms.
T{ fk de-open? succ ?r app de-open? lvu sort de-open? lvu 1 s" PUnit" cn de-open?
   -> true true true true }T
T{ nat de-open? succ 3 nlit app de-open? lv1 1 s" PUnit" cn de-open? lv1 sort de-open?
   -> false false false false }T
\ The shared words alone (review simp-b4 B1): lf-meta-has-mvar-fvar? and
\ lf-meta-open? both see a metavariable below an annotation, as Lean's
\ mdata carries its child's hasExprMVar (Expr.lean 478-480) and
\ withNatValue's a.hasExprMVar || a.hasFVar reads it (Meta/WHNF.lean 980;
\ lf-meta-open? read the annotation's tag, and so answered false, until
\ the hasmvar review's Low 1); lf-leaf-level-mvar? reads a Sort's level
\ and every universe argument (a metavariable third of HAdd's three),
\ false for any other leaf.
T{ ?r an lf-meta-has-mvar-fvar? ?r an lf-meta-open? nat an lf-meta-has-mvar-fvar?
   -> true outcome-ok true false outcome-ok }T
T{ lvu sort lf-leaf-level-mvar? l0 l0 lvu 3 s" HAdd" cn lf-leaf-level-mvar?
   -> true outcome-ok true outcome-ok }T
T{ lv1 sort lf-leaf-level-mvar? hadd-nat lf-meta-head lf-leaf-level-mvar? fk lf-leaf-level-mvar?
   ?r lf-leaf-level-mvar? -> false outcome-ok false outcome-ok false outcome-ok false outcome-ok }T
\ A refused level walk answers true: the walk must end full, never false
\ for Sort ?u (each heap allocation refused in turn: all five, its level
\ walk's two among them, end full); Sort 1's word shows no metavariable,
\ so it is answered with no walk and no allocation.
: has-pass ( e -- flag outcome ) lf-meta-has-mvar-fvar? ;
T{ lv1 sort ' has-pass heap-sweep lvu sort ' has-pass heap-sweep -> 0 0 5 0 }T
\ isDefEqNat: Nat.succ 7 against 8 true, against 9 false (the wrong
\ twin); 3 against Nat.succ (Nat.succ (Nat.succ Nat.zero)) true (the old
\ gap); Nat.beq 3 3 against Bool.true and 5 - 2 against 3 true, both
\ sides compared again after the fold.
T{ succ 7 nlit app 8 nlit dq succ 7 nlit app 9 nlit dq -> true outcome-ok false outcome-ok }T
T{ 3 nlit succ succ succ zero app app app dq -> true outcome-ok }T
T{ 3 nlit 3 nlit s" Nat.beq" nat-op b-true dq 5 nlit 2 nlit s" Nat.sub" nat-op 3 nlit dq
   -> true outcome-ok true outcome-ok }T
\ At reducible transparency only isDefEqNat decides Nat.beq 3 3 (Nat.beq
\ does not unfold there).
T{ lf-tr-reducible lf-defeq-mode! 3 nlit 3 nlit s" Nat.beq" nat-op b-true dq
   lf-tr-default lf-defeq-mode! -> true outcome-ok }T
\ Closed sides reduceNat? leaves alone: Nat.succ (id 3) against 4 goes on
\ to isDefEqOffsetNat, false at reducible transparency (id does not
\ unfold), true at default (check_defeq.py's twins).
: sid3 ( -- t ) succ 3 nlit id1 app ;
T{ lf-tr-reducible lf-defeq-mode! sid3 4 nlit dq lf-tr-default lf-defeq-mode! sid3 4 nlit dq
   -> false outcome-ok true outcome-ok }T
\ An open side (a free variable, a level metavariable) leaves isDefEqNat
\ undef: 2 ^ 300 is never folded, and lazy delta refuses it instead.
: delta? ( flag outcome -- flag outcome flag ) s" unfoldDefinition?" why= ;
T{ 2 nlit 300 nlit nat-pow fk dq delta? 2 nlit 300 nlit nat-pow lvu sort dq delta?
   -> false outcome-unsupported true false outcome-unsupported true }T
\ Each heap allocation refused in turn (heap-sweep): the walks of
\ de-open?, a level's included, answer full or as before (a constant's
\ valid universes are read from their bits, a Sort's level is walked).
: nat-pass ( e -- flag outcome ) drop succ 7 nlit app 8 nlit dq ;
: lvl-pass ( e -- flag outcome ) drop 2 nlit 300 nlit nat-pow lvu 1 s" PUnit" cn dq ;
: lvs-pass ( e -- flag outcome ) drop 2 nlit 300 nlit nat-pow lvu sort dq ;
T{ fk ' nat-pass heap-sweep swept? fk ' lvl-pass heap-sweep swept? -> true true }T
T{ fk ' lvs-pass heap-sweep swept? -> true }T
\ Each room of the term store in turn (room-sweep; simp batch 4, task
\ F): isProp's whnfD of fne's type Not (a = b), and getFunInfo's
\ telescope whnf of it, make a pi, so a refusal there ends full, never
\ another answer.
: deps-pass ( e -- m outcome ) 63 lf-meta-fun-deps ;
T{ fne ' lf-meta-is-prop room-sweep swept? fne ' deps-pass room-sweep swept? -> true true }T
T{ clean? -> true }T

\ ---- A text declaration's hints (meta-env.fs records no height): lazy
\ delta refuses, unsupported, where Lean would compare heights. The run
\ mode over a second stage of the slice (as lfc-library-open: read, not
\ sealed) with pid : Nat × Nat -> Nat × Nat := fun q => q added:
\ tryHeuristic's isNonTrivialRegular (pid p against pid (id p)),
\ unfoldDefEq's ranks (pid p against id p) and isDefEqDeltaStep's
\ (their field 0). The run mode is left and the stage freed after (the
\ data read against it dropped, as lfc-library-close does).
create lib2 /stage allot
14 lib2 stage-init menv-must menv-slice lib2 stage-read menv-must
menv-data lib2 lib2 stage-manifest manifest-digest elab-read menv-must
lib2 lf-menv-library!
create text-decl /lf-fdecl allot
: text-fill ( name type value -- )
  text-decl /lf-fdecl erase lf-decl-def text-decl lf-fdecl-kind !
  text-decl lf-fdecl-value ! text-decl lf-fdecl-type ! text-decl lf-fdecl-name ! ;
: text! ( name type value -- outcome ) text-fill text-decl lf-menv-add ;
0 s" pid" lf-name-str drop constant pid-name
T{ pid-name prod-nn prod-nn tpi prod-nn 0 bv lam text! -> outcome-ok }T
pid-name lf-name-generation @ lv-pairs 0 lf-cref-new must lf-cterm-new must drop
constant pid
: hints? ( flag outcome -- flag outcome flag ) s" lazy delta: a text declaration's hints" why= ;
T{ pid fp app pid fp idp app dq hints? pid fp app fp idp dq hints?
   -> false outcome-unsupported true false outcome-unsupported true }T
T{ pid fp app pr0 fp idp pr0 dq hints? -> false outcome-unsupported true }T
\ First-order approximation of ?t 2 against c3 := Nat.add 1 2 (no
\ application): c3 unfolds to Nat.add 1 2, whose approximation holds,
\ ?t := Nat.add 1 (ExprDefEq.lean:1374's loop). Taken whole, c3's whnf
\ is the literal 3, which no approximation meets (processAssignment').
0 s" c3" lf-name-str drop constant c3-name
T{ c3-name nat 1 nlit 2 nlit nat-add text! -> outcome-ok }T
c3-name lf-name-generation @ lv-pairs 0 lf-cref-new must lf-cterm-new must drop
constant c3
T{ own-mark ?t 2 nlit app c3 dq ?t inst 1 nlit 0 s" Nat.add" cn swap app same own-back
   -> true outcome-ok true }T
\ isListLevelDefEq with no checkpoint (simp batch 6 C, ExprDefEq.lean:
\ 1551): ulv.{u, v} : Sort (max u 1 + 1) := PUnit.{max u 1 + 1}; ulv.{?a,
\ 1} against ulv.{0, 2}: the list is false and keeps ?a := 0, so the
\ unfolded sides PUnit.{max ?a 1 + 1} and PUnit.{max 0 1 + 1} are equal.
\ ulv.{0, 1} against ulv.{max ?c (?f+1), 2}: the first pair is false
\ after ?c := 0, which it keeps, so the unfolded sides' 1 =?= max 1
\ (?f+1) holds with ?f := 0; rolled back, max ?c .. would be postponed
\ (unsupported). Pinned Lean (addDecl of ulv, isDefEq): true 0; true 0 0.
0 s" ulv" lf-name-str drop constant ulv-name
0 s" u" lf-name-str drop constant ulv-u   0 s" v" lf-name-str drop constant ulv-v
ulv-u lf-level-param must lv1 lf-level-max must lf-level-succ must constant ulv-l
: text-uv! ( name type value -- outcome )
  text-fill 2 text-decl lf-fdecl-universes ! ulv-v ulv-u text-decl lf-fdecl-universe 2!
  text-decl lf-menv-add ;
T{ ulv-name ulv-l sort ulv-l 1 s" PUnit" cn text-uv! -> outcome-ok }T
lf-level-mvar-new made constant ?la
T{ own-mark ?la lv1 2 s" ulv" cn l0 lv2 2 s" ulv" cn dq ?la lf-level-mvar-value own-back
   -> true outcome-ok l0 true }T
lf-level-mvar-new made constant ?lc   lf-level-mvar-new made constant ?lf
: ulv-cf ( -- t ) ?lc ?lf lf-level-succ must lf-level-max must lv2 2 s" ulv" cn ;
T{ own-mark l0 lv1 2 s" ulv" cn ulv-cf dq ?lc lf-level-mvar-value ?lf lf-level-mvar-value
   own-back -> true outcome-ok l0 true l0 true }T
lf-menv-reset elab-reset lib2 stage-free
T{ fk fk dq clean? -> true outcome-ok true }T

bye
