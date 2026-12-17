\ The goal equations of an elimination (prover batch A): Lean 4.35.0's
\ src/lean/Lean/Meta/Tactic/Cases.lean (mkEqAndProof and withNewEqs
\ :30-47, generalizeTargetsEq :49-64, unifyEqs? :231-239) and
\ UnifyEq.lean (heqToEq' :17-22, toOffset? :29-32, unifyEq? :48-141):
\ cases' equations between the targets and the eliminator's fresh
\ variables, then their solution in each alternative (tactics/cases.fs,
\ by tactic-alts.fs; split later). Each word throws on failure
\ (meta-must.fs), Lean's errors as authoring errors at the step running.
\   lf-goal-generalize-targets-eq ( goal mtype targets -- goal' )
\       generalizeTargetsEq, in goal's context (checkNotAssigned first):
\       mtype, the motive's type, opened by forallTelescopeReducing
\       (telescope.fs's lf-forall-open), one new variable per target
\       (targets a run; more or fewer binders: not supported yet, 93); per
\       target t and variable x an equation named h, t = x with proof
\       Eq.refl t when their types are defeq, else HEq t x with HEq.refl
\       t (mkEqAndProof); goal' a new synthetic opaque goal with goal's
\       tag of type (xs) -> (hs) -> goal's type as stored, goal assigned
\       goal' targets refls
\   lf-goal-unify-eq ( goal h -- goal' n true | false )  unifyEq? with
\       the empty substitution, in goal's context, h's type as stored: an
\       HEq (Expr.isHEq) made an equation (heqToEq': eq_of_heq h, its type
\       through whnf asserted under h's name, h cleared; n 1); else an
\       equation a = b (Expr.eq?, else 643, Lean's "Expected an equality,
\       but found" and the type), both sides instantiated: two free
\       variables, substEq of the newer by the older; a free variable on
\       one side, substEq of it; else, defeq, h cleared (n 0); else
\       injection: when the environment has Nat.Internal.elimOffset
\       (else the constructors' way below, as Lean's), an offset equation
\       (toOffset?: a Nat value k is 0 + k, else isOffset?) with both
\       offsets above 0 is
\       Nat.Internal.elimOffset.{u} target x y k h ?g, the smaller offset
\       k, ?g : x = y -> target a new goal and h tried for clearing in it
\       (n 1); two constructor applications (ctor-app.fs's lf-ctor-app?)
\       injection.fs's lf-goal-injection-core (solved: false); sides
\       whnf changes asserted as a' = b' under h's name, h cleared (n 1);
\       else 644, "Dependent elimination failed: Failed to solve
\       equation" and the type. substEq is observing? (substCore with
\       tryToSkip, subst.fs's lf-goal-subst-core?), else, the sides
\       defeq, h cleared, else Lean's acyclic, not ported: not supported
\       yet (93 at a tactic, lf-unported)
\   lf-goal-unify-eqs ( goal n -- goal' true | false )  unifyEqs?: n
\       times intro1, then unifyEq? of the new hypothesis, each new
\       equation counted in; false when an equation solved the goal
\ Lean call list: withContext -> lf-goal-within, lf-with-goal;
\ forallTelescopeReducing -> lf-forall-open; withLocalDeclD ->
\ lf-local-decl-new; mkForallFVars -> lf-mk-forall-fvars; mkEq, mkHEq,
\ mkEqRefl, mkHEqRefl, mkEqOfHEq -> app-builder.fs;
\ mkFreshExprSyntheticOpaqueMVar -> lf-goal-fresh; assign ->
\ lf-mvar-assign; intro1 -> lf-goal-intro-names; assert ->
\ lf-goal-assert; clear -> lf-goal-clear!; tryClear ->
\ lf-goal-try-clear; substCore -> lf-goal-subst-core?; evalNat ->
\ lf-meta-eval-nat; isOffset? -> lf-meta-offset; mkAdd, mkNatLit ->
\ lf-meta-nat-add, lf-meta-nat-lit; isConstructorApp ->
\ lf-ctor-app?; injectionCore -> lf-goal-injection-core.
\ Untrusted: only the kernel's check of the finished term decides.
\ State: mug-frames and mue-frames (a frame per call open, meta-must.fs's
\ lf-with-record) and mug-xs (the telescope's and the equations'
\ variables), in the checker context (ADR 0009). Loads in decimal
\ whatever BASE is, then restores it.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ../../lib/lib.fs
require ../../lib/slab.fs
require ../../lib/bounds.fs
require ../../lib/runs.fs
require ../../lib/context.fs
require ../../author/errors.fs
require ../mvars.fs
require ../meta-env.fs
require ../term-eqv.fs
require ../meta-must.fs
require ../nat-offset.fs
require ../tactic-msg.fs
require ../app-builder.fs
require ../telescope.fs
require ../ctor-app.fs
require ./goal.fs
require ./assert.fs
require ./subst.fs
require ./injection.fs

643 lfa-lean s" Expected an equality, but found" lfa-code: lfa-e-unify-not-eq
644 lfa-lean s" Dependent elimination failed: Failed to solve equation"
  lfa-code: lfa-e-unify-failed

\ ---- generalizeTargetsEq: a frame per call open; the telescope's
\ variables, then the equations', on mug-xs from mug-base on.
begin-structure /mug
  field: mug-goal        \ the goal
  field: mug-targets     \ the targets, a run
  field: mug-base        \ mug-xs's count before the telescope
  field: mug-refls       \ the equations' proofs, a run
end-structure
/mug context-slab: mug-frames
1 cells context-slab: mug-xs
: mug ( -- frame ) mug-frames slab-last ;
: mug-n ( -- n ) mug mug-targets @ run-count ;
: mug-x+ ( fvar -- ) mug-xs slab-push lf-must ;
: mug-at ( k -- addr ) mug mug-base @ mug-xs slab-from ;
: mug-new# ( -- n ) mug mug-base @ mug-xs slab-since ;
\ mkEqAndProof: Eq when the two types are defeq, else HEq.
: mug-eq ( lhs rhs -- type refl )
  over lf-infer! over lf-infer! lf-defeq!
  if over >r lf-mk-eq r> lf-mk-eq-refl else over >r lf-mk-heq r> lf-mk-heq-refl then ;
: mug-h ( type -- )
  s" h" lfa-intern lf-binder-default lf-local-decl-new lf-mctx-view! mug-x+ ;
: mug-eq-at ( k -- type )
  mug mug-targets @ over run@ swap mug-at @ mug-eq mug mug-refls lf-run+! ;
: mug-eqs ( -- ) mug-n 0 ?do i mug-eq-at mug-h loop ;
: mug-type ( -- type )   \ (xs) -> (hs) -> the goal's type, as stored
  mug mug-goal @ lf-goal-type mug-n mug-at mug-n lf-mk-forall-fvars
  0 mug-at mug-n lf-mk-forall-fvars ;
: mug-telescope ( mtype -- type )
  ['] mug-x+ lf-forall-open drop mug-new# mug-n <> if lf-unported then mug-eqs mug-type ;
: mug-new ( type -- goal' )
  mug mug-goal @ lf-goal-fresh dup mug mug-targets @ lf-mk-app-run
  mug mug-refls @ lf-mk-app-run mug mug-goal @ swap lf-mvar-assign lf-must ;
: mug-run ( mtype -- goal' )
  mug-xs slab-count mug mug-base ! ['] mug-telescope lf-with-new-locals mug-new ;
: mug-cut ( mtype goal -- goal' ) drop mug-xs ['] mug-run lf-with-cut ;
: mug-framed ( goal mtype targets -- goal' )
  mug mug-targets ! swap dup mug mug-goal ! ['] mug-cut lf-goal-within ;
: lf-goal-generalize-targets-eq ( goal mtype targets -- goal' )
  mug-frames ['] mug-framed lf-with-record ;

\ ---- unifyEq?: a frame per call open.
begin-structure /mue
  field: mue-goal        \ the goal
  field: mue-h           \ the equation's hypothesis
  field: mue-type        \ its type, as stored
  field: mue-a           \ its sides, instantiated
  field: mue-b
end-structure
/mue context-slab: mue-frames
: mue ( -- frame ) mue-frames slab-last ;
: mue-goal@ ( -- goal ) mue mue-goal @ ;
: mue-h@ ( -- h ) mue mue-h @ ;
: mue-a@ ( -- a ) mue mue-a @ ;
: mue-b@ ( -- b ) mue mue-b @ ;
: mue-name ( -- name ) mue-h@ lf-fvar-user-name ;
: mue-type. ( code -- ) mue mue-type @ ['] lf-tac-indented. lf-tac-detail lf-tac-stop ;
\ assert h's name type proof, then h cleared: heqToEq' and the reduced
\ equation.
: mue-asserted ( type proof -- goal' 1 true )
  >r mue-goal@ mue-name rot r> lf-goal-assert mue-h@ lf-goal-clear! 1 true ;
: mue-heq ( -- goal' 1 true )
  mue-h@ lf-mk-eq-of-heq dup lf-infer! lf-whnf! swap mue-asserted ;
: mue-skip ( -- goal' 0 true ) mue-goal@ mue-h@ lf-goal-clear! 0 true ;
: mue-defeq? ( -- flag ) mue-a@ mue-b@ lf-defeq! ;
\ substEq: observing? substCore with tryToSkip; else skip a defeq pair;
\ else acyclic (not ported).
: mue-subst-eq ( symm -- goal' n true )
  lf-subst-skip or >r mue-goal@ mue-h@ 0 r> lf-goal-subst-core? if nip 0 true exit then
  mue-defeq? if mue-skip exit then lf-unported ;
: mue-index ( fvar -- k ) lf-mctx-view swap lf-view-find lf-found ;
: mue-fvars ( -- goal' n true )
  mue-a@ mue-index mue-b@ mue-index < lf-subst-symm and mue-subst-eq ;

\ ---- injectionOffset?: only in an environment that has
\ Nat.Internal.elimOffset (Lean's getEnv contains check: a prelude
\ environment, or a slice, without it takes the constructors' way), then
\ toOffset? of both sides, both offsets above 0.
: mue-to-offset ( e -- s k true | false )
  dup lf-meta-eval-nat lf-must if nip 0 lf-meta-nat-lit lf-must swap true exit then
  drop lf-meta-offset lf-must dup 0= if nip nip then ;
\ (An offset of 0 is none: Lean's default noConfusion takes the pair.)
: mue-offset? ( e -- s k true | false )
  mue-to-offset 0= if false exit then dup 0= if 2drop false exit then true ;
: mue-elim-offset? ( -- flag ) s" Nat.Internal.elimOffset" lfa-intern lf-menv-contains? ;
: mue-offsets ( -- xa ka xb kb true | false )
  mue-elim-offset? 0= if false exit then
  mue-a@ mue-offset? 0= if false exit then
  mue-b@ mue-offset? 0= if 2drop false exit then true ;
: mue-plus ( x d -- x' ) lf-meta-nat-lit lf-must lf-meta-nat-add lf-must ;   \ mkAdd x d
\ mkAdd x (k - m) unless k = m; Lean's smaller offset m kept.
: mue-raise ( x k m -- x' m ) dup >r - ?dup if mue-plus then r> ;
: mue-xyk ( xa ka xb kb -- x y k ) 2 pick over min mue-raise swap >r mue-raise r> swap ;
: mue-arrow ( x y -- pi )   \ mkArrow (mkEq x y) target
  lf-mk-eq mue-goal@ lf-goal-type lf-term-pi lf-made! s" x" lfa-intern lf-binder-named ;
: mue-elim-head ( -- f )
  mue-goal@ lf-goal-type dup lf-level! >r s" Nat.Internal.elimOffset" r> lf-mk-const1
  swap lf-mk-app ;
: mue-offset-val ( x y k new -- val )
  >r lf-meta-nat-lit lf-must mue-h@ r> 5 mue-elim-head lf-mk-apply ;
: mue-offset-goal ( x y k -- goal' )
  >r 2dup mue-arrow mue-goal@ lf-goal-fresh r> swap dup >r mue-offset-val
  mue-goal@ swap lf-mvar-assign lf-must r> mue-h@ lf-goal-try-clear ;
: mue-offset ( -- goal' true | false )
  mue-offsets 0= if false exit then mue-xyk mue-offset-goal true ;

\ ---- injection: an offset, two constructors, the sides reduced, or 644.
: mue-ctor? ( e -- flag ) lf-ctor-app? dup if nip nip then ;
: mue-ctors? ( -- flag ) mue-a@ mue-ctor? if mue-b@ mue-ctor? else false then ;
: mue-reduced ( -- goal' 1 true )
  mue-a@ lf-whnf! mue-b@ lf-whnf! over mue-a@ lf-eqv! over mue-b@ lf-eqv! and
  if 2drop lfa-e-unify-failed mue-type. then lf-mk-eq mue-h@ mue-asserted ;
: mue-injection ( -- goal' n true | false )
  mue-offset if 1 true exit then
  mue-ctors? if mue-goal@ mue-h@ lf-goal-injection-core exit then mue-reduced ;

\ ---- unifyEq?.
: mue-sides ( -- )
  mue mue-type @ lf-eq? 0= if lfa-e-unify-not-eq mue-type. then rot drop
  lf-instantiate! mue mue-b ! lf-instantiate! mue mue-a ! ;
: mue-eq ( -- goal' n true | false )
  mue-sides mue-a@ lf-meta-fvar? if
    mue-b@ lf-meta-fvar? if mue-fvars else 0 mue-subst-eq then exit then
  mue-b@ lf-meta-fvar? if lf-subst-symm mue-subst-eq exit then
  mue-defeq? if mue-skip else mue-injection then ;
: mue-run ( goal -- goal' n true | false )
  drop mue-h@ lf-fvar-type dup mue mue-type ! lf-heq-app?
  if mue-heq else mue-eq then ;
: mue-framed ( goal h -- goal' n true | false )
  mue mue-goal cell-pair! mue-goal@ ['] mue-run lf-goal-within ;
: lf-goal-unify-eq ( goal h -- goal' n true | false )
  mue-frames ['] mue-framed lf-with-record ;

\ ---- unifyEqs?: intro1 (inaccessible), then unifyEq?, n - 1 + new.
: mue-intro1 ( goal -- goal' h ) 0 1 lf-goal-intro-names 0 run@ ;
: lf-goal-unify-eqs ( goal n -- goal' true | false )
  begin dup while
    1- >r mue-intro1 lf-goal-unify-eq 0= if r> drop false exit then r> +
  repeat drop true ;
base !   \ the BASE this file was loaded with
