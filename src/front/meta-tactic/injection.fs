\ Injection of the goal equations library (prover batch A): Lean 4.35.0's
\ src/lean/Lean/Meta/Tactic/Injection.lean, injectionCore (:27-75) with
\ getCtorNumPropFields (:15-21), the step of unifyEq? (unify-eq.fs) that
\ splits an equation of two constructor applications. Each word throws
\ on failure (meta-must.fs), Lean's errors as authoring errors at the
\ step running (throwTacticEx: "Tactic `injection` failed: ..." and the
\ goal after a blank line), as Lean's do.
\   lf-goal-injection-core ( goal fvar -- goal' n true | false )  in
\       goal's context (checkNotAssigned first), fvar's type through whnf;
\       an HEq α a β b with α and β defeq is taken as a = b with proof
\       eq_of_heq fvar; that type an equation (Expr.eq?, else 640) whose
\       sides are both constructor applications (ctor-app.fs's
\       lf-ctor-app'?, else 641); the target's no-confusion term
\       (lf-mk-no-confusion at default transparency): for different
\       constructors goal is assigned it and false answers (solved); for
\       the same one its type through whnfD a pi (else 642) whose domain
\       head-beta reduced is goal''s type (a new synthetic opaque goal
\       with goal's tag), goal assigned the term applied to goal', fvar
\       tried for clearing in goal' (assert.fs's lf-goal-try-clear), and
\       n the constructor's fields that are no proposition (numFields
\       less getCtorNumPropFields: noConfusion gives no equation for a
\       proof)
\ Lean call list: withContext -> lf-goal-within; whnf -> lf-whnf!;
\ Expr.heq?, Expr.eq? -> lf-meta-app-of?, lf-eq?; isDefEq ->
\ lf-heq-homogeneous?; mkEq, mkEqOfHEq -> app-builder.fs;
\ isConstructorApp'? -> lf-ctor-app'?; mkNoConfusion ->
\ lf-mk-no-confusion; withTransparency .default -> lf-meta-at;
\ mkFreshExprSyntheticOpaqueMVar -> lf-goal-fresh; tryClear ->
\ lf-goal-try-clear; forallTelescopeReducing -> lf-forall-open; isProp ->
\ lf-is-prop!.
\ Untrusted: only the kernel's check of the finished term decides.
\ State: mij-frames (a frame per call open, meta-must.fs's
\ lf-with-record), in the checker context (ADR 0009). Loads in decimal
\ whatever BASE is, then restores it.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ../../lib/lib.fs
require ../../lib/slab.fs
require ../../lib/bounds.fs
require ../../lib/context.fs
require ../../author/errors.fs
require ../mvars.fs
require ../meta-env.fs
require ../term-eqv.fs
require ../meta-must.fs
require ../tactic-msg.fs
require ../app-builder.fs
require ../telescope.fs
require ../ctor-app.fs
require ./goal.fs
require ./assert.fs

640 lfa-lean s" Tactic `injection` failed: equality expected"
  lfa-code: lfa-e-injection-eq
641 lfa-lean
  s" Tactic `injection` failed: equality of constructor applications expected"
  lfa-code: lfa-e-injection-ctors
642 lfa-lean
  s" Tactic `injection` failed: ill-formed noConfusion auxiliary construction"
  lfa-code: lfa-e-injection-ill

begin-structure /mij
  field: mij-goal        \ the goal
  field: mij-fvar        \ the equation's hypothesis
  field: mij-ca          \ its left side's constructor
  field: mij-cb          \ its right side's
  field: mij-k           \ getCtorNumPropFields: the binder reached
  field: mij-props       \ and the fields that are propositions so far
end-structure
/mij context-slab: mij-frames
: mij ( -- frame ) mij-frames slab-last ;
: mij-goal@ ( -- goal ) mij mij-goal @ ;
: mij-ex ( code -- ) mij-goal@ swap lf-tac-ex ;

\ ---- getCtorNumPropFields: the fields, past the parameters, whose
\ types are propositions, over the constructor's telescope.
: mij-ca@ ( -- d ) mij mij-ca @ ;
: mij-field? ( k -- flag )
  mij-ca@ lf-menv-ctor-params lf-must - 0 mij-ca@ lf-ctor-fields within ;
: mij-prop ( fvar -- ) lf-fvar-type lf-is-prop! 1 and mij mij-props +! ;
: mij-binder ( fvar -- )
  mij mij-k @ mij-field? if mij-prop else drop then 1 mij mij-k +! ;
: mij-telescope ( -- ) mij-ca@ lf-menv-type ['] mij-binder lf-forall-open drop ;
: mij-nonprop# ( -- n )
  0 mij mij-k ! 0 mij mij-props ! ['] mij-telescope lf-with-new-locals
  mij-ca@ lf-ctor-fields mij mij-props @ - ;

\ ---- injectionCore.
: mij-heq ( type prf -- type' prf' )
  over lf-heq-homogeneous? nip 0= if exit then
  >r lf-heq-sides lf-mk-eq r> lf-mk-eq-of-heq ;
: mij-start ( -- type prf )
  mij mij-fvar @ dup lf-fvar-type lf-whnf! swap over lf-heq-app? if mij-heq then ;
: mij-sides ( type -- a b ) lf-eq? 0= if lfa-e-injection-eq mij-ex then rot drop ;
: mij-ctor ( e -- d ) lf-ctor-app'? 0= if lfa-e-injection-ctors mij-ex then drop ;
: mij-val ( prf -- val )
  mij-goal@ lf-goal-type swap ['] lf-mk-no-confusion lf-tr-default lf-meta-at ;
: mij-assign ( val -- ) mij-goal@ swap lf-mvar-assign lf-must ;
: mij-domain ( val -- t )
  lf-infer! lf-whnf-d! dup lf-term-pi? 0= if lfa-e-injection-ill mij-ex then
  lf-term-first@ lf-meta-head-beta lf-must ;
: mij-subgoal ( val -- goal' n true )
  dup mij-domain mij-goal@ lf-goal-fresh tuck lf-mk-app mij-assign
  mij mij-fvar @ lf-goal-try-clear mij-nonprop# true ;
: mij-ctors ( a b -- ) swap mij-ctor mij mij-ca ! mij-ctor mij mij-cb ! ;
: mij-run ( goal -- goal' n true | false )
  drop mij-start >r mij-sides mij-ctors r> mij-val
  mij-ca@ mij mij-cb @ = if mij-subgoal exit then mij-assign false ;
: mij-framed ( goal fvar -- goal' n true | false )
  mij mij-goal cell-pair! mij-goal@ ['] mij-run lf-goal-within ;
: lf-goal-injection-core ( goal fvar -- goal' n true | false )
  mij-frames ['] mij-framed lf-with-record ;
base !   \ the BASE this file was loaded with
