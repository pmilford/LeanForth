\ Simp's default discharger (plan row 9.4.8z19, simp family slice 3a):
\ Lean 4.35.0's discharge?' (src/lean/Lean/Meta/Tactic/Simp/Rewrite.lean:
\ 32-55) and dischargeDefault? (637-647, the methods of simp and simp
\ only: mkDefaultMethodsCore, 661), on simp/rewrite.fs's hook
\ lf-simp-discharge, which synthesizeArgs (58) calls for each argument of
\ a rule left unassigned whose type is a proposition, in the rule's order
\ (simp/congr.fs's congruence lemmas the same way).
\ - lf-simp-discharge-default ( x type -- flag ): discharge?' of the
\   proposition type for the metavariable x: false when maxDischargeDepth
\   discharges are in progress (Simp.Config's default 2, Init/
\   MetaTypes.lean:262; the depth, Types.lean:111, from 0 at simp's
\   start) and in Meta.unfold's run (main.fs's lf-simp-unfolding?: its
\   methods have no discharger, Types.lean:429); else, one discharge
\   deeper (withIncDischargeDepth, Types.lean:270), the proof
\   dischargeDefault? finds assigned to x (isDefEq x proof; false when it
\   does not fit), or false when it finds none.
\ - lf-simp-eqn-hyp? ( e -- flag ): isEqnThmHypothesis (568-574): e is a
\   pi each of whose binders has an equation or HEq (Expr.isEq, isHEq:
\   the application as it stands) for its domain or is used in its body
\   (hasLooseBVar 0), and whose last body is the constant False: a match
\   equation's "this case did not apply" hypothesis.
\ dischargeDefault? of e, its annotations cleaned up (cleanupAnnotations,
\ term-eqv.fs): an equation-theorem hypothesis by
\ dischargeUsingAssumption? (576-589): the newest local of the run's
\ context (main.fs's lf-simp-lctx-init: none a binder visit opened, as
\ without +contextual), no implementation detail, whose type isDefEq e
\ under withSimpMetaConfig (meta-tactic/assumption.fs's
\ lf-local-index-below?), its free variable the proof; when none fits,
\ Lean tries dischargeEqnThmHypothesis? (unifyEq?, 595-620): not supported
\ yet (unsupported, never a rule skipped). Any other e is simplified by
\ the run's own simp (main.fs's lf-simp-preserved: withPreservedCache,
\ Types.lean:502; its steps spent) to e' h; then dischargeRfl of e'
\ (624-634: under forallTelescope, telescope.fs's lf-forall-telescope, an
\ equation t a b with a metavariable at the head of a side, a and b
\ isDefEq under withSimpMetaConfig: fun xs => rfl.{u} t a, u t's level)
\ gives Eq.mpr.{0} e e' (h, or Eq.refl e') p; else e' True gives
\ mkOfEqTrue of h, or of Eq.refl True (app-builder.fs's lf-mk-of-eq-true,
\ eq_true's shortcut); else none: false, the rule skipped, not an error.
\ usedTheorems, simp?'s record, is not kept by LeanForth's simp.
\ Throws as meta-must.fs's words do. Untrusted: the kernel checks the
\ finished term. State: dis-depth (the discharges in progress, set for a
\ discharge and given back after it, after a THROW too: lib/bounds.fs's
\ cell-with) and the context slab dis-xs (dischargeRfl's variables, emptied
\ when it starts: one runs at a time, as it runs no simp), in the checker
\ context. Loads in decimal whatever BASE is, then restores it.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ../../lib/lib.fs
require ../../lib/bounds.fs
require ../../lib/slab.fs
require ../../lib/context.fs
require ../../core/terms.fs
require ../../core/local-context.fs
require ../term-eqv.fs
require ../meta-config.fs
require ../telescope.fs
require ../app-builder.fs
require ../meta-tactic/assumption.fs
require ./types.fs
require ./rewrite.fs
require ./main.fs

2 constant dis-depth-max   \ Simp.Config.maxDischargeDepth's default
1 cells context-record: dis-depth   \ Simp.Context.dischargeDepth
1 cells context-slab: dis-xs        \ dischargeRfl's telescope's variables

\ ---- isEqnThmHypothesis: each binder opened on a fresh local (scoped by
\ lf-with-new-locals), so that a body's only loose variable can be its
\ own binder's: lf-arrow? false on a pi is then hasLooseBVar 0.
: dis-eq-or-heq? ( t -- flag ) dup lf-eq-app? swap 4 s" HEq" lf-meta-app-of? or ;
: dis-binder-ok? ( pi -- flag )
  dup lf-term-first@ dis-eq-or-heq? if drop true else lf-arrow? 0= then ;
: dis-open ( pi -- body ) dup lf-term-first@ lf-lctx-local lf-must lf-meta-open lf-must ;
: dis-eqn-walk ( e -- flag )
  begin dup lf-term-pi? while
    dup dis-binder-ok? 0= if drop false exit then dis-open
  repeat
  lf-meta-false? ;
: lf-simp-eqn-hyp? ( e -- flag )
  dup lf-term-pi? if ['] dis-eqn-walk lf-with-new-locals else drop false then ;

\ ---- dischargeUsingAssumption?, then dischargeEqnThmHypothesis? (not
\ ported: unsupported).
: dis-assumed ( e -- fvar true | false )
  lf-simp-lctx-init ['] lf-local-index-below? lf-with-simp-meta
  if lf-mctx-fvar true else false then ;
: dis-eqn ( e -- p ) dis-assumed 0= if lf-unported then ;

\ ---- dischargeRfl: fun xs => rfl.{u} t a.
: dis-x+ ( fvar -- ) dis-xs slab-push lf-must ;
: dis-rfl-sides? ( a b -- flag ) lf-meta-mvar-headed? swap lf-meta-mvar-headed? or ;
: dis-rfl-of ( t a -- p )
  swap dup lf-level! s" rfl" rot lf-mk-const1 swap lf-mk-app swap lf-mk-app ;
: dis-defeq-sides? ( a b -- flag ) ['] lf-defeq! lf-with-simp-meta ;
: dis-rfl-eq ( t a b -- p true | false )
  2dup dis-rfl-sides? 0= if 2drop drop false exit then
  over swap dis-defeq-sides? if dis-rfl-of true else 2drop false then ;
: dis-rfl-body ( body -- p true | false ) lf-eq? if dis-rfl-eq else false then ;
: dis-lambdas ( p -- p' ) dis-xs slab-data dup if lf-mk-lambda-fvars else 2drop then ;
: dis-rfl-in ( e -- p true | false )
  dis-xs slab-clear ['] dis-x+ lf-forall-telescope dis-rfl-body
  if dis-lambdas true else false then ;
: dis-rfl ( e -- p true | false ) ['] dis-rfl-in lf-with-new-locals ;

\ ---- After the nested simp: Eq.mpr.{0} e e' h p for dischargeRfl's p,
\ else mkOfEqTrue h for e' True, else none.
: dis-mpr ( e e' h p -- proof )
  2>r s" Eq.mpr" lf-level-zero-node lf-mk-const1 -rot 2r> 4 lf-mk-app-n ;
: dis-of-true ( e e' h -- p true | false )
  over lf-meta-true?
  if lf-simp-proof lf-mk-of-eq-true nip true else 2drop drop false then ;
: dis-simped ( e e' h -- p true | false )
  over dis-rfl if >r over swap lf-simp-proof r> dis-mpr true exit then dis-of-true ;

\ ---- dischargeDefault? and discharge?'.
: dis-default ( e -- p true | false )
  lf-meta-cleanup-annotations dup lf-simp-eqn-hyp? if dis-eqn true exit then
  dup lf-simp-preserved dis-simped ;
: dis-try ( x type -- flag ) dis-default if lf-defeq! else drop false then ;
: dis-deeper ( x type -- flag ) ['] dis-try dis-depth @ 1+ dis-depth cell-with ;
: dis-stopped? ( -- flag ) dis-depth @ dis-depth-max < 0= lf-simp-unfolding? or ;
\ Outside a simp walk (a dsimp of a goal, simp/dsimp.fs) no context of a
\ run is open (its lctxInitIndices, its nested simp): unsupported.
: lf-simp-discharge-default ( x type -- flag )
  lf-simp-walking? 0= if lf-unported then
  dis-stopped? if 2drop false else dis-deeper then ;
\ The hook: the run's own discharger (main.fs's lf-simp-discharger, set by
\ lf-simp-neutral-with: Methods.discharge? as mkMethods takes it, with no
\ depth of its own), else the default.
: dis-run ( x type -- flag )
  lf-simp-discharger ?dup if execute else lf-simp-discharge-default then ;
' dis-run is lf-simp-discharge

base !   \ the BASE this file was loaded with
