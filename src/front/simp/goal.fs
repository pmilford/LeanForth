\ simpGoal: simp at hypotheses and the target (plan row FE9, simp slice
\ SL1a-2 of docs/design/TACTIC_SIMP.md): Lean 4.35.0's simpGoal
\ (src/lean/Lean/Meta/Tactic/Simp/Main.lean:874-911) with applySimpResult
\ (807-822), over simp/main.fs's lf-simp and lf-goal-simp-target.
\ - lf-goal-simp ( goal target? fvars -- goal' | 0 ): in goal's
\   context (checkNotAssigned first), each hypothesis of the run fvars in
\   order: its type T instantiated and simplified (lf-simp, maxSteps
\   lf-simp-max-steps, simp only's default)
\   to T'. With a proof h: T' False closes the goal, assigned
\   False.elim.{u} target (Eq.mp.{0} T False h fvar); else the hypothesis
\   (its local, T', Eq.mp.{u} T T' h fvar, u T's level) is kept to assert
\   and fvar to clear. With none: T' False closes the goal, assigned
\   False.elim.{u} target fvar; else the goal so far takes T' as the
\   type of the hypothesis at fvar's place (fvar, or the one an earlier
\   change of fvar put there: at[ h h ]; meta-tactic/assert.fs's
\   lf-goal-replace-local-decl-defeq: a hypothesis something depends on
\   not supported yet). Then with target?
\   the target (lf-goal-simp-target, in the goal so far: True closes it);
\   then the kept hypotheses asserted at once (lf-goal-assert-hyps) and
\   the hypotheses simplified with a proof cleared, last first, each kept
\   when something depends on it (tryClearMany). 0 when the goal was
\   closed, else the goal reached; when that is goal itself, Lean's error
\   500 "`simp` made no progress" (failIfUnchanged, Main.lean:909: once,
\   for all the locations together).
\ - lf-goal-simp-with ( goal target? fvars fail? -- goal' | 0 ): the same
\   with failIfUnchanged given: false, the goal itself is no error
\   (simpa's simpGoal calls, Elab/Tactic/Simpa.lean:77; simp_rw's first).
\ - lf-goal-simp-local ( goal fvar T' h -- goal' ): applySimpResultToLocalDecl
\   (854-864, mayCloseGoal false: unfold at h's, Meta/Tactic/Unfold.lean:
\   42) of the result T' h for the hypothesis fvar, in goal's context:
\   with no proof, replaceLocalDeclDefEq; with one, Core (838-849): T'
\   (which must differ from fvar's type: the caller checks, as Lean's
\   unfoldLocalDecl does) asserted under fvar's user name with proof
\   Eq.mp.{u} T T' h fvar, fvar cleared when nothing depends on it
\   (tryClear) and the new hypothesis introduced (intro1P).
\ - lf-goal-simp-step-local ( goal fvar T' h -- goal' ): simpLocalDecl's
\   end (866-872) with mayCloseGoal false (split's, SplitIf.lean:297): the
\   value of T' (applySimpResult, 807-822: Eq.mp with a proof, else fvar,
\   @id T' fvar when T' is not the instantiated type T), then
\   applySimpResultToLocalDeclCore (833-849): T' == fvar's type (Lean's
\   localDecl.type, not instantiated) gives goal itself, else Core.
\ - lf-goal-dsimp ( goal target? fvars -- goal' | 0 ): dsimpGoal (929-960)
\   in goal's context (checkNotAssigned first): each hypothesis of fvars
\   in order, its type T instantiated and dsimp'd (simp/dsimp.fs's
\   lf-dsimp-main) to T': False closes the goal so far, assigned
\   False.elim of its target and the hypothesis at fvar's place in it;
\   else T' other than T (==) replaces the type at fvar's place
\   (replaceLocalDeclDefEq). Then with target? the target of the goal so
\   far (not instantiated, as Lean's getType) dsimp'd to T': True closes
\   it with True.intro; an Eq (its metadata consumed) whose sides are
\   isDefEq at reducible closes it with Eq.refl lhs (mkEqRefl), changed
\   or not; else T' other than T replaces it (replaceTargetDefEq). 0 when
\   the goal was closed, else the goal reached; the goal given is Lean's
\   error 514 "`dsimp` made no progress" (failIfUnchanged, 959). Unlike
\   simpGoal no theorem is erased for a hypothesis and none asserted.
\ - lf-apply-simp-result ( goal val T T' h -- val' T' true | false ):
\   applySimpResult (807-822, mayCloseGoal) of simp's result T' h for the
\   value val of type T: T' False (isFalse) assigns goal False.elim of
\   its type and Eq.mp.{0} T False h val (val itself with no proof), false;
\   else true and the value of T': Eq.mp.{u} T T' h val (u T's level);
\   with no proof val when T' is T (==), else mkExpectedTypeHint val T'
\   (simpStep's, simp_all: simp/simp-all.fs).
\ - lf-simp-false? lf-simp-true? ( e -- flag ): Expr.isFalse, isTrue
\   (cleanupAnnotations first: optParam False d is False).
\ Each hypothesis h is simplified with eraseTheorem (.fvar h) (Main.lean:
\ 886; theorems.fs's lf-simp-without): the rules '* made of h (origin
\ .fvar h, args.fs) are not used on h itself (twin simp_star_at), and the
\ target is simplified with them. A hypothesis given in the brackets has
\ an origin .stx (Elab/Tactic/Simp.lean:363), never erased here, so
\ `simp only [h] at h` rewrites h with itself (twin w-at-self).
\ Lean call list: instantiateMVars -> lf-instantiate!; simp -> lf-simp;
\ mkFalseElim -> lf-mk-false-elim; mkConst Eq.mp, getLevel -> sg-mp;
\ applySimpResult -> lf-apply-simp-result; mkExpectedTypeHint ->
\ lf-mk-expected-type-hint;
\ replaceLocalDeclDefEq -> lf-goal-replace-local-decl-defeq; simpTarget
\ -> lf-goal-simp-target; assertHypotheses -> lf-goal-assert-hyps;
\ tryClearMany -> lf-goal-try-clear-many; dsimp -> lf-dsimp-main;
\ mkEqRefl -> lf-mk-eq-refl; replaceTargetDefEq ->
\ lf-goal-replace-target-defeq.
\ Throws as meta-must.fs's words do. Untrusted: the kernel checks the
\ finished term. State: sg-frames (a frame per call open, meta-must.fs's
\ lf-with-record), in the checker context (ADR 0009).
\ Loads in decimal whatever BASE is, then restores it.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ../../lib/lib.fs
require ../../lib/slab.fs
require ../../lib/runs.fs
require ../../lib/context.fs
require ../../author/errors.fs
require ../tactic-run.fs
require ../meta-tactic/assert.fs
require ./main.fs
require ./congr.fs   \ main.fs's congruence, through its hook sm-congr
require ./discharge.fs   \ rewrite.fs's discharger, through its hook lf-simp-discharge
require ./dsimp.fs   \ main.fs's dsimp, through its hook lf-simp-dsimp

500 lfa-lean s" `simp` made no progress" lfa-code: lfa-e-simp-progress
514 lfa-lean s" `dsimp` made no progress" lfa-code: lfa-e-dsimp-progress
begin-structure /sg
  field: sg-orig      \ the goal given (Lean's mvarId)
  field: sg-goal      \ the goal so far (Lean's mvarIdNew)
  field: sg-max       \ maxSteps
  field: sg-target    \ true: the target too (simplifyTarget)
  field: sg-fvar      \ the hypothesis at hand
  field: sg-asserts   \ toAssert: a run of (local type value) triples
  field: sg-clears    \ the hypotheses simplified with a proof, a run
  field: sg-fail      \ true: the goal unchanged is error 500 (failIfUnchanged)
end-structure
/sg context-slab: sg-frames
: sg ( -- frame ) sg-frames slab-last ;
: sg-goal@ ( -- goal ) sg sg-goal @ ;
: sg-fvar@ ( -- fvar ) sg sg-fvar @ ;
: sg-assert+ ( x -- ) sg sg-asserts lf-run+! ;

\ ---- applySimpResult (807-822): Eq.mp.{u} T T' h val (u T's level, 0
\ for T' False), False.elim of the goal's type.
: sg-mp-of ( T -- f ) dup lf-level! >r s" Eq.mp" r> lf-mk-const1 swap lf-mk-app ;
: sg-mp ( T T' h val -- e ) 2>r >r sg-mp-of r> 2r> 3 lf-mk-app-n ;
\ isFalse, isTrue (cleanupAnnotations first: optParam False d is False).
: lf-simp-false? ( e -- flag ) lf-meta-cleanup-annotations lf-meta-false? ;
: lf-simp-true? ( e -- flag ) lf-meta-cleanup-annotations lf-meta-true? ;
: sg-false-elim ( goal val -- )
  over lf-goal-type swap lf-mk-false-elim lf-mvar-assign lf-must ;
\ The value of T': with a proof Eq.mp; else val, @id T' val when T' is
\ not T (mkExpectedTypeHint), and val itself for False.
: sg-hinted ( val T T' -- val' ) tuck lf-eqv! if drop else lf-mk-expected-type-hint then ;
: sg-mp-val ( val T T' h -- val' ) >r rot r> swap sg-mp ;
: sg-val ( val T T' h -- val' ) dup lf-simp-none? if drop sg-hinted else sg-mp-val then ;
: sg-false-val ( val T T' h -- val' )
  dup lf-simp-none? if 2drop drop else sg-mp-val then ;
: lf-apply-simp-result ( goal val T T' h -- val' T' true | false )
  over lf-simp-false? if sg-false-val sg-false-elim false exit then
  over >r sg-val nip r> true ;
: sg-close ( val -- ) sg-goal@ swap sg-false-elim ;
: sg-kept ( val T' -- )
  lf-mctx-view sg-fvar@ lf-view-local-of sg-assert+ sg-assert+ sg-assert+
  sg-fvar@ sg sg-clears lf-run+! ;
: sg-proved ( T T' h -- closed? )
  2>r >r sg-goal@ sg-fvar@ r> 2r> lf-apply-simp-result if sg-kept false else true then ;
\ The hypothesis at fvar's place in the goal so far: fvar, or the free
\ variable a change by definition put there (Lean keeps fvarId and
\ changes its type in mvarIdNew's context, so at[ h h ] meets h' there).
: sg-place ( fvar -- k ) sg sg-orig @ lf-goal-view swap lf-view-find lf-found ;
: sg-now ( fvar -- fvar' ) sg-place sg-goal@ lf-goal-view swap lf-view-fvar ;
: sg-defeq ( T T' -- closed? )
  nip dup lf-simp-false? if drop sg-fvar@ sg-close true exit then
  sg-goal@ sg-fvar@ sg-now rot lf-goal-replace-local-decl-defeq sg sg-goal ! false ;

\ ---- Each hypothesis, then the target; the goal closed answers true.
: sg-simp ( T -- T' h ) sg sg-max @ lf-simp ;
: sg-simp-hyp ( T fvar -- T' h )   \ eraseTheorem (.fvar fvar), Main.lean:886
  lf-simp-fvar-origin ['] sg-simp lf-simp-without ;
: sg-hyp ( fvar -- closed? )
  dup sg sg-fvar ! dup lf-fvar-type lf-instantiate! tuck swap sg-simp-hyp
  dup lf-simp-none? if drop sg-defeq else sg-proved then ;
: sg-hyps ( fvars -- closed? ) ['] sg-hyp run-any? ;
: sg-target? ( -- closed? )
  sg sg-target @ 0= if false exit then
  sg-goal@ sg sg-max @ lf-goal-simp-target dup if sg sg-goal ! false else drop true then ;

\ ---- assertHypotheses, then tryClearMany (the last first).
: sg-finish ( -- goal' )
  sg-goal@ sg sg-asserts @ lf-goal-assert-hyps sg sg-clears @ lf-goal-try-clear-many ;
\ failIfUnchanged: the goal reached is the one given, error code.
: sg-progress-or ( goal' code -- goal' )
  over sg sg-orig @ = sg sg-fail @ and if lf-tac-stop then drop ;
: sg-progress ( goal' -- goal' ) lfa-e-simp-progress sg-progress-or ;

: sg-fill ( goal target? fvars -- fvars )
  swap sg sg-target ! swap lf-goal-not-assigned dup sg sg-orig ! sg sg-goal !
  lf-simp-max-steps sg sg-max ! 0 sg sg-asserts ! 0 sg sg-clears ! ;
: sg-body ( fvars -- goal' | 0 )
  sg-hyps if 0 exit then sg-target? if 0 exit then sg-finish sg-progress ;
: sg-run ( goal target? fvars fail? -- goal' | 0 )
  sg sg-fail ! sg-fill sg-goal@ ['] sg-body lf-with-goal ;
: lf-goal-simp-with ( goal target? fvars fail? -- goal' | 0 )
  sg-frames ['] sg-run lf-with-record ;
: lf-goal-simp ( goal target? fvars -- goal' | 0 ) true lf-goal-simp-with ;

\ ---- dsimpGoal (Main.lean:929-960) on sg's record: each hypothesis's
\ type dsimp'd; False closes the goal so far (False.elim of the
\ hypothesis at fvar's place), another change replaces that type by
\ definition. Then the target (getType, not instantiated): True closes
\ it, an Eq whose sides isDefEq at reducible closes it by Eq.refl lhs,
\ another change replaces it by definition.
: dg-false ( fvar -- true ) sg-now sg-close true ;
: dg-hyp-new ( fvar T' -- false )
  sg-goal@ rot sg-now rot lf-goal-replace-local-decl-defeq sg sg-goal ! false ;
: dg-hyp ( fvar -- closed? )
  dup lf-fvar-type lf-instantiate! dup lf-dsimp-main tuck lf-eqv!
  over lf-simp-false? if 2drop dg-false exit then if 2drop false else dg-hyp-new then ;
: dg-assign ( value -- true ) sg-goal@ swap lf-mvar-assign lf-must true ;
: dg-refl-of ( lhs rhs -- closed? )
  2dup ['] lf-defeq! lf-with-reducible 0= if 2drop false exit then
  drop lf-mk-eq-refl dg-assign ;
: dg-refl? ( T' -- closed? )
  lf-annot-strip lf-eq? 0= if false exit then rot drop dg-refl-of ;
: dg-target-new ( T T' -- false )
  tuck lf-eqv! if drop false exit then
  sg-goal@ swap lf-goal-replace-target-defeq sg sg-goal ! false ;
: dg-true? ( T' -- closed? )   \ isTrue (cleanupAnnotations first)
  lf-simp-true? 0= if false exit then
  s" True.intro" lf-mk-const0 dg-assign ;
: dg-target? ( -- closed? )
  sg sg-target @ 0= if false exit then sg-goal@ lf-goal-type dup lf-dsimp-main
  dup dg-true? if 2drop true exit then
  dup dg-refl? if 2drop true else dg-target-new then ;
: dg-body ( fvars -- goal' | 0 )
  ['] dg-hyp run-any? if 0 exit then dg-target? if 0 exit then
  sg-goal@ lfa-e-dsimp-progress sg-progress-or ;
: dg-run ( goal target? fvars -- goal' | 0 )
  true sg sg-fail ! sg-fill sg-goal@ ['] dg-body lf-with-goal ;
: lf-goal-dsimp ( goal target? fvars -- goal' | 0 ) sg-frames ['] dg-run lf-with-record ;

\ ---- applySimpResultToLocalDecl (824-864) with mayCloseGoal false. With
\ a proof: Eq.mp.{u} T T' h fvar, then Core: asserted under fvar's name,
\ fvar cleared when nothing needs it, introduced again (intro1P).
\ The goal and fvar sit in a record of their own (sg's fields). Core's
\ case T' == fvar's type (goal itself) is the caller's: unfold's only
\ caller refuses an unchanged type first (unfoldLocalDecl,
\ Meta/Tactic/Unfold.lean:42-43, `unreachable!` after it).
: sg-local ( -- local ) sg-goal@ lf-goal-view sg-fvar@ lf-view-local-of ;
: sg-fvar-mp ( T' h -- T' val ) >r sg-fvar@ lf-fvar-type over r> sg-fvar@ sg-mp ;
: sg-core ( T' val -- goal' )
  2>r sg-goal@ sg-local lf-local-name 2r> lf-goal-assert sg-fvar@ lf-goal-try-clear
  sg-local lf-goal-intro1-as drop ;
: sg-local-run ( goal fvar T' h -- goal' )
  2swap sg sg-fvar ! sg sg-goal ! sg-fvar-mp sg-core ;
\ simpLocalDecl's end: the value of T' for fvar, then Core unless T' is
\ fvar's type.
: sg-step-val ( T' h -- T' val' )
  over >r 2>r sg-fvar@ dup lf-fvar-type lf-instantiate! 2r> sg-val r> swap ;
: sg-step-run ( goal fvar T' h -- goal' )
  2swap sg sg-fvar ! sg sg-goal ! sg-step-val
  over sg-fvar@ lf-fvar-type lf-eqv! if 2drop sg-goal@ else sg-core then ;
: lf-goal-simp-step-local ( goal fvar T' h -- goal' )
  sg-frames ['] sg-step-run lf-with-record ;
: lf-goal-simp-local ( goal fvar T' h -- goal' )
  dup lf-simp-none? if drop lf-goal-replace-local-decl-defeq exit then
  sg-frames ['] sg-local-run lf-with-record ;

base !   \ the BASE this file was loaded with
