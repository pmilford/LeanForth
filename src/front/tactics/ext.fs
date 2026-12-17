\ by-ext and by-ext[ x y ]: Lean's ext and ext x y (prover batch B), after
\ Lean 4.35.0's src/lean/Lean/Elab/Tactic/Ext.lean (tryIntros :250-262,
\ withExt1 :268-273, withExtN :279-290, extCore :300-305, evalExt
\ :307-317): extCore of the main goal with the names (rintro patterns
\ that are names or _; Lean's other patterns have no form here) and depth
\ 100, its goals in the main goal's place (replaceMainGoal):
\ - withExtN g pats d: at depth 0 the goal as it is; at the first level
\   withExt1, its error the tactic's (failIfUnchanged); below, withExt1
\   under try, a Lean error giving the goal as it is (any other failure
\   thrown on).
\ - withExt1: applyExtTheoremAt (meta-tactic/ext.fs's lf-goal-apply-ext),
\   then tryIntros on each new goal, in order, with the depth one less.
\ - tryIntros: no names left, MVarId.intros (goal.fs's lf-goal-intros:
\   every leading binder, named inaccessibly) and withExtN; else, the
\   goal's type through whnf, instantiated (getType') a pi, rintro of the
\   next name (intro: the name, _ an inaccessible one, then no case
\   split; the pattern rfl, which substitutes, not supported yet, 99) and
\   tryIntros of the rest; else withExtN with the names kept.
\ Lean's count of the names used only feeds the unused-pattern linter's
\ warning, which LeanForth does not print.
\ Lean call list: getMainGoal, replaceMainGoal -> lf-lift-meta-tactic;
\ applyExtTheoremAt -> lf-goal-apply-ext; g.intros -> lf-goal-intros;
\ getType' -> lf-goal-type'; isForall -> lf-term-pi?; RCases.rintro of a
\ name -> lf-tac-intro-name, lf-goal-intro-names; try/catch -> CATCH,
\ lf-tac-forget-lean.
\ Untrusted: only the kernel's check of the finished term decides.
\ State: tet-frames (a frame per step running, meta-must.fs's
\ lf-with-record), in the checker context (ADR 0009).

require ../tactic-api.fs
require ../meta-tactic/ext.fs

begin-structure /tet
  field: tet-step        \ the step (its names)
  field: tet-goals       \ extCore's goals so far, a run
  field: tet-left        \ withExtN's depth at the level running
  field: tet-on          \ tet-n's xt: tryIntros goes on with withExtN
end-structure
/tet context-slab: tet-frames
: tet ( -- frame ) tet-frames slab-last ;
: tet-push ( goal -- ) tet tet-goals lf-run+! ;
: tet-names# ( -- n ) tet tet-step @ lf-tac-args# ;
\ withExt1's goals run one level down (a caught failure never comes
\ between: a level below the first catches its own, before going down).
: tet-down ( -- ) -1 tet tet-left +! ;
: tet-up ( -- ) 1 tet tet-left +! ;

\ ---- tryIntros ( goal k -- ): the names from argument k on.
\ withExtN and tryIntros call each other: tryIntros reaches withExtN
\ through the frame's xt (set by tet-run), not a hook.
: tet-ext-n ( goal k fiu -- ) tet tet-on @ execute ;
: tet-forall? ( goal -- flag ) dup ['] lf-goal-type' lf-with-goal lf-term-pi? ;
: tet-intro-in ( goal name -- goal' ) lf-run1 1 lf-goal-intro-names drop ;
: tet-intro ( goal k -- goal' )
  tet tet-step @ swap lf-tac-intro-name over ['] tet-intro-in lf-with-goal ;
: tet-intros ( goal k -- )
  dup tet-names# = if swap lf-goal-intros swap false tet-ext-n exit then
  over tet-forall? if tuck tet-intro swap 1+ recurse exit then false tet-ext-n ;

\ ---- withExt1 and withExtN.
: tet-each ( k goals -- ) dup run-count 0 ?do 2dup i run@ swap tet-intros loop 2drop ;
: tet-ext1 ( goal k -- ) swap lf-goal-apply-ext tet-down tet-each tet-up ;
\ try ... catch. Lean's depth is a parameter and StateT's catch gives the
\ goal array back as it was at the try; here neither can have changed when
\ a Lean error is caught: it comes from applyExtTheoremAt, before
\ tet-down and any push at this level, because after it only tryIntros
\ runs here (intros, and intro on a goal whose whnf is a pi: no Lean
\ error) and every level below catches its own. Any other failure is
\ thrown on and ends the tactic.
: tet-try ( goal k -- )
  2dup ['] tet-ext1 catch ?dup 0= if 2drop exit then
  nip nip lf-tac-forget-lean drop tet-push ;
: tet-n ( goal k fiu -- )
  tet tet-left @ 0= if 2drop tet-push exit then if tet-ext1 else tet-try then ;

\ ---- extCore with depth 100, failIfUnchanged.
100 constant tet-depth
: tet-run ( i goal -- goals )
  swap tet tet-step ! 0 tet tet-goals ! tet-depth tet tet-left !
  ['] tet-n tet tet-on ! 0 true tet-n tet tet-goals @ ;
: tet-framed ( i goal -- goals ) tet-frames ['] tet-run lf-with-record ;
: tet-action ( i -- ) dup ['] tet-framed lf-lift-meta-tactic ;

tac-shape-plain lf-tactic: by-ext constant tac-k-ext
s" ext" tac-k-ext lf-tactic-lean!
' tet-action tac-k-ext lf-tactic-action!
tac-shape-binders+ lf-tactic: by-ext[ constant tac-k-ext-names
s" ext" tac-k-ext-names lf-tactic-lean!
' tet-action tac-k-ext-names lf-tactic-action!
