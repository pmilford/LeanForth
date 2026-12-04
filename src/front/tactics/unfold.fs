\ ' f by-unfold and by-unfold[ ' f ' g ], with at[ ] (simp family slice
\ 2, plan row 9.4.8z19): Lean 4.35.0's unfold f g (src/lean/Lean/Elab/
\ Tactic/Unfold.lean:30-45, evalUnfold) over Meta's unfoldTarget,
\ unfoldLocalDecl, zetaDeltaTarget and zetaDeltaLocalDecl (Meta/Tactic/
\ Unfold.lean:34-60). Each term in order, in the main goal's context
\ (withMainContext), elaborated as elabTermForApply does:
\ - a constant f: at the main goal's target (unfoldTarget) and at each
\   hypothesis at[ ] names (unfoldLocalDecl), the type instantiated and
\   unfolded (meta-tactic/unfold.fs's lf-unfold-decl); a result equal to
\   it (Lean's ==: the target instantiated, a hypothesis's type as it
\   stands) is error 507, "Tactic `unfold` failed to unfold `f` in" with
\   the term below; else, with no proof (the delta path),
\   replaceTargetDefEq (@id T goal') or replaceLocalDeclDefEq.
\ - a let variable x: zetaDeltaFVars x (transform.fs's
\   lf-zeta-delta-fvar), the same error naming x at the target and the
\   hypothesis at a hypothesis (as Lean's zetaDeltaLocalDecl prints its
\   fvarId), replaceTargetDefEq or replaceLocalDeclDefEq; a local with no
\   value (a have's hidden one too: isLetVar) is error 508, "Tactic
\   `unfold` failed: Local variable `x` has no definition".
\ Not supported yet: any other term (Lean's "expression e is not a
\ global or local constant"), <- in the list and at[ * ] (withLocation's
\ wildcard), 99; a definition with an eq_def or whose data the export
\ left out (meta-tactic/unfold.fs), 93.
\ Lean call list: getMainGoal, withMainContext -> lf-tac-main,
\ lf-with-goal; elabTermForApply -> lf-tac-elab-for-apply; isLetVar ->
\ lf-fvar-let?; withLocation -> lf-with-location; unfold ->
\ lf-unfold-decl; zetaDeltaFVars -> lf-zeta-delta-fvar; == ->
\ lf-meta-eqv; replaceMainGoal -> lf-lift-meta-tactic1;
\ replaceTargetDefEq -> lf-goal-replace-target-defeq (meta-tactic/
\ goal.fs); replaceLocalDeclDefEq -> lf-goal-replace-local-decl-defeq
\ (meta-tactic/assert.fs).
\ Untrusted: only the kernel's check of the finished term decides.
\ State: none of its own.

require ../tactic-api.fs
require ../transform.fs
require ../meta-tactic/unfold.fs

507 lfa-lean s" Tactic `unfold` failed to unfold" lfa-code: lfa-e-unfold
508 lfa-lean s" Tactic `unfold` failed: Local variable"
  lfa-code: lfa-e-unfold-no-def
tac-shape-term-at lf-tactic: by-unfold constant tac-k-unfold
s" unfold" tac-k-unfold lf-tactic-lean!
tac-shape-rules lf-tactic: by-unfold[ constant tac-k-unfold-list
s" unfold" tac-k-unfold-list lf-tactic-lean!

\ ---- The errors: 507 with the name and the term, 508 with the name.
: tuf-name. ( name -- ) s"  " lf-pp-emit lf-tac-.name ;
: tuf-in. ( name -- outcome ) tuf-name. s"  in" lf-pp-emit outcome-ok ;
: tuf-failed ( t name -- )
  ['] tuf-in. lf-tac-inline ['] lf-tac-indented. lf-tac-detail lfa-e-unfold lf-tac-stop ;
: tuf-no-def. ( name -- outcome ) tuf-name. s"  has no definition" lf-pp-emit outcome-ok ;
: tuf-no-def ( fvar -- )
  lf-fvar-user-name ['] tuf-no-def. lf-tac-inline lfa-e-unfold-no-def lf-tac-stop ;

\ ---- A term's change and the name its error gives.
: tuf-change ( t e -- t' )
  dup lf-meta-fvar? if lf-zeta-delta-fvar else lf-const-name lf-unfold-decl then ;
: tuf-name ( e -- name ) dup lf-meta-fvar? if lf-fvar-user-name else lf-const-name then ;
: tuf-local-name ( e hyp -- name ) over lf-meta-fvar? if nip else drop then tuf-name ;
\ t' when it differs from t, else error 507 naming name.
: tuf-check ( name t t' -- t' )
  2dup lf-meta-eqv lf-tac-must if drop swap tuf-failed then nip nip ;

\ ---- At the target and at a hypothesis, each run by
\ lf-lift-meta-tactic1 in the main goal's context (withLocation's
\ withMainContext, Location.lean:31-42).
: tuf-changed ( t e -- t' ) dup tuf-name -rot over swap tuf-change tuf-check ;
: tuf-target-op ( e goal -- goal' )
  tuck lf-goal-type lf-instantiate! swap tuf-changed lf-goal-replace-target-defeq ;
: tuf-local-new ( e hyp -- t0 t' ) lf-fvar-type tuck lf-instantiate! swap tuf-change ;
: tuf-local-op ( e hyp goal -- goal' )
  -rot dup >r 2dup tuf-local-name -rot tuf-local-new tuf-check
  r> swap lf-goal-replace-local-decl-defeq ;
: tuf-at-target ( i e -- i e ) 2dup swap ['] tuf-target-op lf-lift-meta-tactic1 ;
: tuf-at-local ( i e hyp -- i e )
  >r 2dup swap r> swap ['] tuf-local-op lf-lift-meta-tactic1 ;

\ ---- Each term: a constant, or a let variable (508 for another local).
: tuf-kind ( e -- e )
  dup lf-term-const? if exit then dup lf-meta-fvar? 0= if lf-tac-unported then
  dup lf-fvar-let? 0= if tuf-no-def then ;
: tuf-elab ( i k -- e )
  2dup lf-tac-arg-symm? if lf-tac-unported then
  lf-tac-arg lf-tac-elab-for-apply tuf-kind ;
: tuf-term ( i k -- e ) lf-tac-main ['] tuf-elab lf-with-goal ;
: tuf-one ( i k -- i )
  over swap tuf-term over ['] tuf-at-local ['] tuf-at-target lf-with-location drop ;
: tuf-run ( i -- ) dup lf-tac-args# 0 ?do i tuf-one loop drop ;
' tuf-run tac-k-unfold lf-tactic-action!
' tuf-run tac-k-unfold-list lf-tactic-action!
