\ t by-induction, t by-induction-with and its | alternatives, Lean's
\ induction (plan S2, design docs/design/S2_INTERFACE.md 4; moved onto the
\ tactic library by plan 9.4.8l-I, commit C4), after Lean 4.35.0's
\ Elab/Tactic/Induction.lean (evalInduction 1005, evalInductionCore 977):
\ - The target, in the main goal's context (Lean's focus first): t
\   elaborated with no expected type (lf-tac-elab-term), a free variable
\   that is not a let (anything else Lean generalizes: 99, FE5).
\ - generalizeVars (Induction.lean:604-623, Meta/GeneralizeVars.lean:62-71;
\   batch 10, item 2): the locals, in the context's order, that are no
\   instance binder and whose type or value depends on the target or on
\   one taken before, reverted (meta-tactic/revert.fs's
\   lf-goal-revert-kept: their dependents with them, Lean's revert) and
\   the new goal the step's; each alternative introduces them again
\   (tactic-alts.fs). Lean's forbidden sets hold only the target and
\   locals before it (its type's, and the eliminator's, a constant), which
\   no local taken can be: they are not built. A `generalizing` clause has
\   no spelling yet.
\ - The eliminator and its information (meta-tactic/elim.fs's
\   lf-elim-for and lf-elim-info: errors 205, 209, 99), mkElimApp with
\   the goal's tag (lf-elim-app), setMotiveArg (lf-elim-set-motive: 212),
\   the goal assigned the eliminator's application, off the list.
\ - evalAlts (tactic-alts.fs's lf-eval-alts): by-induction-with checks
\   its alternatives' names and opens its block, each | runs by
\   lf-alt-run and the block's end by lf-alts-missing (206-208, 213,
\   207); by-induction puts every alternative's goal, its fields named
\   inaccessibly and the target cleared, before the goals left.
\ Lean call list: elabTerm -> lf-tac-elab-term; getFVarSetToGeneralize ->
\ tind-dependents (goals.fs's lf-local-depends-on?); MVarId.revert ->
\ lf-goal-revert-kept; withContext -> lf-with-goal; getElimNameInfo ->
\ lf-elim-for, lf-elim-info; mkElimApp -> lf-elim-app; setMotiveArg ->
\ lf-elim-set-motive; MVarId.assign -> lf-mvar-assign; evalAlts ->
\ lf-eval-alts, lf-alt-run, lf-alts-missing.
\ Untrusted: only the kernel's check of the finished term decides.
\ State: none of its own. Its kinds are the runner's tac-k-induction and
\ tac-k-with (fixed kinds, scripts/check-tactic-plugins.py's ownership
\ table).

require ../tactic-api.fs

\ ---- The target: a free variable that is not a let.
: tind-fvar ( e -- fvar )
  dup lf-meta-fvar? 0= if lf-tac-unported then dup lf-fvar-let? if lf-tac-unported then ;
: tind-target ( i -- fvar ) 0 lf-tac-elab-arg tind-fvar ;
\ generalizeVars: gens the target, then each local taken, in order.
: tind-on? ( lfvar fvar -- lfvar flag ) over swap lf-local-depends-on? lf-tac-must ;
: tind-take ( gens local -- gens' outcome )
  dup lf-local-binder lf-binder-instance = if drop outcome-ok exit then
  lf-local-fvar over ['] tind-on? run-any? if lf-run+ else drop then outcome-ok ;
: tind-dependents ( target -- fvars )
  lf-run1 tb tb-view @ ['] tind-take run-each lf-tac-must 1 run-after lf-tac-must ;
: tind-generalized ( target -- target kept )
  dup tind-dependents tb tb-goal @ swap lf-goal-revert-kept swap tb tb-goal ! ;

\ ---- The eliminator applied, the motive set, the goal assigned.
: tind-goal ( -- goal ) tb tb-goal @ ;
: tind-elim ( target -- info target ) dup true lf-elim-for lf-elim-info swap ;
: tind-motive ( target motive -- target ) over >r tind-goal swap r> lf-elim-set-motive ;
: tind-closed ( f alts -- alts )
  swap tind-goal swap lf-mvar-assign lf-tac-must lf-tac-pop-main ;
: tind-app ( info target -- info alts target )
  2dup tind-goal lf-goal-tag lf-elim-app -rot 2>r tind-motive 2r> tind-closed swap ;
: tind-rest ( i target kept -- ) >r tind-elim tind-app r> lf-eval-alts ;
\ After generalizeVars, in the new goal's context (Lean's withContext).
: tind-run ( i -- )
  dup tind-target tind-generalized tind-goal ['] tind-rest lf-with-goal ;

: tind-with ( i -- ) lf-tac-focus over ['] tind-run lf-tac-step-run lf-tac-block ;
: tind-plain ( i -- ) lf-tac-focus swap ['] tind-run lf-tac-step-run lf-tac-unfocus ;
' tind-with tac-k-with lf-tactic-action!
' lf-alt-run tac-k-with lf-tactic-alt!
' lf-alts-missing tac-k-with lf-tactic-end!
' tind-plain tac-k-induction lf-tactic-action!
