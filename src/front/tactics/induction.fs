\ t by-induction, t by-induction-with and its | alternatives, Lean's
\ induction (plan S2, design docs/design/S2_INTERFACE.md 4; moved onto the
\ tactic library by plan 9.4.8l-I, commit C4), after Lean 4.35.0's
\ Elab/Tactic/Induction.lean (evalInduction 1005, evalInductionCore 977):
\ - The target, in the main goal's context (Lean's focus first): t
\   elaborated with no expected type (lf-tac-elab-term), a free variable
\   that is not a let (anything else Lean generalizes: 99, FE5).
\ - The eliminator and its information (meta-tactic/elim.fs's
\   lf-elim-for and lf-elim-info: errors 205, 209, 99), first, as Lean's
\   evalInduction gets them before evalInductionCore.
\ - generalizeVars (Induction.lean:604-623; batch 10, item 2, and prover
\   batch A): in the main goal's context, the names of the step's
\   generalizing[ ] (tactic-syntax.fs; getFVarIds: 455 for a name the
\   context lacks), the target's forbidden set and the locals
\   getFVarSetToGeneralize takes besides it
\   (meta-tactic/generalize-vars.fs), then each name in order: one in the
\   forbidden set is 648, "Variable `x` cannot be generalized because
\   the induction target depends on it"; one in the set already (taken,
\   or named before) Lean's logged 649, "Unnecessary `generalizing`
\   argument: Variable `x` is generalized automatically"; each other
\   added. Lean's second forbidden set, the eliminator's, is empty: the
\   eliminator is a constant (getElimInfo's mkConstWithLevelParams), its
\   type closed, so its error ("... because the induction principle
\   depends on it") needs a `using` term, which has no spelling yet. The
\   set, in the context's order (lf-fvars-sorted), is reverted
\   (meta-tactic/revert.fs's lf-goal-revert-kept: their dependents with
\   them, Lean's revert) and the new goal the step's; each alternative
\   introduces them again (tactic-alts.fs).
\ - mkElimApp with the goal's tag (lf-elim-app), setMotiveArg
\   (lf-elim-set-motive: 212), the goal assigned the eliminator's
\   application, off the list.
\ - evalAlts (tactic-alts.fs's lf-eval-alts): by-induction-with checks
\   its alternatives' names and opens its block, each | runs by
\   lf-alt-run and the block's end by lf-alts-missing (206-208, 213,
\   207); by-induction puts every alternative's goal, its fields named
\   inaccessibly and the target cleared, before the goals left.
\ Lean call list: elabTerm -> lf-tac-elab-term; getUserGeneralizingFVarIds
\ -> lf-tac-loc-fvars; mkGeneralizationForbiddenSet -> lf-forbidden-set;
\ getFVarSetToGeneralize -> lf-fvars-to-generalize; throwOrLogError ->
\ lf-tac-log-fail; sortFVarIds -> lf-fvars-sorted; MVarId.revert ->
\ lf-goal-revert-kept; withContext -> lf-with-goal; getElimNameInfo ->
\ lf-elim-for, lf-elim-info; mkElimApp -> lf-elim-app; setMotiveArg ->
\ lf-elim-set-motive; MVarId.assign -> lf-mvar-assign; evalAlts ->
\ lf-eval-alts, lf-alt-run, lf-alts-missing.
\ Untrusted: only the kernel's check of the finished term decides.
\ State: a context record per run (tgv-frames). Its kinds are the
\ runner's tac-k-induction and tac-k-with (fixed kinds,
\ scripts/check-tactic-plugins.py's ownership table).

require ../tactic-api.fs
require ../meta-tactic/generalize-vars.fs

: tind-goal ( -- goal ) tb tb-goal @ ;
\ (An eliminator with index targets, Nat.le.rec: not supported yet.)
: tind-one ( info -- info ) dup lf-elim-targets# 1 <> if lf-tac-unported then ;
: tind-elim ( target -- info target ) dup true lf-elim-for lf-elim-info tind-one swap ;

\ ---- generalizeVars: the forbidden set and the set s being built.
648 lfa-lean s" Variable" lfa-code: lfa-e-gen-target
649 lfa-lean s" Unnecessary `generalizing` argument: Variable"
  lfa-code: lfa-e-gen-unneeded
begin-structure /tgv
  field: tgv-forbid     \ mkGeneralizationForbiddenSet #[target]
  field: tgv-gens       \ s: the locals to generalize so far
end-structure
/tgv context-slab: tgv-frames
: tgv ( -- frame ) tgv-frames slab-last ;
: tind-var. ( fvar c-addr u -- outcome )
  rot s"  " lf-pp-emit lf-fvar-user-name lf-tac-.name lf-pp-emit outcome-ok ;
: tind-target-dep. ( fvar -- outcome )
  s"  cannot be generalized because the induction target depends on it" tind-var. ;
: tind-auto. ( fvar -- outcome ) s"  is generalized automatically" tind-var. ;
: tind-in? ( fvar addr -- fvar flag ) @ over swap run-has? ;
: tind-refuse ( fvar xt code -- ) >r lf-tac-inline r> lf-tac-stop ;
: tind-unneeded ( fvar -- )
  ['] tind-auto. lf-tac-inline lfa-e-gen-unneeded lf-tac-log-fail ;
: tind-user ( fvar -- outcome )
  tgv tgv-forbid tind-in? if ['] tind-target-dep. lfa-e-gen-target tind-refuse then
  tgv tgv-gens tind-in? if tind-unneeded then tgv tgv-gens lf-run+! outcome-ok ;
: tind-gens ( i target -- fvars )
  swap lf-tac-loc-fvars swap lf-run1 dup lf-forbidden-set dup tgv tgv-forbid !
  lf-fvars-to-generalize tgv tgv-gens ! ['] tind-user run-each lf-tac-must
  tgv tgv-gens @ lf-fvars-sorted ;
: tind-framed ( i target -- fvars ) tgv-frames ['] tind-gens lf-with-record ;
: tind-generalized ( i target -- target kept )
  tuck tind-goal ['] tind-framed lf-with-goal tind-goal swap lf-goal-revert-kept
  swap tb tb-goal ! ;

\ ---- The eliminator applied, the motive set, the goal assigned.
: tind-motive ( target motive -- target ) over >r tind-goal swap r> lf-elim-set-motive ;
: tind-closed ( f alts -- alts )
  swap tind-goal swap lf-mvar-assign lf-tac-must lf-tac-pop-main ;
: tind-app ( info target -- info alts target )
  2dup tind-goal lf-goal-tag lf-elim-app -rot 2>r tind-motive 2r> tind-closed swap ;
: tind-rest ( i info target kept -- ) >r tind-app r> 0 lf-eval-alts ;
\ The eliminator, then generalizeVars, then the rest in the new goal's
\ context (Lean's withContext).
: tind-run ( i -- )
  dup lf-elim-target tind-elim >r over r> tind-generalized
  tind-goal ['] tind-rest lf-with-goal ;

: tind-with ( i -- ) ['] tind-run lf-elim-tactic-with ;
: tind-plain ( i -- ) ['] tind-run lf-elim-tactic ;
' tind-with tac-k-with lf-tactic-action!
' lf-alt-run tac-k-with lf-tactic-alt!
' lf-alts-missing tac-k-with lf-tactic-end!
' tind-plain tac-k-induction lf-tactic-action!
