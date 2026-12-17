\ t by-cases and t by-cases-with and its | alternatives, Lean's cases
\ (prover batch A; the spelling of docs/project/OWNER_DECISIONS.md "Case
\ patterns", beside by-cases:, Lean's by_cases), after Lean 4.35.0's
\ Elab/Tactic/Induction.lean (evalCases :1133, evalCasesCore :1105-1130):
\ - Lean's focus first; the target in the main goal's context
\   (tactic-alts.fs's lf-elim-target: a free variable that is not a let,
\   else 99); the eliminator getElimNameInfo with induction false
\   (meta-tactic/elim.fs's lf-elim-for: the data's custom cases
\   eliminator, Nat.casesAuxOn for Nat, else C.casesOn; 646 for no
\   inductive type) and its information (lf-elim-info), the targets with
\   the implicit ones, an inductive family's indices (lf-elim-targets).
\ - mkElimApp in the goal's context with its tag (lf-elim-app-n), the
\   targets instantiated, generalizeTargetsEq over the motive's type
\   (meta-tactic/unify-eq.fs's lf-goal-generalize-targets-eq: an equation
\   per target, Eq or HEq), introN of the new variables, setMotiveArg
\   over them (lf-elim-set-motive-n, in that goal's context), the goal
\   assigned the eliminator's application, off the list.
\ - evalAlts with numEqs the targets' count and toClear the new
\   variables (tactic-alts.fs's lf-eval-alts): each alternative's
\   equations solved (unifyEqs?), an alternative they close dropped
\   (with by-cases-with, one written is 645, "is not needed"); by-cases
\   puts the others' goals, their fields named inaccessibly, before the
\   goals left; by-cases-with's | alternatives run as induction's do.
\ Lean call list: getElimNameInfo -> lf-elim-for, lf-elim-info;
\ addImplicitTargets -> lf-elim-targets; mkElimApp -> lf-elim-app-n;
\ instantiateMVars -> lf-instantiate-run; generalizeTargetsEq ->
\ lf-goal-generalize-targets-eq; introN -> lf-goal-intro-names;
\ setMotiveArg -> lf-elim-set-motive-n; MVarId.assign -> lf-mvar-assign;
\ evalAlts -> lf-eval-alts, lf-alt-run, lf-alts-missing.
\ Not supported yet (99): a target that is no free variable (Lean
\ generalizes it), cases h : e, cases .. using, a pre-tactic; (93, the
\ library's lf-unported through lf-tac-must) what the library refuses
\ (acyclic equations, a complex motive argument).
\ Untrusted: only the kernel's check of the finished term decides.
\ State: tce-frames (a frame per step running, meta-must.fs's
\ lf-with-record), in the checker context (ADR 0009).

require ../tactic-api.fs
require ../meta-tactic/unify-eq.fs

begin-structure /tce
  field: tce-info        \ the eliminator's information
  field: tce-targets     \ the targets, a run
  field: tce-f           \ the eliminator's application
  field: tce-alts        \ the alternatives' goals, a run
  field: tce-motive      \ the motive's metavariable
  field: tce-goal        \ the goal after generalizeTargetsEq and introN
  field: tce-new         \ the new variables, a run
end-structure
/tce context-slab: tce-frames
: tce ( -- frame ) tce-frames slab-last ;
: tce-n ( -- n ) tce tce-targets @ run-count ;
: tce-elim ( target -- )
  dup false lf-elim-for lf-elim-info dup tce tce-info ! swap lf-elim-targets
  tce tce-targets ! ;
: tce-app ( -- )
  tce tce-info @ tce tce-targets @ tb tb-goal @ lf-goal-tag lf-elim-app-n
  tce tce-motive ! tce tce-alts ! tce tce-f ! ;
: tce-generalized ( -- )
  tb tb-goal @ tce tce-motive @ lf-goal-type tce tce-targets @ lf-instantiate-run
  lf-goal-generalize-targets-eq 0 tce-n lf-goal-intro-names
  tce tce-new ! tce tce-goal ! ;
: tce-closed ( -- )
  tce tce-goal @ tce tce-motive @ tce tce-new @ lf-elim-set-motive-n
  tce tce-goal @ tce tce-f @ lf-mvar-assign lf-tac-must lf-tac-pop-main ;
: tce-alts-run ( i -- )
  tce tce-info @ tce tce-alts @ tce tce-new @ dup run-count 1- run@ 0 tce-n lf-eval-alts ;
: tce-run ( i -- )
  dup lf-elim-target tce-elim tce-app tce-generalized
  tce tce-goal @ ['] tce-closed lf-with-goal tce-alts-run ;
: tce-framed ( i -- ) tce-frames ['] tce-run lf-with-record ;

: tce-with ( i -- ) ['] tce-framed lf-elim-tactic-with ;
: tce-plain ( i -- ) ['] tce-framed lf-elim-tactic ;

tac-shape-term lf-tactic: by-cases constant tac-k-cases
s" cases" tac-k-cases lf-tactic-lean!
' tce-plain tac-k-cases lf-tactic-action!

1 0 tac-block-bars tac-shape-block lf-tactic: by-cases-with constant tac-k-cases-with
s" cases" tac-k-cases-with lf-tactic-lean!
' tce-with tac-k-cases-with lf-tactic-action!
' lf-alt-run tac-k-cases-with lf-tactic-alt!
' lf-alts-missing tac-k-cases-with lf-tactic-end!
