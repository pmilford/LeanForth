\ MVarId.falseOrByContra (Lean 4.35.0, src/lean/Lean/Elab/Tactic/
\ FalseOrByContra.lean:36-71, useClassical := none), the goal operation
\ by-omega starts with (omega/omega.fs; Frontend.lean's omegaTactic):
\ - lf-goal-false-or-by-contra ( goal -- goal' | 0 ): the goal's type
\   through whnfR; False: the goal itself; a pi or Not p: intro1P at
\   default transparency, then again; another proposition: apply
\   Decidable.byContradiction (its instance found), else, on a Lean error,
\   Classical.byContradiction, then intro1 of the new goal ¬p → False;
\   no proposition: apply False.elim. 0 when an apply leaves no goal.
\ - lf-mk-by-contra-dec ( p -- e ) @Decidable.byContradiction p inst, the
\   instance synthesized (none: "failed to synthesize", 122, thrown
\   rejected); lf-mk-by-contra-cls ( p -- e ) @Classical.byContradiction p;
\ - lf-goal-refine-hole ( goal e -- g ) goal assigned e ?g, ?g a new goal
\   of the domain of e's type (refine e ?_, also by-contra's).
\ The decidable apply is this refine, so that its failure is a Lean error
\ the try catches (apply.fs's would stop the tactic): the same term.
\ The introduced hypotheses are named as the binders are, made
\ inaccessible (goal.fs's lf-goal-intro-names with no names); intro1P
\ keeps the name accessible, which changes no term.
\ Throws as meta-must.fs's words do. Untrusted: the kernel checks the
\ proof. State: none.

require ../meta-must.fs
require ../meta-config.fs
require ../term-eqv.fs
require ./goal.fs
require ./apply.fs
require ./by-cases.fs

: fbc-type-in ( goal -- t ) lf-goal-type lf-whnf-r! ;
: fbc-type ( goal -- goal t ) dup dup ['] fbc-type-in lf-with-goal ;
: fbc-false? ( t -- flag ) s" False" lf-meta-const-named? ;
: fbc-intro? ( t -- flag ) dup lf-term-pi? swap 1 s" Not" lf-meta-app-of? or ;
: fbc-intro1 ( goal -- goal' ) 0 1 lf-goal-intro-names drop ;
: fbc-intro1p ( goal -- goal' ) ['] fbc-intro1 lf-tr-default lf-meta-at ;
: fbc-one ( goals -- goal|0 )
  dup run-count dup 0= if 2drop 0 exit then 1 <> if outcome-invalid lf-must then 0 run@ ;
: lf-mk-by-contra-dec ( p -- e )
  s" Decidable.byContradiction" lf-mk-const0 over lf-mk-app swap lf-mk-decidable
  lf-synth-instance! lf-mk-app ;
: lf-mk-by-contra-cls ( p -- e )
  s" Classical.byContradiction" lf-mk-const0 swap lf-mk-app ;
: fbc-hole ( goal e -- goal e g ) 2dup lf-infer! lf-term-first@ swap lf-goal-fresh ;
: lf-goal-refine-hole ( goal e -- g )
  fbc-hole tuck lf-mk-app rot swap lf-mvar-assign lf-must ;
: fbc-dec ( goal -- goals )
  dup lf-goal-type lf-mk-by-contra-dec lf-goal-refine-hole lf-run1 ;
: fbc-cls ( goal -- goals ) s" Classical.byContradiction" lf-goal-apply-const ;
: fbc-contra ( goal -- goal'|0 )
  dup ['] fbc-dec 1 1 lf-meta-try if nip else fbc-cls then fbc-one dup if fbc-intro1
  then ;
: fbc-elim ( goal -- goal'|0 ) s" False.elim" lf-goal-apply-const fbc-one ;
: fbc-other-in ( goal t -- goal'|0 ) lf-is-prop! if fbc-contra else fbc-elim then ;
: fbc-other ( goal t -- goal'|0 ) over ['] fbc-other-in lf-with-goal ;

: lf-goal-false-or-by-contra ( goal -- goal' | 0 )
  begin fbc-type dup fbc-false? if drop exit then dup fbc-intro? while drop fbc-intro1p
  repeat
  fbc-other ;
