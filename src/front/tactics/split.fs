\ by-split and by-split at[ h ] (prover batch C, item 2): Lean 4.35.0's
\ evalSplit (src/lean/Lean/Elab/Tactic/Split.lean:17-50) for the
\ if-then-else it splits (meta-tactic/split.fs).
\   by-split           split: the target's first if-then-else (the
\                      innermost of the conditions) split into goals
\                      isTrue (h : c) and isFalse (h : ¬c), each target
\                      simplified with h; error 672 when there is none,
\                      or neither target changes
\   by-split at[ h ]   split at h: the same in h's type, h simplified in
\                      each goal; error 673
\ Errors (Split.lean:72-127): 672 "Tactic `split` failed: Could not split
\ an `if` or `match` expression in the goal", 673 the same "in the type
\ `T` of `h`"; each with mkCasesHint (conjunction, pair) and the trace
\ hint, then the goal. Not supported yet (99): a match Lean would split
\ (splitMatch), at[ * ] (getNondepPropHyps), several locations (Lean's
\ error "Specifying multiple targets"), a structure's cases hint, an
\ if-then-else applied to more arguments: every case the Meta layer does
\ not port, its unsupported throw made 99 (lf-tac-ported, as for cases).
\ Lean call list: liftMetaTactic -> lf-lift-meta-tactic; splitTarget? ->
\ lf-goal-split-target; splitLocalDecl? -> lf-goal-split-local;
\ getFVarId -> lf-tac-loc-fvar; throwTacticEx -> lf-tac-stop with
\ tspl-goal-detail.; mkCasesHint -> lf-split-cases-kind. The set's keys
\ live for the call (discr-keys.fs's lf-dt-scoped), the set made new
\ after it (simp/args.fs's lf-simp-only-guard).
\ Untrusted: only the kernel's check of the finished term decides.
\ State: none of its own. Loads in decimal whatever BASE is, then
\ restores it.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ../tactic-api.fs
require ../simp/args.fs
require ../meta-tactic/split.fs

672 lfa-lean
  s" Tactic `split` failed: Could not split an `if` or `match` expression in the goal"
  lfa-code: lfa-e-split-goal
673 lfa-lean
  s" Tactic `split` failed: Could not split an `if` or `match` expression in the type"
  lfa-code: lfa-e-split-hyp
tac-shape-plain-at lf-tactic: by-split constant tac-k-split
s" split" tac-k-split lf-tactic-lean!

\ ---- The errors' detail: the hints, then the goal.
: tspl-cases. ( type -- )
  lf-split-cases-kind ?dup 0= if drop exit then
  s" Hint: If you meant to destruct this " lf-pp-emit lf-pp-emit
  s\" , use the `cases` tactic instead\n\n" lf-pp-emit ;
: tspl-hints. ( type -- )
  s\" \n" lf-pp-emit tspl-cases. s" Hint: Use `set_option trace.split.failure true` "
  lf-pp-emit s" to display additional diagnostic information" lf-pp-emit ;
: tspl-goal-detail. ( goal -- outcome ) dup lf-goal-type tspl-hints. lf-tac-goal-below. ;
: tspl-hyp-detail. ( fvar goal -- outcome )
  swap lf-fvar-type tspl-hints. lf-tac-goal-below. ;
: tspl-of. ( fvar -- outcome ) s"  of " lf-pp-emit lf-tac-inline. ;
: tspl-hyp. ( fvar -- outcome )
  dup lf-fvar-type s"  " lf-pp-emit lf-tac-inline. ['] tspl-of. ok-with nip ;

\ ---- The target, or the one hypothesis.
: tspl-target ( goal -- pos neg )
  dup lf-goal-split-target if rot drop exit then
  ['] tspl-goal-detail. lf-tac-detail lfa-e-split-goal lf-tac-stop ;
: tspl-hyp-fail ( goal fvar -- )
  dup ['] tspl-hyp. lf-tac-inline swap 2 ['] tspl-hyp-detail. lf-tac-detail-n
  lfa-e-split-hyp lf-tac-stop ;
: tspl-local ( goal fvar -- pos neg )
  2dup lf-goal-split-local if 2swap 2drop exit then tspl-hyp-fail ;
\ Locations: none or the goal alone, one hypothesis; else 99.
: tspl-hyps ( i -- n )
  dup lf-tac-loc-all? if lf-tac-unported then
  dup lf-tac-loc# swap lf-tac-loc-goal? over 0> and if 1+ then ;
: tspl-split ( i goal -- pos neg )
  over tspl-hyps ?dup 0= if nip tspl-target exit then
  1 > if lf-tac-unported then swap 0 lf-tac-loc-fvar tspl-local ;
: tspl-inner ( i goal -- goals ) ['] tspl-split lf-tac-ported lf-goals2 ;
: tspl-tac ( i goal -- goals ) ['] tspl-inner lf-dt-scoped ;
: tspl-lifted ( i -- ) dup ['] tspl-tac lf-lift-meta-tactic ;
: tspl-run ( i -- ) ['] tspl-lifted lf-simp-only-guard ;
' tspl-run tac-k-split lf-tactic-action!
base !   \ the BASE this file was loaded with
