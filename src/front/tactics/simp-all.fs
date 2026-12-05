\ by-simp-all, by-simp-all[ ' r1 .. ' rn ] and by-simp-all-only[ .. ]:
\ Lean's simp_all, simp_all [r1, .., rn] and simp_all only [..] (plan row
\ 9.4.8z19, simp family slice 4; spellings of docs/design/TACTIC_SIMP.md:
\ 123), a port of Lean 4.35.0's evalSimpAll
\ (src/lean/Lean/Elab/Tactic/Simp.lean:802-818):
\ - The set (mkSimpContext with SimpKind.simpAll, eraseLocal and
\   ignoreStarArg true): simp's default one with its simprocs
\   (simp/default-set.fs's lf-simp-default, its data refused error 504 as
\   simp's) or simp only's (simp/args.fs's lf-simp-only-set: eq_self and
\   iff_self, no simprocs), then the bracket's items (lf-simp-all-args:
\   -' h erases hypothesis h's rule and entry, '* is passed over).
\ - simpAll on the main goal (simp/simp-all.fs's lf-goal-simp-all):
\   closed, or the goal left; no change is Lean's error 509 "simp_all made
\   no progress".
\ - Not ported: simp_all?, simp_all!, the config options (+contextual is
\   simp_all's own default, on), the trace and the unused-argument linter
\   (a warning: the proof is the same); Lean refuses a discharger for
\   simp_all (:558-559), which LeanForth's reader never takes.
\ Lean call list: mkSimpContext -> lf-simp-default, lf-simp-only-set,
\ lf-simp-all-args; simpAll -> lf-goal-simp-all; replaceMainGoal ->
\ lf-goals0/1.
\ Untrusted: only the kernel's check of the finished term decides.
\ State: none of its own; simp's set (simp/theorems.fs) is emptied after
\ each run.

require ../tactic-api.fs
require ../simp/simp-all.fs
require ../simp/args.fs
require ../simp/default-set.fs

tac-shape-plain lf-tactic: by-simp-all constant tac-k-simp-all
s" simp_all" tac-k-simp-all lf-tactic-lean!
tac-shape-simp-list lf-tactic: by-simp-all[ constant tac-k-simp-all-rules
s" simp_all" tac-k-simp-all-rules lf-tactic-lean!
tac-shape-simp-list lf-tactic: by-simp-all-only[ constant tac-k-simp-all-only
s" simp_all" tac-k-simp-all-only lf-tactic-lean!

\ ---- mkSimpContext: the set (only? simp only's), then the items.
: tsl-set ( i only? -- ) if lf-simp-only-set else lf-simp-default then lf-simp-all-args ;
: tsl-inner ( i only? goal -- goals ) >r tsl-set r> lf-goal-simp-all lf-goals0/1 ;
: tsl-tac ( i only? goal -- goals ) ['] tsl-inner lf-dt-scoped ;
: tsl-lifted ( i only? -- ) over ['] tsl-tac lf-lift-meta-tactic ;
: tsl-ported ( i only? -- ) ['] tsl-lifted lf-tac-ported ;
: tsl-simp-all ( i -- ) false ['] tsl-ported lf-simp-default-guard ;
: tsl-simp-all-only ( i -- ) true ['] tsl-ported lf-simp-only-guard ;
' tsl-simp-all dup tac-k-simp-all lf-tactic-action! tac-k-simp-all-rules lf-tactic-action!
' tsl-simp-all-only tac-k-simp-all-only lf-tactic-action!
