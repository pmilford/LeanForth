\ by-dsimp, by-dsimp[ ' r1 .. ' rn ] and by-dsimp-only[ .. ], each with
\ at[ h1 .. hk |- ] or at[ * ]: Lean's dsimp, dsimp [r1, .., rn] and dsimp
\ only [..] at the location (plan row 9.4.8z19, simp family slice 4;
\ spellings of docs/design/TACTIC_SIMP.md:123), a port of Lean 4.35.0's
\ evalDSimp and dsimpLocation (src/lean/Lean/Elab/Tactic/Simp.lean:
\ 820-843):
\ - The set (mkSimpContext with SimpKind.dsimp, eraseLocal false): simp's
\   default one with its simprocs (simp/default-set.fs's lf-simp-default,
\   its data refused error 504 as simp's) or simp only's (simp/args.fs's
\   lf-simp-only-set: eq_self and iff_self, no simprocs), then the
\   bracket's items (lf-dsimp-args: a definition is the name to unfold
\   alone). A theorem without the rfl tag goes in, but dsimp never uses
\   it (rflOnly).
\ - The location (lf-simp-locs): the hypotheses named and the target,
\   at[ * ] the target and every proposition nothing depends on; then
\   dsimpGoal (simp/goal.fs's lf-goal-dsimp): closed, or the new goal; no
\   change is Lean's error 514 "`dsimp` made no progress".
\ - Not ported: dsimp!, dsimp?, the config options and the trace of the
\   theorems used; Lean refuses a discharger for dsimp (:560-561), which
\   LeanForth's reader never takes.
\ Lean call list: mkSimpContext -> lf-simp-default, lf-simp-only-set,
\ lf-dsimp-args; dsimpLocation -> lf-simp-locs; dsimpGoal ->
\ lf-goal-dsimp.
\ Untrusted: only the kernel's check of the finished term decides.
\ State: none of its own; simp's set (simp/theorems.fs) is emptied after
\ each run.

require ../tactic-api.fs
require ../simp/goal.fs
require ../simp/args.fs
require ../simp/default-set.fs

tac-shape-plain-at lf-tactic: by-dsimp constant tac-k-dsimp
s" dsimp" tac-k-dsimp lf-tactic-lean!
tac-shape-simp-rules lf-tactic: by-dsimp[ constant tac-k-dsimp-rules
s" dsimp" tac-k-dsimp-rules lf-tactic-lean!
tac-shape-simp-rules lf-tactic: by-dsimp-only[ constant tac-k-dsimp-only
s" dsimp" tac-k-dsimp-only lf-tactic-lean!

\ ---- mkSimpContext: the set (only? simp only's), then the items.
: tds-set ( i only? -- ) if lf-simp-only-set else lf-simp-default then lf-dsimp-args ;
: tds-inner ( i only? goal -- goals )
  -rot over swap tds-set lf-simp-locs lf-goal-dsimp lf-goals0/1 ;
: tds-tac ( i only? goal -- goals ) ['] tds-inner lf-dt-scoped ;
: tds-lifted ( i only? -- ) over ['] tds-tac lf-lift-meta-tactic ;
: tds-ported ( i only? -- ) ['] tds-lifted lf-tac-ported ;
: tds-dsimp ( i -- ) false ['] tds-ported lf-simp-default-guard ;
: tds-dsimp-only ( i -- ) true ['] tds-ported lf-simp-only-guard ;
' tds-dsimp dup tac-k-dsimp lf-tactic-action! tac-k-dsimp-rules lf-tactic-action!
' tds-dsimp-only tac-k-dsimp-only lf-tactic-action!
