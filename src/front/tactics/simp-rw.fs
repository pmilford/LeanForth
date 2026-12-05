\ by-simp-rw[ ' r1 .. ' rn ] at[ h1 .. hk |- ]: Mathlib's simp_rw [r1,
\ .., rn] at h1 .. hk ⊢ (plan row 9.4.8z19, simp family slice 3c), a port
\ of Mathlib/Tactic/SimpRw.lean:67-75 (Mathlib for Lean 4.35.0): focus on
\ the main goal; simp (failIfUnchanged := false) only at the location;
\ then for each rule in order simp only [r] at the location (simp only
\ [← r] for a rule written with <-), each Lean's simp only with its errors,
\ 500 when that rule changes nothing.
\ - Each simp only is tactics/simp-only.fs's on the main goal as it then
\   stands (simp/args.fs's lf-simp-only-set and lf-simp-rule, the places
\   read again in its context by lf-simp-locs, so at[ h ] finds the h the
\   step before made; simp/goal.fs's lf-goal-simp-with), so a rule's
\   hypothesis, and every error and unsupported case, are simp only's
\   (D.10 of docs/user/LANGUAGE_REFERENCE.md).
\ - A rule after one that closed the goal: Lean's focus leaves no goal,
\   error 90 "No goals to be solved" (lf-tac-focus, tactic-run.fs).
\ - The reader takes rw's rules (tac-shape-rules: terms and <-, at[ ]);
\   simp's items -' and '* are not simp_rw's (83). config[ ] is not
\   supported yet; the reader does not take it.
\ Lean call list: focus -> lf-tac-focus, lf-tac-unfocus; evalTactic simp
\ only, each -> lf-lift-meta-tactic of lf-simp-only-set, lf-simp-rule
\ (elabSimpArgs of the one rule), lf-simp-locs and lf-goal-simp-with
\ (failIfUnchanged false for the first); withSimpRWRulesSeq ->
\ lf-tac-args-each.
\ Untrusted: only the kernel's check of the finished term decides.
\ State: none of its own; simp's set (simp/theorems.fs) is emptied after
\ each run.

require ../tactic-api.fs
require ../simp/goal.fs
require ../simp/args.fs

tac-shape-rules lf-tactic: by-simp-rw[ constant tac-k-simp-rw
s" simp_rw" tac-k-simp-rw lf-tactic-lean!

\ ---- One simp only on the main goal goal: the places read in its context,
\ simpGoal with failIfUnchanged fail?; closed, or the new goal.
: srw-simp ( goal i fail? -- goals ) >r lf-simp-locs r> lf-goal-simp-with lf-goals0/1 ;
: srw-plain ( i goal -- goals ) swap lf-simp-only-set false srw-simp ;
: srw-rule ( i k goal -- goals )
  lf-simp-only-set -rot over swap lf-simp-rule true srw-simp ;
: srw-plain-tac ( i goal -- goals ) ['] srw-plain lf-dt-scoped ;
: srw-rule-tac ( i k goal -- goals ) ['] srw-rule lf-dt-scoped ;

\ ---- The step: focused, the plain simp only, then each rule's.
: srw-each ( i k -- ) over ['] srw-rule-tac lf-lift-meta-tactic ;
: srw-steps ( i -- )
  dup dup ['] srw-plain-tac lf-lift-meta-tactic ['] srw-each lf-tac-args-each ;
: srw-focused ( i -- ) lf-tac-focus swap srw-steps lf-tac-unfocus ;
: srw-ported ( i -- ) ['] srw-focused lf-tac-ported ;
: srw-run ( i -- ) ['] srw-ported lf-simp-only-guard ;
' srw-run tac-k-simp-rw lf-tactic-action!
