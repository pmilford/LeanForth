\ A value noted as a hypothesis, and the occurs check (simp family slice
\ 3b, plan row 9.4.8z19; simpa's goal operations), a port of Lean 4.35.0's
\ src/lean/Lean/Meta/Tactic/Assert.lean and Util/OccursCheck.lean:
\   lf-goal-note ( goal name value -- fvar goal' )  MVarId.note
\       (Assert.lean:34-36, t? none): value's type (inferType, in the
\       current context, as Lean's: simpa's is goal's), then
\       assert.fs's lf-goal-assert (MVarId.assert, :22-31: checkNotAssigned
\       first; goal assigned ?n value, ?n a new synthetic opaque goal of
\       (name : type) -> target with goal's tag), then intro1P (Intro.lean:
\       166, intro1Core with preserveBinderNames, :116-117: the binder's
\       name name kept as it is, accessible; goal.fs's lf-goal-intro-names
\       given that name, which it takes as it is, :108): fvar the new
\       hypothesis name : type, goal' the goal under it. name is a name
\       (author/declarations.fs's lfa-intern), never 0 or _.
\   lf-occurs-check ( mvar e -- flag )  occursCheck (OccursCheck.lean:
\       18-48): true when e does not hold the metavariable mvar, directly
\       or through an assignment or a delayed assignment's pending
\       metavariable (mvars.fs's lf-mvar-occurs?, a walk on lib/frame.fs:
\       its refusal, full or unsupported, thrown)
\ Lean call list: inferType -> lf-infer! (meta-must.fs);
\ MVarId.assert -> lf-goal-assert (assert.fs); intro1P ->
\ lf-goal-intro-names (goal.fs) with the binder's own name;
\ occursCheck -> lf-mvar-occurs? (mvars.fs).
\ Throws as meta-must.fs's words do (a failure of the words it calls).
\ Untrusted: only the kernel's check of the finished term decides.
\ State: none of its own. Loads in decimal whatever BASE is, then
\ restores it.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ../../lib/lib.fs
require ../../lib/runs.fs
require ../mvars.fs
require ../meta-must.fs
require ./goal.fs
require ./assert.fs

\ ---- MVarId.note: assert value as name, then intro1P keeping the name.
: mnt-typed ( goal name value -- goal name type value ) dup lf-infer! swap ;
: mnt-intro1 ( goal name -- fvar goal' ) lf-run1 1 lf-goal-intro-names 0 run@ swap ;
: lf-goal-note ( goal name value -- fvar goal' )
  over >r mnt-typed lf-goal-assert r> mnt-intro1 ;

\ ---- occursCheck.
: lf-occurs-check ( mvar e -- flag ) lf-mvar-occurs? lf-must 0= ;
base !   \ the BASE this file was loaded with
