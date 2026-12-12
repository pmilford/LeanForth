\ by-simpa, by-simpa[ ' r1 .. ' rn ], by-simpa-only[ .. ] and, with a
\ term e before the word, e by-simpa-using, e by-simpa-using[ .. ],
\ e by-simpa-only-using[ .. ]: Lean's simpa, simpa [r1, .., rn],
\ simpa only [..] and their using e (simp family slice 3c, plan row
\ 9.4.8z19; spellings of docs/design/TACTIC_SIMP.md, SL4), a port of
\ Lean 4.35.0's evalSimpaCore with useReducible, evalSimpa's
\ (src/lean/Lean/Elab/Tactic/Simpa.lean:56-149, 165-166):
\ - The set (mkSimpContext, eraseLocal false): simp's default one
\   (simp/default-set.fs's lf-simp-default, its data refused error 504 as
\   simp's) or simp only's (simp/args.fs's lf-simp-only-set), then the
\   bracket's rules (lf-simp-args-from: after the term when there is one);
\   failIfUnchanged false (:77) for every simpGoal below.
\ - The main goal's target simplified (simpGoal, :82): closed, and simpa
\   is done (e is not even elaborated; Lean's linter would note that simp
\   was enough); else the goal g it leaves takes the main goal's place,
\   and in g's context:
\ - With using e (:90-138): e elaborated with no expected type,
\   postponing allowed (Tactic.elabTerm), the metavariable count before
\   it kept; e must not hold g (occursCheck: Lean's error 220 "Occurs
\   check failed: Expression" with e); a copy of g (synthetic opaque, g's
\   type and tag), g assigned it at once (Lean assigns g last, :137, so
\   that its unassigned report never names g; LeanForth's does not, and
\   nothing reads g between: the same term); e noted on the copy as h
\   (meta-tactic/note.fs's lf-goal-note) and h alone simplified: closed
\   (h became False), or the goal left, whose newest local is h's result
\   (Lean's xs[0]?.getD h: h was the newest, so its new hypothesis or h
\   itself is), renamed to an inaccessible h (mkFreshUserName, rename:
\   goals.fs's lf-goal-rename-fresh); then in that goal's context the
\   target and h's type: first the expected type's propagation of the
\   identifier's elaboration (App.lean:647-655, isDefEq in the
\   configuration in force, its answer ignored), then isDefEq at
\   reducible with synthetic opaque metavariables assignable, false
\   Lean's error 517 "Type mismatch: After simplification, term" with e,
\   h's type and the target (tactic-msg.fs's lf-has-type-after-term.);
\   e's new metavariables left open refused (logUnassignedAndAbort:
\   new-goals.fs's lf-tac-log-unassigned); the goal closed by h
\   (closeMainGoal, checkedAssign).
\ - Without using (:139-149): the newest accessible hypothesis named this
\   (findFromUserName?) simplified alone: closed, or the goal left closed
\   by MVarId.assumption; with no this, g closed by MVarId.assumption
\   (both without withAssignableSyntheticOpaque:
\   meta-tactic/assumption.fs's lf-goal-assumption-plain; none fits:
\   Lean's error 381 with the goal).
\ - Not ported: the unnecessarySimpa linter (a warning: the proof is the
\   same), simpa? and simpa! (squeeze, autoUnfold), using! (useReducible
\   false), the discharger and config options, the trace of the theorems
\   used. An identifier whose type after simp starts with an implicit
\   binder, which elaborating it would apply (App.lean), is not supported
\   yet (99), as is every refusal of simp's (tactics/simp.fs).
\ Lean call list: mkSimpContext -> lf-simp-default, lf-simp-only-set,
\ lf-simp-args-from; simpGoal -> lf-goal-simp-with; Tactic.elabTerm ->
\ lf-tac-elab-term; occursCheck -> lf-occurs-check;
\ mkFreshExprSyntheticOpaqueMVar -> lf-goal-new; MVarId.note ->
\ lf-goal-note; MVarId.rename with mkFreshUserName ->
\ lf-goal-rename-fresh; inferType -> lf-infer!; isDefEq -> lf-defeq!
\ (withReducible, withAssignableSyntheticOpaque); throwTypeMismatchError
\ -> lf-has-type-after-term.; logUnassignedAndAbort, filterOldMVars ->
\ lf-fresh-mvars, lf-tac-log-unassigned; closeMainGoal ->
\ lf-goal-checked-assign; findFromUserName? -> lf-view-named-fvar;
\ MVarId.assumption -> lf-goal-assumption-plain.
\ Untrusted: only the kernel's check of the finished term decides.
\ State: none of its own; simp's set (simp/theorems.fs) is emptied after
\ each run.

require ../tactic-api.fs
require ../simp/goal.fs
require ../simp/args.fs
require ../simp/default-set.fs
require ../meta-tactic/note.fs

517 lfa-lean s" Type mismatch: After simplification, term" lfa-code: lfa-e-simpa-mismatch

tac-shape-plain lf-tactic: by-simpa constant tac-k-simpa
s" simpa" tac-k-simpa lf-tactic-lean!
tac-shape-simp-list lf-tactic: by-simpa[ constant tac-k-simpa-rules
s" simpa" tac-k-simpa-rules lf-tactic-lean!
tac-shape-simp-list lf-tactic: by-simpa-only[ constant tac-k-simpa-only
s" simpa" tac-k-simpa-only lf-tactic-lean!
tac-shape-term lf-tactic: by-simpa-using constant tac-k-simpa-using
s" simpa" tac-k-simpa-using lf-tactic-lean!
tac-shape-term-simp-rules lf-tactic: by-simpa-using[ constant tac-k-simpa-using-rules
s" simpa" tac-k-simpa-using-rules lf-tactic-lean!
tac-shape-term-simp-rules lf-tactic: by-simpa-only-using[ constant tac-k-simpa-only-using
s" simpa" tac-k-simpa-only-using lf-tactic-lean!

\ A step's flags: only (simp only's set), using (argument 0 is e, the
\ rules after it).
1 constant tsa-f-only   2 constant tsa-f-using
: tsa-using? ( flags -- flag ) tsa-f-using and 0<> ;
: tsa-k0 ( flags -- k0 ) tsa-using? negate ;

\ ---- mkSimpContext: the set, then the rules from k0.
: tsa-set ( i flags -- )
  dup tsa-k0 swap tsa-f-only and if lf-simp-only-set else lf-simp-default then
  lf-simp-args-from ;
: tsa-target ( goal -- g | 0 ) true 0 false lf-goal-simp-with ;

\ ---- using e: elaborated, the metavariable count before it kept; the
\ occurs check (e indented, as rw's: Lean's last line names g, ?m.N).
: tsa-elab ( node -- e saved )
  lf-mvar-count swap -1 true lf-tac-elab-term lf-instantiate! swap ;
: tsa-occurs ( g e -- g e )
  2dup lf-occurs-check if exit then
  dup ['] lf-tac-indented. lf-tac-detail lfa-e-tac-occurs lf-tac-stop ;
\ gCopy, g assigned it; e noted on it as h, h alone simplified.
: tsa-copy ( g -- gcopy )
  dup lf-goal-type over lf-goal-tag lf-mctx-view lf-goal-new lf-must
  tuck lf-mvar-assign lf-must ;
: tsa-h ( -- name ) s" h" lfa-intern ;
: tsa-noted ( gcopy e -- h g' ) tsa-h swap lf-goal-note ;
: tsa-simp-local ( fvar goal -- goal' | 0 )
  swap lf-run1 false swap false lf-goal-simp-with ;

\ ---- h's result, renamed; in its goal's context the types compared.
: tsa-newest ( goal -- fvar ) lf-goal-view dup lf-view-count 1- lf-view-fvar ;
: tsa-hidden ( g'' -- g3 h ) dup tsa-newest tuck tsa-h lf-goal-rename-fresh lf-must swap ;
\ Whether elaborating h would apply it (its type a pi whose binder is
\ implicit or an instance's), or the binder's kind is not known.
: tsa-kind-applies? ( kind -- flag )
  dup lf-binder-implicit = swap lf-binder-instance = or ;
: tsa-applies? ( type -- flag )
  dup lf-term-pi? 0= if drop false exit then
  lf-pres-kind@ if tsa-kind-applies? else true then ;
: tsa-types ( g3 h -- g3 h gType hType )
  over lf-goal-type over lf-infer! dup tsa-applies? if lf-unported then ;
: tsa-defeq ( gType hType -- flag ) ['] lf-defeq! lf-with-assignable-opaque ;
: tsa-fits? ( gType hType -- flag ) 2dup lf-defeq! drop ['] tsa-defeq lf-with-reducible ;
: tsa-mismatch ( e hType gType -- )
  3 ['] lf-has-type-after-term. lf-tac-detail-n lfa-e-simpa-mismatch lf-tac-stop ;
: tsa-check ( e g3 h -- e g3 h )
  tsa-types 2dup tsa-fits? if 2drop exit then 2swap 2drop swap tsa-mismatch ;
\ logUnassignedAndAbort (filterOldMVars): e's metavariables made after
\ saved, left unassigned.
: tsa-log ( saved e -- ) swap lf-fresh-mvars lf-tac-log-unassigned ;
: tsa-close ( saved e g3 h -- ) tsa-check 2swap tsa-log lf-goal-checked-assign ;
: tsa-closed ( saved e g'' -- ) tsa-hidden over ['] tsa-close lf-with-goal ;
\ gCopy with e noted on it as h.
: tsa-noted-copy ( g e -- h g' ) swap tsa-copy swap tsa-noted ;
: tsa-using ( g node -- )
  tsa-elab -rot tsa-occurs tuck tsa-noted-copy tsa-simp-local
  ?dup if tsa-closed else 2drop then ;

\ ---- Without using: this simplified, if there is one, then assumption.
: tsa-this ( g -- fvar true | false )
  lf-goal-view s" this" lfa-intern lf-view-named-fvar ;
: tsa-assume ( g -- )
  dup tsa-this if swap tsa-simp-local ?dup 0= if exit then then
  lf-goal-assumption-plain ;

\ ---- The step: in g's context, with using or without.
: tsa-on ( i flags g -- )
  swap tsa-using? if swap 0 lf-tac-arg tsa-using else nip tsa-assume then ;
: tsa-inner ( i flags goal -- goals )
  -rot 2dup tsa-set rot tsa-target ?dup if dup ['] tsa-on lf-with-goal else 2drop then 0 ;
: tsa-tac ( i flags goal -- goals ) ['] tsa-inner lf-dt-scoped ;
: tsa-lifted ( i flags -- ) over ['] tsa-tac lf-lift-meta-tactic ;
: tsa-ported ( i flags -- ) ['] tsa-lifted lf-tac-ported ;
: tsa-run ( i flags -- )
  dup tsa-f-only and if ['] tsa-ported lf-simp-only-guard exit then
  ['] tsa-ported lf-simp-default-guard ;
: tsa-simpa ( i -- ) 0 tsa-run ;
: tsa-simpa-only ( i -- ) tsa-f-only tsa-run ;
: tsa-simpa-using ( i -- ) tsa-f-using tsa-run ;
: tsa-simpa-only-using ( i -- ) tsa-f-only tsa-f-using or tsa-run ;
' tsa-simpa dup tac-k-simpa lf-tactic-action! tac-k-simpa-rules lf-tactic-action!
' tsa-simpa-only tac-k-simpa-only lf-tactic-action!
' tsa-simpa-using dup tac-k-simpa-using lf-tactic-action!
  tac-k-simpa-using-rules lf-tactic-action!
' tsa-simpa-only-using tac-k-simpa-only-using lf-tactic-action!
