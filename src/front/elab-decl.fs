\ The declaration glue, the tactics' term hook and #check (plan S1;
\ docs/design/S1_INTERFACE.md 6-8 and 10), after Lean 4.35.0's
\ Elab/MutualDef.lean (elabHeaders, elabFunValues), Elab/Tactic/
\ ElabTerm.lean (Tactic.elabTerm, runTermElab) and Elab/BuiltinCommand.lean
\ (elabCheckCore). At end NAME a natural declaration is elaborated in
\ Lean's order and handed over (front/handover.fs); a #check is
\ elaborated where it stands.
\ - The header (elabHeaders): each parameter's type by elabType
\   (elab-term.fs), an instance binder's checks (521, 522), a free
\   variable for it whose local, named and of the kind its binder word
\   wrote, a local instance when its type is a class (local-instances.fs:
\   an instance problem of that class is then not supported yet, plan
\   FE3), is pushed on the current view (elab-binders.fs); the
\   statement by elabType; synthesizeSyntheticMVarsNoPostponing (where
\   default instances fire); instantiated; for a theorem or an axiom
\   (levelMVarToParamHeaders, elabAxiom) its level metavariables named
\   u_1, u_2 .. over the header closed over the parameters (elab-level.fs's
\   lf-level-mvar-to-param), the closed header rebuilt as levelMVarToParam
\   rebuilds it (mvars.fs's lf-instantiate-named), binders included, and
\   the closed header kept as the declaration's type (header.type,
\   annotations kept), then opened again as elabFunValues opens it
\   (forallBoundedTelescope header.type with cleanupAnnotations := true,
\   MutualDef.lean:536, Meta/Basic.lean:1497): each parameter put on a new
\   free variable of its rebuilt binder's type with the optParam,
\   autoParam, outParam and semiOutParam at its top taken off (term-
\   eqv.fs's lf-meta-cleanup-annotations), the statement the body over
\   them; a def's header, which has no level metavariable to name, is
\   opened again the same way. A statement left
\   with a metavariable, term or level (a definition's level one: Lean
\   names those after the value, and a Prop-typed one's at the header),
\   is not supported yet (139, plan S5).
\ - lf-front-by-statement ( -- type statement ) (tactic-run.fs's hook)
\   is the declaration's type and the header's statement in the
\   parameters' context; lf-front-elaborate ( -- type value )
\   (handover.fs's hook) adds the proof by elabTermEnsuringType against
\   the statement (a coercion is 131), synthesizeSyntheticMVarsNoPostponing
\   and instantiation, the value closed over the parameters (mkLambdaFVars
\   xs val: tactic-run.fs's lf-front-close-value; an axiom's value is -1)
\   and the declaration's type.
\ - lf-tac-elab ( node expected postpone? -- term outcome )
\   (tactic-core.fs's hook, S2_INTERFACE 7): Lean's Tactic.elabTerm,
\   elabTerm against expected (-1: none; any other value is a term), then
\   synthesizeSyntheticMVars, postponing when postpone? is true (Lean's
\   mayPostpone) else not, the term instantiated. A failure stops the run
\   at the tactic's word with the elaboration error (its position as the
\   second one). Term.withSynthesize's end, which S2's rewriting needs,
\   is elab-pending.fs's }lf-elab-synth.
\ - lf-tac-elab-as-type ( node -- type outcome ) (tactic-core.fs's hook):
\   Term.elabType (lf-elab-type), then synthesizeSyntheticMVars with
\   postpone := .partial, the type instantiated, a failure stopping the
\   run as lf-tac-elab's does (have's, let's and suffices' type, plan row
\   TB2).
\ - #check (BuiltinCommand.lean:434), a natural word outside declarations
\   (Lean has #check only as a command, Parser/Command.lean: inside a
\   declaration in a term position it is error 140, Lean's "unexpected
\   token '#check'; expected term"; in a tactic block, where Lean's parser
\   would end the block before it, error 141): TERM #check elaborates
\   TERM with no expected type,
\   synthesizeSyntheticMVarsNoPostponing leaving stuck instance problems,
\   instantiates, and prints "TERM : TYPE" on a line, as the goals print
\   terms (a print that fails stops the run as a Meta step's failure).
\   Not supported yet: a constant alone (Lean prints its
\   signature), a term with a metavariable left (137); Lean's Meta.check
\   of the term is not ported (plan S2's meta-check.fs), the kernel never
\   sees the term. lf-elab-checks ( -- n ) counts the #check lines of the
\   run (cli/leanforth.fs: a text of only #check lines checks nothing and
\   ends with exit 0).
\ - Each declaration and each #check starts with the elaborator's state
\   empty and the budget full (meta-config.fs, --elab-fuel); elaboration
\   runs in the elaborator's Meta configuration (foApprox and ctxApprox,
\   default transparency), the configuration before it given back after:
\   lf-elab-configured ( i*x xt -- j*x ) runs xt so (also the tactics'
\   own Term elaboration: elab-calc.fs's calc steps).
\ Errors stop the run (author/errors.fs) at end NAME, at the tactic's
\ word or at #check: the elaborator's recorded error (125-139, the Meta
\ layer's 100, 60) with the position it was at, else by outcome (no room
\ 60, fuel 138, unsupported 139, invalid 76). Untrusted: only the
\ kernel's check of the declarations handed over decides anything.
\ State: the record edc (the #check count), in the checker context (ADR
\ 0009). Loads in decimal whatever BASE is, then restores it.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ../lib/lib.fs
require ../core/terms.fs
require ../core/local-context.fs
require ../present/print-job.fs
require ../present/term-printer.fs
require ../author/errors.fs
require ../author/declarations.fs
require ../author/scopes.fs
require ./syntax.fs
require ./mvars.fs
require ./term-eqv.fs
require ./lctx-views.fs
require ./meta-config.fs
require ./reader.fs
require ./handover.fs
require ./tactic-run.fs
require ./tactic-msg.fs
require ./tactic-core.fs
require ./elab-pending.fs
require ./elab-app.fs
require ./elab-term.fs
require ./elab-binders.fs
require ./local-instances.fs

begin-structure /edc
  field: edc-checks      \ #check lines run in this run
  field: edc-type        \ the declaration's type: its header closed (edc-reopened)
end-structure
/edc context-record: edc
: lf-elab-checks ( -- n ) edc edc-checks @ ;

\ ---- A fresh start: the elaborator's state empty, the budget full.
: lf-elab-reset ( -- )
  lf-elab-pending-reset lf-elab-app-reset lf-elab-term-reset lf-meta-budget-start ;
action-of lfa-declaration-fresh constant edc-fresh-before
: edc-fresh ( -- ) edc-fresh-before execute lf-elab-reset -1 edc edc-type ! ;
' edc-fresh is lfa-declaration-fresh
action-of lfa-run-fresh constant edc-run-before
: edc-run-fresh ( -- ) edc-run-before execute 0 edc edc-checks ! ;
' edc-run-fresh is lfa-run-fresh

\ ---- The elaborator's configuration while xt runs, given back after;
\ the caller's holesAsSyntheticOpaque and assignSyntheticOpaque kept
\ (tactic-core.fs's elabTermWithHoles sets both around Tactic.elabTerm);
\ the transparency the tactic's block runs at (meta-must.fs's
\ lf-tac-transparency: default, but inside a with_reducible block the
\ runner's frame's, as Lean's elaborator reads it; plan row 9.4.8z12).
: edc-kept ( -- flags ) lf-defeq-flags lf-holes-opaque lf-defeq-opaque or and ;
: lf-elab-configured ( i*x xt -- j*x )
  edc-kept lf-defeq-elab or lf-tac-transparency lf-meta-with ;

\ ---- Errors: the run stops at the current token (end NAME, #check).
\ (A failure no step recorded, a print's, has no second position: -1.)
\ An error whose message shows a term (129): the term, instantiated,
\ indented on the next line (Lean's indentExpr), as the error's detail
\ (tactic-core.fs's lf-tac-elab-detail; lf-tac-detail drops a detail
\ whose printing failed).
: edc-fail ( outcome -- ) lf-tac-elab-detail lf-elab-code swap lfa-fail-see ;
: edc-must ( outcome -- ) dup ok? if drop else edc-fail then ;

\ ---- The header: parameters and statement. Each parameter is
\ elab-binders.fs's binder step (elabBinderViews: an instance binder's
\ checks; withLocalDecl, a local instance when its type is a class).
: edc-binder ( slot -- outcome ) lfa-binder lfa-binder-parts lf-elab-binder ;
\ The parameters: the binders open at := (an axiom, which has no :=, all
\ binders open at end).
: edc-params ( -- n ) lfa-params dup 0< if drop lfa-depth then ;
: edc-binders ( -- outcome ) edc-params ['] edc-binder ok-each ;
: edc-holes ( type -- type outcome ) lfa-e-elab-step lf-elab-closed ;
\ The synthetic metavariables synthesized in mode, then the term instantiated.
: edc-finish ( term mode -- term outcome )
  lf-elab-synthesize dup ok? 0= if nip no-result exit then drop
  lf-instantiate-mvars lf-elab-meta ;
\ The header named (levelMVarToParamHeaders, MutualDef.lean:1148-1160):
\ levelMVarToParam over the closed header, binders included; the closed
\ header kept as the declaration's type (header.type); then the header
\ opened again on it (elabFunValues' forallBoundedTelescope with
\ cleanupAnnotations := true, MutualDef.lean:536, Meta/Basic.lean:1497):
\ each parameter's local put on a new free variable of its rebuilt
\ binder's type, its annotations at the top cleaned (Expr.lean:1754), in
\ place (mvars.fs's lf-mctx-retype), the body over them. The current
\ view's locals are the parameters, one per pi of the closed header
\ (edc-binders makes each of the default kind: no implementation detail,
\ which lf-front-close-type would skip).
: edc-retyped ( pi x -- body )
  over lf-term-first@ lf-meta-cleanup-annotations lf-mctx-retype lf-must
  lf-meta-open lf-must ;
: edc-param ( pi i -- body ) lf-mctx-view swap lf-view-fvar edc-retyped ;
: edc-reopen ( type -- type' ) lf-mctx-view lf-view-count 0 ?do i edc-param loop ;
: edc-reopened ( type -- type' outcome )
  dup edc edc-type ! ['] edc-reopen 1 1 lf-meta-catch ;
: edc-to-params ( type -- type outcome )
  lf-front-close-type dup lf-level-mvar-to-param ['] lf-instantiate-named ok-apply
  ['] edc-reopened ok-apply lf-elab-meta ;
\ A def's level metavariable, in a binder's type or the statement: Lean
\ names it after the value, which is not ported yet (139; statement
\ review D1, 2026-12-02: one only in a binder's type was left to 74). The
\ place is the statement's, so the detail names the header (re-check F-3).
: edc-def-hole ( -- outcome )
  s" a level hole in the header: a def's universes are named after its value"
  lfa-detail+ lfa-e-elab-step lf-elab-fail ;
: edc-def-levels ( type -- type outcome )
  dup lf-front-close-type lf-level-mvar-first ok-then? 0= if nip no-result exit then
  if edc-def-hole else lf-front-close-type edc-reopened then ;
: edc-named ( type -- type outcome )
  lfa-this-kind lf-decl-def = if edc-def-levels else edc-to-params then ;
: edc-statement ( -- type outcome )
  lf-front-statement lf-elab-type ok-then? 0= if no-result exit then
  lf-postpone-no edc-finish ['] edc-named ok-apply ['] edc-holes ok-apply ;
: edc-header ( -- type statement )
  edc-binders edc-must edc-statement edc-must edc edc-type @ swap ;
: edc-by-statement ( -- type statement ) ['] edc-header lf-elab-configured ;
' edc-by-statement is lf-front-by-statement

\ ---- A term proof (elabFunValues), or an axiom's statement alone.
: edc-value ( type -- value outcome )
  lf-front-proof swap lf-elab-ensuring ok-then? 0= if no-result exit then
  lf-postpone-no edc-finish ;
: edc-axiom? ( -- flag ) lf-front-proof 0< ;
: edc-whole ( -- type value )
  edc-header edc-axiom? if drop -1 exit then edc-value edc-must lf-front-close-value ;
: edc-elaborate ( -- type value ) ['] edc-whole lf-elab-configured ;
' edc-elaborate is lf-front-elaborate

\ ---- The tactics' hook (Tactic.elabTerm).
: edc-mode ( postpone? -- mode ) if lf-postpone-yes else lf-postpone-no then ;
\ (With no postponing after it: elab-term.fs's lf-elab-final, a ⟨ ⟩ of
\ unknown type at the root Lean's error 462.)
: edc-elab ( node expected postpone? -- term outcome )
  if lf-elab-term else lf-elab-final then ;
: edc-tac-run ( node expected postpone? -- term outcome )
  dup >r edc-elab ok-then? 0= if r> drop no-result exit then r> edc-mode edc-finish ;
: edc-tac-with ( i*x xt -- term outcome )
  lf-elab-configured dup lf-tac-elab-must ;
: edc-tac-elab ( node expected postpone? -- term outcome ) ['] edc-tac-run edc-tac-with ;
' edc-tac-elab is lf-tac-elab
\ Term.elabType, then synthesis with postpone := .partial (have's type).
: edc-finish-partial ( type -- type outcome ) lf-postpone-partial edc-finish ;
: edc-tac-type ( node -- type outcome ) lf-elab-type ['] edc-finish-partial ok-apply ;
: edc-tac-elab-type ( node -- type outcome ) ['] edc-tac-type edc-tac-with ;
' edc-tac-elab-type is lf-tac-elab-as-type
\ The pending list in a tactic's saved state, as Lean's Term.saveState
\ holds pendingMVars (tactic-run.fs's tac-state:; review N4 of 2026-11-18).
' lf-elab-pending-keep ' lf-elab-pending-kept tac-state:

\ ---- #check.
: edc-printed ( term -- outcome ) ['] type true lf-print-to ;
: edc-check-line ( term type -- )
  swap edc-printed edc-must ."  : " edc-printed edc-must cr ;
: edc-signature? ( node -- flag ) syn-kind@ syn-k-const = ;
: edc-printable ( term -- term outcome ) lfa-e-elab-print lf-elab-closed ;
: edc-check-term ( node -- term outcome )
  -1 lf-elab-final ok-then? 0= if no-result exit then
  lf-postpone-check lf-elab-synthesize dup ok? 0= if nip no-result exit then drop
  lf-instantiate-mvars lf-elab-meta ['] edc-printable ok-apply ;
: edc-check-type ( term -- term type outcome )
  dup lf-infer lf-elab-meta ok-then? 0= if no-result exit then
  lf-instantiate-mvars lf-elab-meta ;
: edc-checked ( node -- )
  dup edc-signature? if syn-at@ lfa-e-elab-print lfa-fail-see exit then
  dup syn-at@ lf-elab-at! edc-check-term edc-must edc-check-type edc-must edc-check-line ;
: edc-w-check ( value -- )
  lf-elab-reset 1 edc edc-checks +! lfn>syntax ['] edc-checked lf-elab-configured ;
\ Inside a list (author/scopes.fs's brackets: a command is never an item)
\ 458 at the list's word; inside a declaration: in its tactic block
\ (after by) 141, else 140.
: edc-check-here ( -- code )
  lf-front-by 0< if lfa-e-check-here else lfa-e-check-in-by then ;
: edc-w-check-natural ( -- )
  lfa-brackets-closed lfa-inside? 0= edc-check-here lfa-must 1 lfa-args edc-w-check ;
' edc-w-check-natural lfa-natural! #check

base !   \ the BASE this file was loaded with
