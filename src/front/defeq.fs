\ Term unification of the front end (plan FE1c; ADR 0021 D6): a port of
\ Lean 4.35.0's Meta isDefEq (Lean/Meta/ExprDefEq.lean, isExprDefEqAuxImpl
\ under checkpointDefEq, Lean/Meta/Basic.lean), in Lean's order, over the
\ term store, with no use of src/kernel/.
\ lf-meta-defeq ( t s -- flag outcome ) is Lean's isDefEq t s:
\ - isDefEqQuick: unused lets dropped; literals by value (Nat literals
\   as unsigned cells, string literals by their text); Sorts by
\   level unification (level-defeq.fs); lambdas and pis equal node for
\   node (term-eqv.fs), else binder by binder: each pair of domains
\   opened with one new free variable of the first, then the domains
\   compared in order, then the bodies; free variables: the same one, a
\   let variable undef, else proof irrelevance; any other pair equal
\   node for node or by eta (fun x => f x and f), else, with a
\   metavariable at a head: an assigned head instantiated, a delayed
\   one expanded, the same metavariable's arguments compared, an
\   assignable one assigned (processAssignment, below), two that are
\   not assignable proof-irrelevant or not equal;
\ - proof irrelevance (isProofQuick, prop-quick.fs; isProp, fun-info.fs):
\   two proofs of equal propositions are equal;
\ - whnfCore of both sides (whnf.fs) and again when either changes;
\   both instantiated;
\ - eta (fun x => t against s whose type is a pi), projections
\   (isDefEqProj: two of one structure and field by isDefEqProjDelta,
\   defeq-delta.fs; field 0 of a one-field structure against v by
\   isDefEqSingleton), then whnfCore again, isDefEqNat (with no free
\   variable and no metavariable on either side, a side reduceNat?
\   folds, whnf.fs's lf-meta-reduce-nat?, compared again: Nat.succ 7
\   against 8 is true), Nat offsets
\   (isDefEqOffset, nat-offset.fs: Nat.succ ?a against Nat.succ (k + 1)
\   assigns ?a := k + 1), two constants by name and universe levels, two
\   applications by their heads and arguments (isDefEqApp and
\   isDefEqArgs: explicit arguments first, implicit ones after, proofs
\   left to proof irrelevance, higher-order out-parameters and the
\   parameters that depend on them last, under getFunInfoNArgs,
\   fun-info.fs), then
\   Lean's late cases (a structure with no fields: isDefEqUnitLike)
\   and the stuck metavariables of isDefEqOnFailure.
\ - processAssignment: ?m a1 .. an =?= v with a1 .. an distinct free
\   variables out of ?m's scope is ?m := fun a1 .. an => v
\   (checkAssignment, mkLambdaFVars with eta, assign-check.fs), the
\   types compared first (checkTypesAndAssign); otherwise first-order
\   approximation under foApprox (?m a1 .. an =?= f b: an =?= b and
\   ?m a1 .. an-1 =?= f, under a checkpoint; on failure v unfolded and
\   tried again) and, with no arguments, the constant assignment;
\   processAssignment' retries with whnf's value.
\ Each checkpointDefEq of Lean is a mark of mvars.fs, rolled back when
\ its answer is false and on any failure, kept when true; each
\ withNewMCtxDepth a depth scope, rolled back at its end.
\ Configuration (meta-config.fs, Lean's Meta.Config read as getConfig):
\ lf-defeq-flags! (foApprox, ctxApprox, quasiPatternApprox, constApprox,
\ isDefEqStuckEx, ...), lf-defeq-mode! (the transparency); implicit
\ arguments and metavariable types are compared at implicit transparency
\ or above, as Lean's withImplicitConfig. Each comparison spends one step
\ of meta-config.fs's budget too.
\ The stuck signal (meta-config.fs, lf-meta-stuck), under isDefEqStuckEx:
\ raised where both heads are metavariables neither side may assign and
\ proof irrelevance cannot decide (ExprDefEq.lean:2118), where
\ isDefEqOnFailure meets a stuck metavariable of an outer depth that
\ synthPending leaves (2182), and by level unification
\ (level-defeq.fs); every mark rolls back on it and it passes on as the
\ answer's outcome. Caught only as Lean does: isDefEqAppFallback (2393)
\ catches isDefEqOnFailure's, tries the late cases and raises it again
\ unless one answers true (isDefEqOnFailure changes nothing here, so
\ Lean's restore is the identity); lf-meta-defeq-guarded ( t s -- flag
\ outcome ), Lean's isDefEqGuarded, answers false for it alone.
\ Never a guess, answered unsupported (plan FE1c, FE1d2, FE1e): an
\ unfoldable definition at either head (lazy delta reduction, FE1d2's
\ facts), two projections of one field under isDefEqStuckEx (Lean's
\ inTypeClassResolution, below), a string literal's projection
\ (projectCore?), isDefEqNat's reduceNat? of Nat.pow with an exponent
\ above 256, structure eta for a structure-like type,
\ isDefEqOnFailure's comparison again after synthPending fills a stuck
\ metavariable (unstuckMVar), an instance-typed metavariable's types
\ that differ at instances transparency where its type is a pi or its
\ value's spine holds a let (checkTypesAndAssign's instance-typed
\ branch, ported otherwise: S1 appendix D), a
\ string literal against String.ofList (isDefEqStringLit), the steps of
\ the files above that answer unsupported, quasi-pattern assignments
\ (isTypeCorrect) and constApprox. Levels are compared as Lean's
\ expression unifier compares them, with no checkpoint of their own
\ (level-defeq.fs's lf-meta-level-defeq-aux): a false level list keeps
\ the assignments it made, for processAssignment's retry too. Caches are
\ not kept: they change no answer.
\ Unification hints (isDefEqOnFailure's tryUnificationHints): the hint
\ table is not read (an export does not carry it). With the data of Init
\ alone, Init's only hint, Not p =?= p → False (Init/Hints.lean), is
\ tried as Lean tries it (de-hint-try: its candidate checked at reducible
\ with hints off, under a checkpoint); with another library's data a
\ failure with a definition or a projection node at the head of either
\ side answers unsupported, never false (Mathlib's 27 hints are keyed at
\ Shrink, a definition, and at projections; MF1,
\ tests/front/unif-hints.lean, listed in ELABORATION_DATA.md). Inside a
\ hint's check the stuck signal answers unsupported (de-hint-stuck);
\ synthPending runs there with unificationHints off, as in Lean
\ (de-pending). A library with a hint keyed at a
\ constructor, an inductive type or a variable is not covered: it needs
\ the hint table first (plan FE1c).
\ Machine: each Lean call is an activation with registers (t, s, x, y
\ and a mark) and an entry step; a call pushes the caller's registers
\ and its continuation on the heap stack de-frames; a return pops them
\ and runs the continuation with the answer (an LBool); arrays an
\ activation keeps (binders, arguments) wait on the heap stack de-cells.
\ No host recursion (plan task 6.2.0). Fuel: each comparison spends one;
\ lf-defeq-fuel! sets a call's limit (0: lf-defeq-default-fuel).
\ Outcomes: ok with the flag; lf-meta-stuck and unsupported as above;
\ exhausted (the call's fuel or the budget spent); full; invalid for
\ terms that are not live, for a broken step and for a mark or depth
\ scope that cannot be closed. On any failure every assignment made is
\ rolled back, every new depth left; after every call the local context
\ and its view are as on entry (binders' free variables dropped).
\ lf-defeq-why ( -- c-addr u ): after an unsupported answer, the step
\ that refused (the first one named: a Lean function, with the case, or
\ the Meta call that answered unsupported; "a Meta step" for an unnamed
\ one; a failed synthesis hook's own step, else synthPending); empty
\ after any other answer. A diagnosis for harnesses (simp-init.fs): it
\ changes no answer.
\ Untrusted front-end code: only the kernel's check of a finished term
\ decides anything.
\ State: the record df and the slabs de-frames, de-cells, de-saved and
\ de-spine (a spine's scratch within one step), in the checker context
\ (ADR 0009); one unification at a time per
\ context, but for the synthesis hooks (synth.fs), which unify while
\ this machine is set aside on de-saved.
\ Loads in decimal whatever BASE is, then restores it.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ../lib/lib.fs
require ../core/terms.fs
require ../core/levels.fs
require ../core/local-context.fs
require ../core/mvar-leaves.fs
require ../core/constant-references.fs
require ../core/let-terms.fs
require ../core/literals.fs
require ../core/projections.fs
require ../core/input.fs
require ../present/binder-table.fs
require ./mvars.fs
require ./instantiate.fs
require ./meta-spine.fs
require ./meta-config.fs
require ./meta-env.fs
require ./reduce-nat.fs
require ./whnf.fs
require ./infer.fs
require ./level-defeq.fs
require ./term-eqv.fs
require ./prop-quick.fs
require ./assign-check.fs
require ./nat-offset.fs
require ./fun-info.fs
require ./term-find.fs
require ./discr-keys.fs

1000000 constant lf-defeq-default-fuel

begin-structure /df
  field: df-k        \ the continuation the next call returns to: with the
  field: df-t        \ registers t, s, x, y, the mark and the mode, the
  field: df-s        \ cells a frame keeps (de-regs)
  field: df-x
  field: df-y
  field: df-m        \ the activation's open mark, or 0
  field: df-mode     \ the transparency
  field: df-flags    \ and the flags the activation's Meta calls run with
  field: df-next    \ de-run, de-ret, de-done or de-stall
  field: df-entry    \ the step that starts the activation
  field: df-result   \ the answer being returned
  field: df-limit    \ fuel per call (a unit-test setting); 0: the default
  field: df-fuel
  field: df-outcome  \ ok, or the failure that ended the call
  field: df-flags0   \ the flags the call started with
  field: df-view0    \ the local context on entry
  field: df-mark0    \ and the term mark (lf-lctx-drop's) on entry
  field: df-why      \ the step that refused: a counted string, or 0
end-structure
/df context-record: df
8 cells constant de-regs
begin-structure /de-frame       \ a call's saved activation
  de-regs +field fr-regs        \ the registers df-k .. df-flags
  field: fr-scope               \ the callee's depth scope, or 0
end-structure
/de-frame context-slab: de-frames
1 cells context-slab: de-cells
: lf-defeq-fuel! ( n -- ) df df-limit ! ;

\ ---- Registers.
: de-t ( -- t ) df df-t @ ;   : de-s ( -- s ) df df-s @ ;
: de-x ( -- x ) df df-x @ ;   : de-y ( -- y ) df df-y @ ;   : de-m ( -- m ) df df-m @ ;
: de-t! ( t -- ) df df-t ! ;   : de-s! ( s -- ) df df-s ! ;
: de-y+ ( -- ) 1 df df-y +! ;
: de-flag? ( bit -- flag ) lf-meta-flag? ;
\ isAssignable, not isReadOnlyOrSyntheticOpaque (Meta/Basic.lean:1009,
\ ExprDefEq.lean:1895): a live metavariable of the context's depth, a
\ synthetic opaque one only under assignSyntheticOpaque (lf-defeq-opaque).
: de-at-depth? ( mvar -- flag ) lf-mvar-depth if lf-mctx-depth = else false then ;
: de-assignable-mvar? ( mvar -- flag )
  lf-defeq-opaque de-flag? if de-at-depth? else lf-mvar-assignable? then ;

\ ---- The machine.
0 constant de-run  1 constant de-ret  2 constant de-done  3 constant de-stall
: de-next! ( state -- ) df df-next ! ;
: de-aborted? ( -- flag ) df df-next @ de-done = ;
\ The reason of an unsupported answer (lf-defeq-why), named just before
\ the abort it explains; the first one named stays.
: de-why! ( cstr -- ) de-aborted? df df-why @ or if drop else df df-why ! then ;
\ Inside a hint's check (de-hinted's activations: unificationHints off
\ in this call, not in the configuration it started with) the stuck
\ signal is unsupported: Lean's isDefEqAppFallback catches it there and
\ tries the late cases (ExprDefEq.lean:2401), which this machine cannot
\ do. A call that starts with hints off (a synthesis inside a hint's
\ check) has no hint's check of its own: its stuck signal passes on.
: de-hints-off? ( flags -- flag ) lf-meta-no-hints and 0<> ;
: de-in-hint? ( -- flag )
  df df-flags @ de-hints-off? df df-flags0 @ de-hints-off? 0= and ;
: de-hint-stuck ( outcome -- outcome' )
  dup lf-meta-stuck = de-in-hint? and 0= if exit then
  drop c" tryUnificationHints (stuck)" de-why! outcome-unsupported ;
: de-abort ( outcome -- )
  de-aborted? if drop exit then de-hint-stuck df df-outcome ! de-done de-next! ;
: de-refuse ( cstr -- ) de-why! outcome-unsupported de-abort ;
: de-as ( outcome cstr -- outcome ) over outcome-unsupported = if de-why! else drop then ;
: de-why ( -- cstr ) df df-why @ ?dup 0= if c" a Meta step" then ;
: lf-defeq-why ( -- c-addr u )
  df df-outcome @ outcome-unsupported = if de-why count else 0 0 then ;
: de-must ( x outcome -- x flag ) dup ok? if drop true else de-abort false then ;
: de-made ( x true | false -- x flag ) dup 0= if outcome-full de-abort -1 swap then ;
: de-return ( r -- ) de-aborted? if drop exit then df df-result ! de-ret de-next! ;
: de-no ( -- ) lf-lb-false de-return ;
: de-pass ( r -- ) de-return ;
: de-then ( k -- ) df df-k ! ;
: de-frame ( -- addr ) de-frames dup slab-count 1- swap slab-at ;
: de-save ( -- outcome )
  1 de-frames slab-claim ok-then? 0= if exit then
  de-frames slab-at df df-k over fr-regs de-regs move 0 swap fr-scope ! outcome-ok ;
: de-regs! ( t s entry -- )
  df df-entry ! de-s! de-t! 0 df df-x ! 0 df df-y ! de-run de-next! ;
: de-invoke ( t s entry -- )
  de-aborted? if drop 2drop exit then
  de-save dup ok? 0= if de-abort drop 2drop exit then drop 0 df df-m ! de-regs! ;
: de-fuel? ( -- flag ) df df-fuel cell-spend? ;
: de-spend? ( -- flag )
  de-fuel? dup if drop lf-meta-spend? then dup 0= if outcome-exhausted de-abort then ;
: de-goto ( t s entry -- ) de-aborted? de-spend? 0= or if drop 2drop exit then de-regs! ;
defer de-solve-x ( -- )   \ isExprDefEqAux
defer de-top-x ( -- )     \ isDefEq: isExprDefEqAux under a checkpoint
: de-solve ( t s k -- ) de-then ['] de-solve-x de-invoke ;
\ The step entry on the registers t and s, its answer to the continuation
\ k; and a continuation's answer r: undef goes on with the step xt, any
\ other is returned.
: de-call ( k entry -- ) swap de-then de-t swap de-s swap de-invoke ;
: de-undef-do ( r xt -- ) over lf-lb-undef = if nip execute else drop de-return then ;
\ A continuation's answer r: true is returned, any other goes on with xt.
: de-true-or ( r xt -- )
  swap lf-lb-true = if drop lf-lb-true de-return else execute then ;
\ The callee of the last call runs at implicit transparency or above,
\ or one depth deeper (withNewMCtxDepth: a depth scope, its handle in the
\ frame's fr-scope, closed when the callee returns or the call fails).
: de-rank ( mode -- n )
  case lf-tr-none of 0 endof  lf-tr-reducible of 1 endof  lf-tr-instances of 2 endof
    lf-tr-implicit of 3 endof  lf-tr-default of 4 endof  5 swap endcase ;
\ withImplicitConfig and withExactInstancesConfig (ExprDefEq.lean:330,
\ 419) also put whnfCore's settings at their defaults (meta-config.fs).
: de-defaults ( -- ) df df-flags @ lf-meta-defaults df df-flags ! ;
: de-bump ( -- ) de-defaults
  df df-mode @ de-rank lf-tr-implicit de-rank < if lf-tr-implicit df df-mode ! then ;
: de-deeper ( -- )
  de-aborted? if exit then
  false lf-mctx-depth{ de-must if de-frame fr-scope ! else drop then ;
: de-pop ( -- k scope )
  de-frame dup fr-regs df df-k de-regs move fr-scope @ df df-k @ swap
  de-frames slab-drop ;
: de-shallow ( scope -- flag )
  ?dup 0= if true exit then }lf-mctx-depth dup ok? if drop true else de-abort false then ;
: de-resume ( -- ) de-pop de-shallow if df df-result @ swap execute else drop then ;
: de-ret-step ( -- ) de-frames slab-count 0= if de-done de-next! else de-resume then ;
: de-step ( -- )
  df df-next @ de-stall de-next! de-run = if df df-entry @ execute else de-ret-step then
  df df-next @ de-stall = if outcome-invalid de-abort then ;
: de-loop ( -- ) begin df df-next @ de-done <> while de-step repeat ;
\ Marks: checkpointDefEq keeps the assignments when the answer is true.
: de-mark? ( -- flag )
  lf-mctx-mark dup ok? if drop df df-m ! true else nip de-abort false then ;
: de-close ( r -- r )
  de-m 0 df df-m ! over lf-lb-true = if lf-mctx-commit else lf-mctx-rollback then
  dup ok? if drop else de-abort then ;
: de-close-k ( r -- ) de-close de-return ;
\ A mark that cannot be rolled back leaves the context broken: invalid.
: de-broken ( outcome -- ) ok? 0= if outcome-invalid df df-outcome ! then ;
: de-roll ( -- ) de-m ?dup if lf-mctx-rollback de-broken 0 df df-m ! then ;
: de-unframe ( -- ) de-pop nip ?dup if }lf-mctx-depth de-broken then de-roll ;
: de-unwind ( -- ) de-roll begin de-frames slab-count 0> while de-unframe repeat ;

\ ---- Cells: arrays of an activation, from de-x on.
: de-cell ( i -- addr ) de-cells slab-at ;
: de-push ( x -- flag )
  de-cells slab-push dup ok? if drop true else de-abort false then ;
: de-truncate ( n -- ) de-cells slab-cut ;
\ An answer, with the activation's cells (from de-x on) given back.
: de-cells-return ( r -- ) de-x de-truncate de-return ;
: de-claim ( n -- i flag )
  de-cells slab-claim dup ok? if drop true else de-abort false then ;
: de-fill ( t i n -- )
  begin dup 0> while 1- >r over lf-term-second@
  over r@ + de-cell ! swap lf-term-first@ swap r> repeat drop 2drop ;
: de-push-args ( t n -- flag )
  dup de-claim 0= if drop 2drop false exit then swap de-fill true ;

\ ---- Shapes and small steps.
: de-const? ( t -- flag ) lf-tag-constant lf-meta-tag? ;
: de-lam? ( t -- flag ) lf-tag-lam lf-meta-tag? ;
: de-pi? ( t -- flag ) lf-tag-pi lf-meta-tag? ;
\ A constant's declaration: none for an unknown name; a declaration that
\ could not be decoded (full, unsupported) aborts with its outcome.
: de-decl ( const -- d true | false )
  lf-meta-const-known c" getConstInfo" de-as de-must drop ;
: de-kind? ( head kind -- flag )
  over de-const? if swap de-decl if lf-menv-kind = else drop false then
  else 2drop false then ;
: de-head-defn? ( t -- flag )
  lf-meta-head dup de-const? if de-decl if lf-menv-kind lf-kind-definition =
  else true then
  else drop false then ;
: de-eqv-of ( a b -- flag ) lf-meta-eqv dup ok? if drop else de-abort drop false then ;
: de-eqv? ( -- flag ) de-t de-s de-eqv-of ;
: de-inst ( t -- t' ) lf-instantiate-mvars c" instantiateMVars" de-as de-must drop ;
\ A Meta call at the activation's transparency (Lean's withTransparency,
\ meta-config.fs's lf-meta-at), the configured one restored after.
: de-mode-at ( i*x xt -- j*x ) df df-flags @ df df-mode @ lf-meta-with ;
\ whnfCoreAtDefEq, whnfCore and whnf at the activation's transparency,
\ whnfD at default (whnf.fs).
: de-whnf ( t -- t' flag )
  ['] lf-whnf-core-at-defeq de-mode-at c" whnfCoreAtDefEq" de-as de-must ;
: de-whnf-c ( t -- t' flag ) ['] lf-whnf-core de-mode-at c" whnfCore" de-as de-must ;
: de-whnf-m ( t -- t' flag ) ['] lf-meta-whnf de-mode-at c" whnf" de-as de-must ;
\ inferType, at default transparency or above (withInferTypeConfig); a
\ literal's type is Nat (infer.fs has no literal case).
: de-infer-mode ( -- mode )
  df df-mode @ dup lf-tr-default lf-tr-lt? if drop lf-tr-default then ;
: de-infer ( t -- type flag )
  dup lf-term-tag@ lf-tag-lit = if drop lf-meta-nat de-must exit then
  ['] lf-infer de-infer-mode lf-meta-at c" inferType" de-as de-must ;
: de-free-mvar? ( t -- flag )
  dup lf-mvar? 0= if drop false exit then
  dup de-assignable-mvar? swap lf-meta-unassigned? and ;
: de-whnf-d ( type -- type' flag ) lf-meta-whnf-d c" whnfD" de-as de-must ;

\ ---- Level lists (isListLevelDefEqAux): pairwise, each pair Lean's
\ isLevelDefEqAux with no checkpoint of its own (level-defeq.fs): a false
\ pair keeps the assignments made before it and in it, as Lean's; the
\ activation's mark, when it has one, decides.
: de-level-defeq? ( l r -- flag )
  lf-meta-level-defeq-aux c" isLevelDefEqAux" de-as de-must and ;
: de-level-pair ( c1 c2 i -- flag )
  tuck lf-const-level@ >r lf-const-level@ r> de-level-defeq? ;
\ isListLevelDefEqAux: pair by pair while both lists last; false when one
\ ends first.
: de-levels-min ( c1 c2 -- n ) lf-const-levels# swap lf-const-levels# min ;
: de-levels= ( c1 c2 -- flag ) lf-const-levels# swap lf-const-levels# = ;
: de-levels ( c1 c2 -- lbool )
  2dup de-levels-min 0 ?do 2dup i de-level-pair 0=
  if 2drop unloop lf-lb-false exit then loop de-levels= lf-lb ;
: de-same-const? ( h1 h2 -- flag )
  over de-const? over de-const? and if lf-const-name swap lf-const-name lf-name-same?
  else 2drop false then ;

\ ---- isDefEqProofIrrel.
: de-pi-types ( -- )
  de-t de-infer 0= if drop exit then de-s de-infer 0=
  if 2drop exit then ['] de-pass de-solve ;
: de-pi-check ( -- )
  de-t de-infer 0= if drop exit then dup lf-meta-is-prop c" isProp" de-as de-must
  0= if 2drop exit then
  if de-s de-infer 0= if 2drop exit then ['] de-pass de-solve
  else drop lf-lb-undef de-return then ;
: de-pirrel ( -- )
  de-t lf-meta-proof-quick c" isProofQuick" de-as de-must 0= if drop exit then
  case lf-lb-false of lf-lb-undef de-return endof  lf-lb-true of de-pi-types endof
    lf-lb-undef of de-pi-check endof endcase ;

\ ---- isDefEqEta (a := t, b := s): fun x => .. against b whose type is a
\ pi is compared with fun x : d => b x.
: de-eta-expand ( pi -- )
  lf-term-first@ 0 lf-term-bvar de-made 0= if 2drop exit then
  de-s swap lf-term-app de-made 0= if 2drop exit then
  lf-term-lam de-made 0= if drop exit then de-t swap ['] de-pass de-solve ;
: de-eta ( -- )
  de-t de-lam? de-s de-lam? 0= and 0= if lf-lb-undef de-return exit then
  de-s de-infer 0= if drop exit then de-whnf-d 0= if drop exit then
  dup de-pi? if de-eta-expand else drop lf-lb-undef de-return then ;

\ ---- isDefEqBinding: pairs of binders of one kind opened with new free
\ variables, each pushed on the current local context (Lean's withLCtx'
\ over mkLocalDecl), then the domains compared, then the bodies; at the
\ end the context comes back and the new entries go (lf-lctx-drop). Cells
\ from de-x: the context and the term mark on entry, then per pair the
\ variable and the second domain.
: de-same-binder? ( -- flag )
  de-t lf-term-tag@ dup de-s lf-term-tag@ = swap lf-term-binder-tag? and ;
: de-open-body ( body fvar -- body' flag ) lf-meta-instantiate1 de-must ;
: de-bind-push ( fvar -- fvar flag )
  dup de-push if de-s lf-term-first@ de-push else false then ;
: de-bind-bodies ( fvar -- flag )
  de-t lf-term-second@ over de-open-body 0= if 2drop false exit then de-t!
  de-s lf-term-second@ swap de-open-body 0= if drop false exit then de-s! true ;
: de-bind-local ( fvar -- fvar flag )
  dup 0 0 lf-local-new de-must 0= if drop false exit then
  lf-mctx-view swap lf-view-push de-must if lf-mctx-view! true else drop false then ;
: de-bind-fvar ( -- fvar flag ) de-t lf-term-first@ lf-lctx-local de-must ;
: de-bind-one ( -- flag )
  de-bind-fvar 0= if drop false exit then de-bind-local 0= if drop false exit then
  de-bind-push if de-bind-bodies else drop false then ;
: de-pair-at ( -- addr ) de-x de-y 2* + 2 + de-cell ;
: de-bind-n ( -- n ) de-x de-cells slab-since 2 - 2/ ;
: de-bind-done ( r -- )
  de-x de-cell 2@ lf-locals-back de-cells-return ;
defer de-bind-dom ( -- )
: de-bind-dom-k ( r -- )
  lf-lb-true = if de-y+ de-bind-dom else lf-lb-false de-bind-done then ;
:noname ( -- )
  de-y de-bind-n < 0= if de-t de-s ['] de-bind-done de-solve exit then
  de-pair-at dup @ lf-fvar-type swap cell+ @ ['] de-bind-dom-k de-solve ;
is de-bind-dom
: de-bind-save ( -- flag )
  de-cells slab-count df df-x ! lf-term-mark de-push 0= if false exit then
  lf-mctx-view de-push ;
: de-binding ( -- )
  de-bind-save 0= if exit then
  begin de-same-binder? while de-bind-one 0= if exit then repeat de-bind-dom ;

\ ---- isDefEqOnFailure: a stuck metavariable (getStuckMVar?, whnf.fs's
\ lf-meta-stuck-mvar at the activation's transparency, its whnf of parts
\ there too) that synthPending would not touch (synthetic opaque, or a
\ type that is no class), and unification hints: Init's one hint (Not p
\ =?= p -> False) can match only a definition at the head. Anything else
\ answers unsupported; this never answers true. Under isDefEqStuckEx a
\ stuck metavariable made at an outer depth is Lean's stuck signal: the
\ flag stuck? (raised by the caller), the rest skipped as Lean's throw
\ skips it.
: de-stuck-mvar ( t -- mvar true | false )
  ['] lf-meta-stuck-mvar de-mode-at c" getStuckMVar?" de-as
  dup ok? 0= if nip de-abort false exit then drop ;
: de-opaque? ( mvar -- flag ) lf-mvar-kind if mv-opaque = else true then ;
\ The synthesis hooks (S1 appendix D): Lean's synthPending
\ (SynthInstance.lean:1037) and synthInstance (ExprDefEq.lean:626),
\ answering unsupported until front/synth.fs, loaded, sets them.
: de-synth-later ( mvar -- flag outcome ) drop false outcome-unsupported ;
defer lf-meta-synth-pending ( mvar -- flag outcome )
' de-synth-later is lf-meta-synth-pending
: de-synth-none ( type -- inst flag outcome ) drop -1 false outcome-unsupported ;
defer lf-meta-synth ( type -- inst flag outcome )
' de-synth-none is lf-meta-synth
\ A hook runs a synthesis, which unifies: this machine (its record and
\ both stacks) is set aside on de-saved meanwhile, each stack's cells from
\ the last and its count after, and brought back after, however the hook
\ ends (Lean's nested isDefEq leaves its caller's state); no room to set
\ it aside answers full, nothing kept.
1 cells context-slab: de-saved
: de-out1 ( p k y -- p' outcome ) 2drop dup @ de-saved slab-push swap cell - swap ;
: de-out ( addr n -- outcome ) tuck 1- cells + swap 0 ['] de-out1 ok-fold nip ;
: de-in ( addr n -- ) cells over + swap ?do de-saved slab-pop i ! cell +loop ;
: de-cells# ( slab -- n ) dup slab-count swap slab-unit cell / * ;
: de-out-slab ( slab -- outcome )
  dup slab-base over de-cells# de-out ok-then? if slab-count de-saved slab-push then ;
: de-in-slab ( slab -- )
  de-saved slab-pop over slab-clear over slab-commit dup slab-base swap de-cells# de-in ;
: de-out-df ( -- outcome ) df /df cell / de-out ;
: de-out-frames ( -- outcome ) de-frames de-out-slab ;
: de-out-cells ( -- outcome ) de-cells de-out-slab ;
: de-aside ( -- outcome )
  de-saved slab-count de-out-df ['] de-out-frames ok-and ['] de-out-cells ok-and
  dup ok? if nip exit then swap de-saved slab-cut ;
: de-back ( -- ) de-cells de-in-slab de-frames de-in-slab df /df cell / de-in ;
\ A hook that failed leaves its nested unification's reason (de-why!), a
\ hook that answered none.
: de-kept ( flag outcome cstr -- flag outcome ) over ok? if drop 0 then df df-why ! ;
: de-nested ( mvar xt -- flag outcome )
  de-aside dup ok? 0= if nip nip false swap exit then drop
  catch df df-why @ de-back swap throw de-kept ;
\ synthPending runs in the activation's configuration, as Lean's reads
\ the context it is called in: inside a hint's check with
\ unificationHints off, which synthInstanceCore?'s withConfig keeps
\ (SynthInstance.lean:967 sets isDefEqStuckEx, the transparency and the
\ approximations only, as synth.fs's sy-flags does).
: de-pend ( mvar -- flag outcome ) ['] lf-meta-synth-pending de-nested ;
: de-pending ( mvar -- flag outcome ) ['] de-pend de-mode-at ;
: de-class? ( mvar -- flag ) lf-mvar-type drop lf-meta-class-none? 0= ;
\ synthPending: true when it filled the metavariable, a failure aborts.
\ isDefEqArgs' postponed instance arguments discard the answer (Lean's
\ trySynthPending; the comparison that follows reads the filled one);
\ isDefEqOnFailure would compare again (unstuckMVar): not ported.
: de-synth-try ( mvar -- flag )
  dup de-opaque? if drop false exit then dup de-class? 0= if drop false exit then
  de-pending c" synthPending" de-as ok-then? 0= if de-abort false then ;
: de-synth-pending ( mvar -- ) de-synth-try if c" unstuckMVar" de-refuse then ;
: de-try-synth ( t -- ) de-stuck-mvar if de-synth-try drop then ;
: de-older? ( mvar -- flag ) lf-mvar-depth if lf-mctx-depth < else false then ;
: de-unstuck ( t -- stuck? )
  de-stuck-mvar 0= if false exit then dup de-synth-pending
  lf-defeq-stuck de-flag? if de-older? else drop false then ;
\ tryUnificationHints t s (UnificationHint.lean:99-117), an activation
\ on t and s answering true or false: false under unificationHints off
\ (lf-meta-no-hints, de-hints-off?), for a metavariable t, and for a t
\ whose head is no definition and no projection node (no hint can be
\ keyed there; Lean's key .proj is that of 26 of Mathlib's 27 hints,
\ tests/front/unif-hints.lean, MF1). The hint table is not read (an
\ export does not carry it): with the elaboration data of Init alone
\ (elab-init-only?) the one hint is Not p =?= p → False (Init/Hints.lean),
\ getMatch's candidate when t's reduceDT at the root (discr-keys.fs's
\ lf-dt-reduce-root, under the hints' configuration lf-with-hint-keys) is
\ a Not application; another library: unsupported. A reduction that
\ fails passes its outcome on (fuel, room). getMatch's stuck throws
\ (DiscrTree/Main.lean:359-386) need isDefEqStuckEx, which the hints'
\ withConfigWithKey (:106) turns off with the rest of the caller's
\ configuration (Basic.lean:1199-1202, a whole Config of defaults): so
\ no stuck signal here, only false.
\ tryCandidate (:113-143) under a checkpoint: ?p : Prop new, Not ?p =?= t,
\ then ?p → False =?= s, each isExprDefEqAux at reducible with
\ unificationHints off (de-hinted, withConfig :123); the hint has no
\ constraint and no instance binder, so true when both hold, else false
\ with every assignment made rolled back.
: de-not? ( t -- flag ) lf-not-app? ;
: de-hint-key? ( t -- flag )
  dup de-head-defn? if drop true else lf-meta-head lf-proj? then ;
: de-hint-none? ( -- flag )
  df df-flags @ de-hints-off? de-t lf-mvar? or if true exit then de-t de-hint-key? 0= ;
: de-hint-red ( t -- t' flag )
  ['] lf-dt-reduce-root lf-with-hint-keys c" tryUnificationHints" de-as de-must ;
: de-hint-cand? ( -- flag ) de-t de-hint-red if de-not? else drop false then ;
: de-hinted ( -- )
  lf-tr-reducible df df-mode ! df df-flags @ lf-meta-no-hints or df df-flags ! ;
: de-hint-solve ( a b k -- ) de-solve de-hinted ;
\ The hint's sides ?p → False and Not ?p, ?p new of type Prop (the
\ hint's binder p : Prop).
: de-named ( prefix c-addr u -- t flag )
  lf-nat-named c" tryUnificationHints" de-as de-must ;
: de-hint-p ( -- p flag )
  0 lf-term-symbolic-sort de-made if mv-natural lf-mvar-new de-must else false then ;
: de-hint-rhs ( f -- p rhs flag )
  de-hint-p 0= if nip -1 false exit then tuck swap lf-term-pi de-made ;
: de-hint-not ( p -- lhs flag )
  0 s" Not" de-named if swap lf-term-app de-made else nip false then ;
: de-hint-sides ( -- rhs lhs flag )
  0 s" False" de-named 0= if -1 false exit then
  de-hint-rhs 0= if false exit then swap de-hint-not ;
: de-cand-rhs ( r -- )
  lf-lb-true = 0= if lf-lb-false de-close-k exit then
  de-y de-s ['] de-close-k de-hint-solve ;
: de-cand ( -- )
  de-mark? 0= if exit then de-hint-sides 0= if 2drop exit then
  swap df df-y ! de-t ['] de-cand-rhs de-hint-solve ;
: de-hint-try ( -- )
  de-hint-none? de-aborted? or if de-no exit then
  elab-init-only? 0= if c" tryUnificationHints" de-refuse exit then
  de-hint-cand? if de-cand else de-no then ;
\ isDefEqOnFailure (ExprDefEq.lean:2186-2190), an activation on t and s:
\ unstuckMVar of t, then of s (de-stuck-either), then tryUnificationHints
\ t s, then s t; its answer true or false, or undef for the stuck signal,
\ which its callers raise (de-exp-app, de-exp-late).
: de-stuck-either ( -- stuck? )
  de-t de-unstuck ?dup if exit then de-aborted? if false exit then de-s de-unstuck ;
: de-of-s ( -- ) ['] de-pass de-then de-s de-t ['] de-hint-try de-invoke ;
: de-of-k ( r -- ) ['] de-of-s de-true-or ;
: de-on-failure ( -- )
  de-stuck-either de-aborted? if drop exit then
  if lf-lb-undef de-return else ['] de-of-k ['] de-hint-try de-call then ;

\ ---- isDefEqArgs (t and s applications with one head, the parameter
\ facts from t's). Cells from de-x: n, m, the n arguments of t, the n of
\ s, (kind, prop, messy) for m parameters, then the postponed parameters:
\ postponedImplicit, then postponedHO (ExprDefEq.lean:377-379, 466-470:
\ messy, a higher-order out-parameter or one that depends on one,
\ fun-info.fs, is compared last, at implicit transparency or above, with
\ no synthPending).
3 constant de-info#   \ a parameter's cells: its kind, then these two
1 constant di-prop   2 constant di-messy
: de-a-n ( -- n ) de-x de-cell @ ;
: de-a-m ( -- m ) de-x 1+ de-cell @ ;
: de-a1 ( i -- t ) de-x 2 + + de-cell @ ;
: de-a2 ( i -- t ) de-x 2 + de-a-n + + de-cell @ ;
: de-pair ( i -- a1 a2 ) dup de-a1 swap de-a2 ;
: de-info0 ( i -- j ) de-info# * de-x 2 + de-a-n 2* + + ;
: de-info ( i -- kind prop ) de-info0 dup de-cell @ swap di-prop + de-cell @ ;
: de-a-messy? ( i -- flag ) de-info0 di-messy + de-cell @ ;
: de-post0 ( -- i ) de-a-m de-info0 ;
: de-post# ( -- k ) de-post0 de-cells slab-since ;
: de-messy ( i -- flag ) dup lf-param-ho? swap lf-param-ho-dep? or ;
\ (A push after a refused one is harmless: the machine has aborted, and
\ the next call clears the cells.)
: de-info-push ( i -- flag )
  dup lf-meta-param swap de-push swap de-push and swap de-messy de-push and ;
: de-infos ( -- flag ) de-a-m ['] de-info-push all? ;
\ m, the parameters getFunInfoNArgs finds for t's head and n arguments.
: de-args-info ( n -- flag )
  de-t lf-meta-head swap lf-meta-fun-info c" getFunInfoNArgs" de-as de-must
  if de-push else drop false then ;
: de-args-arrays ( -- flag )
  de-t de-a-n de-push-args if de-s de-a-n de-push-args else false then ;
: de-args-layout ( -- flag )
  de-t lf-meta-args# dup de-push 0= if drop false exit then
  de-args-info 0= if false exit then de-args-arrays if de-infos else false then ;
\ isAbstractedUnassignedMVar (lambdas and functions passed) and
\ isEtaUnassignedMVar: an assignable metavariable still free.
: de-abs-step ( e -- e' flag )
  dup de-lam? if lf-term-second@ true exit then
  dup lf-meta-app? if lf-term-first@ true else false then ;
: de-abs-mvar? ( e -- flag ) begin de-abs-step 0= until de-free-mvar? ;
: de-eta-mvar? ( e -- flag )
  lf-meta-eta-expanded dup ok? 0= if de-abort 2drop false exit then drop
  if de-free-mvar? else drop false then ;
\ The first pass's code for argument i: 0 skip (a proof left to proof
\ irrelevance, or messy: postponedHO), 1 compare, 2 compare at implicit
\ transparency, 3 later.
: de-a-skip? ( i -- flag )
  dup de-info nip swap dup de-a1 de-abs-mvar? swap de-a2 de-abs-mvar? or 0= and ;
: de-a-explicit? ( i -- flag ) de-info drop lf-binder-default = ;
: de-a-eta? ( i -- flag ) dup de-a1 de-eta-mvar? swap de-a2 de-eta-mvar? or ;
: de-plain-code ( i -- code )
  dup de-a-explicit? if de-a-skip? if 0 else 1 then exit then
  dup de-a-eta? if drop 2 exit then de-a-skip? if 0 else 3 then ;
: de-first-code ( i -- code ) dup de-a-messy? if drop 0 else de-plain-code then ;
\ postponedHO after postponedImplicit, in the parameters' order.
: de-ho-push ( i -- flag ) dup de-a-messy? if de-push else drop true then ;
: de-hos ( -- flag ) de-a-m ['] de-ho-push all? ;
defer de-args-first ( -- )
defer de-args-rest ( -- )
defer de-args-post ( -- )
: de-args-first-k ( r -- )
  lf-lb-true = if de-y+ de-args-first else lf-lb-false de-cells-return then ;
: de-args-rest-k ( r -- )
  lf-lb-true = if de-y+ de-args-rest else lf-lb-false de-cells-return then ;
: de-args-post-k ( r -- )
  lf-lb-true = if de-y+ de-args-post else lf-lb-false de-cells-return then ;
: de-first-go ( code -- stop? )
  case 0 of false endof  1 of de-y de-pair ['] de-args-first-k de-solve true endof
    2 of de-y de-pair ['] de-args-first-k de-solve de-bump true endof
    3 of de-y de-push 0= endof endcase ;
: de-first-end ( -- ) de-hos if de-a-m df df-y ! de-args-rest then ;
:noname ( -- )
  begin de-y de-a-m < while de-y de-first-code de-first-go if exit then de-y+ repeat
  de-first-end ; is de-args-first
:noname ( -- )
  de-y de-a-n < 0= if 0 df df-y ! de-args-post exit then
  de-y de-pair ['] de-args-rest-k de-solve ; is de-args-rest
: de-post@ ( j -- i ) de-post0 + de-cell @ ;
\ trySynthPending of a postponed instance-implicit argument, not a messy one.
: de-a-synth? ( i -- flag )
  dup de-info drop lf-binder-instance = swap de-a-messy? 0= and ;
:noname ( -- )
  de-y de-post# < 0= if lf-lb-true de-cells-return exit then
  de-y de-post@ dup de-a-synth? if dup de-pair de-try-synth de-try-synth then
  de-pair ['] de-args-post-k de-solve de-bump ; is de-args-post
: de-args ( -- )
  de-t lf-meta-args# de-s lf-meta-args# <> if de-no exit then
  de-cells slab-count df df-x ! de-args-layout if 0 df df-y ! de-args-first then ;

\ ---- isDefEqApp, under a checkpoint: one constant at both heads, the
\ arguments then the universe levels; else the heads, then the arguments.
: de-app-c ( r -- )
  lf-lb-true = if de-t lf-meta-head de-s lf-meta-head de-levels
  else lf-lb-false then de-close-k ;
: de-app-f ( r -- )
  lf-lb-true = 0= if lf-lb-false de-close-k exit then
  ['] de-close-k ['] de-args de-call ;
: de-app ( -- )
  de-mark? 0= if exit then de-t lf-meta-head de-s lf-meta-head 2dup de-same-const?
  if 2drop ['] de-app-c ['] de-args de-call
  else ['] de-app-f de-solve then ;

\ ---- checkTypesAndAssign (t := ?m, s := v): the types compared at
\ implicit transparency or above, then ?m := v.
\ mvars.fs refuses an assignment Lean would make (the metavariable was
\ assigned meanwhile, which checkAssignment's checks rule out):
\ unsupported; a full store stays full.
: de-assign-failed ( outcome -- )
  dup outcome-invalid = if drop outcome-unsupported then
  c" assign (refused)" de-as de-abort ;
: de-assign-now ( -- )
  de-t de-s lf-mvar-assign dup ok? if drop lf-lb-true de-return else de-assign-failed
  then ;
: de-ct-k ( r -- ) lf-lb-true = if de-assign-now else de-no then ;
\ An instance-typed metavariable (Lean's branch under the option
\ backward.isDefEq.respectTransparency.instanceSearchTypes, default true,
\ ExprDefEq.lean:640-660; synthesis's subgoals are instance-typed,
\ SynthInstance.lean:358): v instantiated; when its spine's metavariables
\ are admissible (spineMVarsAdmissible: instance-typed, read-only or
\ synthetic opaque) the types are compared at exactly instances
\ transparency and ?m := v on true (checkTypesForInstanceTypedMVar-
\ Assignment); otherwise, or when they differ and ?m's type is no pi,
\ synthInstanceTypedMVarAndUnify: under a checkpoint, synthPending (the
\ hook, the machine set aside), then v against ?m's instance. Not ported,
\ unsupported: types that differ where ?m's type is a pi (Lean compares
\ them at implicit transparency and the bodies under its binders), and a
\ let on v's spine.
: de-read-only? ( mvar -- flag ) de-assignable-mvar? 0= ;
: de-adm-mvar ( mvar -- e lbool )   \ a delayed one's pending one, or the verdict
  dup lf-mvar-delayed if 2drop nip lf-lb-undef exit then
  dup lf-mvar-inst? swap de-read-only? or lf-lb 0 swap ;
: de-adm-node ( e tag -- e' lbool )
  case lf-tag-app of lf-term-first@ lf-lb-undef endof
    lf-tag-lam of lf-term-second@ lf-lb-undef endof
    lf-tag-projection of lf-proj-struct lf-lb-undef endof
    lf-tag-mvar of de-adm-mvar endof  lf-lb-true swap endcase ;
: de-adm-step ( e -- e' lbool )
  dup lf-meta-mvar-free? if lf-lb-true exit then
  dup lf-let? if c" checkTypesAndAssign (a let)" de-refuse lf-lb-false exit then
  dup lf-term-tag@ de-adm-node ;
: de-admissible? ( v -- flag )
  begin de-adm-step dup lf-lb-undef = while drop repeat nip lf-lb-true = ;
: de-synth-k ( flag outcome -- )
  de-must 0= if drop exit then 0= if lf-lb-false de-close-k exit then
  de-s de-t de-inst ['] de-close-k de-solve ;
: de-inst-synth ( -- ) de-mark? if de-t de-pending de-synth-k then ;
: de-inst-k ( r -- )
  lf-lb-true = if de-assign-now exit then
  de-t lf-mvar-type drop de-pi? 0= if de-inst-synth exit then
  c" checkTypesAndAssign (an instance's pi type)" de-refuse ;
: de-inst-types ( -- )
  de-t lf-mvar-type 0= if outcome-invalid de-abort exit then
  de-s de-infer 0= if 2drop exit then ['] de-inst-k de-solve lf-tr-instances df df-mode
  ! de-defaults ;
: de-check-inst ( -- )
  de-s de-inst de-aborted? if drop exit then de-s!
  de-s de-admissible? de-aborted? if drop exit then if de-inst-types else de-inst-synth
  then ;
: de-check-types ( -- )
  de-t lf-mvar? 0= if de-no exit then
  de-t lf-mvar-inst? if de-check-inst exit then
  de-t lf-mvar-type 0= if outcome-invalid de-abort exit then
  de-s de-infer 0= if 2drop exit then ['] de-ct-k de-solve de-bump ;

\ ---- processAssignment (t := ?m a1 .. an, s := v). Cells from de-x: n,
\ then the arguments, simplified in place (simpAssignmentArg); de-y the
\ next one.
: de-pa-n ( -- n ) de-x de-cell @ ;
: de-pa-arg ( i -- addr ) de-x 1+ + de-cell ;
: de-pa-args ( -- addr n ) 0 de-pa-arg de-pa-n ;
: de-mvar ( -- mvar ) de-t lf-meta-head ;
: de-scope ( fvar -- flag ) de-mvar swap lf-mvar-sees? ;
: de-simp ( arg -- arg' flag )
  dup lf-meta-head lf-meta-mvar-free? 0= if de-inst de-aborted? if false exit then then
  begin dup lf-meta-let-fvar? while lf-fvar-value repeat true ;
: de-pa-simp ( i -- flag )
  de-pa-arg dup @ de-simp 0= if 2drop false exit then swap ! true ;
: de-pa-dup? ( a i -- flag ) false swap 0 ?do over i de-pa-arg @ = or loop nip ;
: de-pa-pattern? ( i -- flag )
  dup de-pa-arg @ dup lf-meta-fvar? 0= if 2drop false exit then
  tuck swap de-pa-dup? if drop false exit then de-scope 0= lf-defeq-quasi de-flag? or ;
: de-pa-locals? ( -- flag ) false de-pa-n 0 ?do i de-pa-arg @ de-scope or loop ;
: de-pa-check ( v -- v' flag )
  de-mvar de-pa-args lf-meta-pattern! lf-meta-check-assignment
  c" checkAssignment" de-as de-must
  0= if drop false then ;
: de-pa-types ( v -- )
  de-mvar swap ['] de-cells-return de-then ['] de-check-types de-invoke ;
\ Quasi-patterns need Lean's isTypeCorrect: not ported.
: de-pa-abstract ( v -- )
  >r de-pa-args r> lf-meta-mk-lambda de-must 0= if drop exit then
  de-pa-locals? if drop c" processAssignment (quasi-pattern)" de-refuse exit then
  de-pa-types ;
\ constApprox's default case with no arguments: ?m := v once more
\ checked; with arguments only under constApprox (not ported).
: de-assign-const ( -- )
  de-s de-pa-check de-aborted? if 2drop exit then if de-pa-types
  else drop lf-lb-false de-cells-return then ;
: de-const-approx ( -- )
  de-pa-n 0= if de-assign-const exit then
  lf-defeq-const de-flag? if c" processAssignment (constApprox)" de-refuse
  else lf-lb-false de-cells-return then ;
\ First-order approximation (foApprox, processAssignmentFOApprox,
\ ExprDefEq.lean:1374-1388), v head-beta reduced in de-y:
\ ?m a1 .. an =?= f b is an =?= b and ?m a1 .. an-1 =?= f under a
\ checkpoint; when that fails or v is no application, v unfolded
\ (unfoldDefinition? at the activation's transparency) and tried again;
\ none goes on with constApprox. With no arguments first-order
\ approximation never succeeds, so Lean's unfolding of v cannot change
\ the answer: constApprox at once.
: de-fo-lhs ( -- t )
  de-mvar de-pa-n 0 ?do i de-pa-arg @ lf-term-app de-made 0= if unloop exit then loop ;
: de-fo-aux-1 ( r -- )
  lf-lb-true = 0= if lf-lb-false de-close-k exit then
  de-t lf-term-first@ de-s lf-term-first@ ['] de-close-k de-solve ;
: de-fo-aux ( -- )
  de-mark? if de-t lf-term-second@ de-s lf-term-second@ ['] de-fo-aux-1 de-solve then ;
: de-unfold-v ( v -- v' flag )
  ['] lf-meta-unfold de-mode-at c" unfoldDefinition?" de-as de-must and ;
\ The next v to try: v head-beta reduced, unfolded while it is no
\ application; false when none unfolds or a step failed.
: de-fo-app ( v -- v' flag )
  begin lf-meta-head-beta c" headBeta" de-as de-must 0= if false exit then
    dup lf-meta-app? 0= while de-unfold-v 0= if false exit then repeat true ;
: de-fo-none ( v -- ) drop de-aborted? 0= if de-const-approx then ;
defer de-fo-k ( r -- )
: de-fo-try ( v -- )
  de-fo-app 0= if de-fo-none exit then
  df df-y ! ['] de-fo-k de-then de-fo-lhs de-y ['] de-fo-aux de-invoke ;
:noname ( r -- )
  lf-lb-true = if lf-lb-true de-cells-return exit then
  de-y de-unfold-v if de-fo-try else de-fo-none then ; is de-fo-k
: de-fo ( -- )
  lf-defeq-fo de-flag? de-pa-n 0> and if de-s de-fo-try else de-const-approx then ;
: de-pa-final ( -- )
  de-s de-inst de-aborted? if drop exit then dup lf-meta-head de-mvar =
  if drop de-fo exit then
  de-pa-check de-aborted? if 2drop exit then if de-pa-abstract else drop de-fo then ;
: de-pa-loop ( -- )
  begin de-y de-pa-n < while de-y de-pa-simp 0= if exit then
    de-y de-pa-pattern? 0= if de-fo exit then de-y+ repeat de-pa-final ;
: de-assign ( -- )
  de-cells slab-count df df-x ! de-t lf-meta-args# dup de-push 0= if drop exit then
  de-t swap de-push-args if 0 df df-y ! de-pa-loop then ;
\ processAssignment': on false, again with whnf's value of v.
: de-pa2-retry ( v' -- )
  dup de-s de-eqv-of if drop de-no exit then
  dup de-t de-eqv-of if drop lf-lb-true de-return exit then
  de-t swap ['] de-pass de-then ['] de-assign de-invoke ;
: de-pa2-k ( r -- )
  dup lf-lb-true = if de-return exit then
  drop de-s de-whnf-m if de-pa2-retry else drop then ;
: de-assign2 ( -- ) ['] de-pa2-k ['] de-assign de-call ;

\ ---- isDefEqMVarSelf and isDefEqQuickMVarMVar.
: de-ms-k ( r -- )
  lf-lb-true = if lf-lb-true de-return exit then
  de-mvar de-assignable-mvar? 0= if de-no exit then
  lf-defeq-const de-flag? if c" isDefEqMVarSelf (constApprox)" de-refuse
  else de-no then ;
: de-mvar-self ( -- )
  de-t lf-meta-args# de-s lf-meta-args# <> if de-no exit then
  ['] de-ms-k ['] de-args de-call ;
: de-ckpt-assign ( -- )
  de-mark? if ['] de-close-k ['] de-assign de-call then ;
: de-mm-st ( r -- )
  dup lf-lb-true = if de-return exit then drop ['] de-pass ['] de-assign de-call ;
: de-mm-ts ( r -- )
  dup lf-lb-true = if de-return exit then drop ['] de-pass de-then de-s
  de-t ['] de-assign de-invoke ;
: de-mvar-mvar ( -- )
  de-s lf-mvar? de-t lf-mvar? 0= and
  if ['] de-mm-st de-then de-s de-t else ['] de-mm-ts de-then de-t de-s then
  ['] de-ckpt-assign de-invoke ;

\ ---- isDefEqOffset (Lean's s := t, t := s): the pair to compare in x
\ and y (code 1), or the answer in y, x -1 (code 2), each only for Nat
\ terms (ifNatExpr: t's type against Nat one depth deeper); code 0
\ undef.
: de-off-pair ( a b -- code ) df df-y ! df df-x ! 1 ;
: de-off-const ( lbool -- code ) df df-y ! -1 df df-x ! 2 ;
: de-mk-off ( e k -- e' ) lf-meta-mk-offset de-must drop ;
: de-lit ( n -- t ) lf-meta-nat-lit de-must drop ;
\ Offsets and values are unsigned cells (nat-offset.fs): compared with u>.
: de-off-both ( a k1 b k2 -- code )
  rot 2dup = if 2drop de-off-pair exit then
  2dup u> if - de-mk-off else swap - rot swap de-mk-off swap then de-off-pair ;
: de-off-value ( a k1 v2 -- code )
  2dup u> if 2drop drop lf-lb-false de-off-const else swap - de-lit de-off-pair then ;
: de-value-off ( v1 b k2 -- code )
  rot 2dup u> if 2drop drop lf-lb-false de-off-const
  else swap - de-lit swap de-off-pair then ;
\ evalNat of a side, an unsupported answer named.
: de-value-of ( e -- n flag flag' )
  lf-meta-eval-nat c" isDefEqOffsetNat (evalNat)" de-as de-must ;
\ isOffset? of a side (Offset.lean:89), an activation: t the term so far,
\ x the offset, y the layers taken; at its end the term and the offset
\ go to the caller's cells s and s + 1, its answer whether a layer was
\ taken. An instance that is not Nat's node for node is tested by
\ matchesInstance (Offset.lean:75): isDefEq at instances transparency,
\ one depth deeper; when it holds the layer is taken.
: de-iso-must ( x outcome -- x flag ) c" isDefEqOffsetNat (isOffset?)" de-as de-must ;
: de-iso-end ( -- )
  de-t de-s de-cell ! de-x de-s 1+ de-cell ! de-y 0> lf-lb de-return ;
: de-iso-set ( e k code outcome -- code )
  de-iso-must if swap df df-x ! swap de-t! else drop 2drop lf-off-none then ;
: de-iso-step ( -- code ) de-t de-x lf-meta-offset-step de-iso-set ;
defer de-iso-k ( r -- )
: de-iso-ask ( -- )
  de-t lf-meta-offset-inst de-iso-must 0= if 2drop exit then
  ['] de-iso-k de-then ['] de-top-x de-invoke de-deeper lf-tr-instances df df-mode ! ;
: de-iso-walk ( code -- )
  begin dup lf-off-more = while drop de-y+ de-iso-step repeat
  lf-off-ask = if de-iso-ask else de-iso-end then ;
:noname ( r -- )
  lf-lb-true = if de-t de-x lf-meta-offset-add de-iso-set de-iso-walk
  else de-iso-end then ;
is de-iso-k
: de-iso ( -- ) de-iso-step de-iso-walk ;
\ isDefEqOffset's activation keeps in its cells from x, by slot: isOffset?
\ of t (the term off-t, the offset off-k1), of s (off-s, off-k2), t's
\ value (off-v1).
0 constant off-t  1 constant off-k1  2 constant off-s  3 constant off-k2
4 constant off-v1
: de-off@ ( slot -- x ) de-x + de-cell @ ;
: de-off-both@ ( -- a k1 b k2 )
  off-t de-off@ off-k1 de-off@ off-s de-off@ off-k2 de-off@ ;
: de-off-side ( e slot k -- ) de-then de-x + ['] de-iso de-invoke ;
: de-off-undef ( -- ) lf-lb-undef de-cells-return ;
: de-off-keep ( v -- ) off-v1 de-x + de-cell ! ;
: de-off-free ( -- ) de-x de-truncate ;
\ evalNat of a side: its value and true; false when it has none (the
\ answer undef, given) or the step failed (the machine aborted).
: de-off-value? ( e -- v true | false )
  de-value-of 0= if 2drop false exit then 0= if drop de-off-undef false exit then true ;
: de-off-k ( r -- )
  lf-lb-true = 0= if lf-lb-undef de-return exit then
  de-x 0< if de-y de-return else de-x de-y ['] de-pass de-solve then ;
\ ifNatExpr: t's type against Nat one depth deeper, then the pair or the
\ answer that code gave.
: de-off-test ( code -- )
  drop de-t de-infer 0= if drop exit then lf-meta-nat de-must 0= if 2drop exit then
  ['] de-off-k de-solve de-deeper ;
: de-off-k2 ( r -- )   \ t is s' + k1; s an offset, a value or neither
  lf-lb-true = if de-off-both@ de-off-free de-off-both de-off-test exit then
  de-s de-off-value? 0= if exit then
  de-off-keep off-t de-off@ off-k1 de-off@ off-v1 de-off@ de-off-free
  de-off-value de-off-test ;
: de-off-k3 ( r -- )   \ t is the value v1; s an offset, a value or neither
  lf-lb-true = if off-v1 de-off@ off-s de-off@ off-k2 de-off@ de-off-free
    de-value-off de-off-test exit then
  de-s de-off-value? 0= if exit then
  off-v1 de-off@ de-off-free = lf-lb de-off-const de-off-test ;
: de-off-k1 ( r -- )
  lf-lb-true = if de-s off-s ['] de-off-k2 de-off-side exit then
  de-t de-off-value? 0= if exit then
  de-off-keep de-s off-s ['] de-off-k3 de-off-side ;
: de-offset ( -- )
  de-cells slab-count df df-x ! 5 de-claim nip 0= if exit then
  de-t off-t ['] de-off-k1 de-off-side ;

\ ---- isDefEqLateSpecialCases (ExprDefEq.lean:2373): isDefEqProjInst
\ (2356, below), isDefEqStringLit (a string literal against
\ String.ofList cs: not ported), isDefEqUnitLike.
: de-mode-inst? ( -- flag ) df df-mode @ lf-tr-instances lf-tr-implicit one-of2? ;
: de-str? ( t -- flag ) lf-term-tag@ lf-tag-str = ;
: de-of-list? ( t -- flag ) lf-meta-head s" String.ofList" lf-meta-const-named? ;
: de-str-list? ( a b -- flag ) de-of-list? swap de-str? and ;
: de-string-lit? ( -- flag ) de-t de-s de-str-list? de-s de-t de-str-list? or ;
: de-data ( d -- data ) lf-menv-data ;
\ The inductive data of a name's declaration; none (no such declaration,
\ a library one not decoded for want of room) ends the comparison with
\ that outcome.
: de-named-data ( name -- data true | false )
  lf-menv-find c" getConstInfo" de-as de-must if de-data true else drop false then ;
: de-ctor-fields ( name -- n|-1 )
  de-named-data if lf-ict-fields lf-more-field else -1 then ;
: de-unit-data? ( data -- flag )
  dup lf-structure-like? if lf-ity-ctors@ drop @ de-ctor-fields 0= else drop false then ;
: de-unit-type? ( type -- flag )
  lf-meta-head dup lf-kind-inductive de-kind? if de-decl drop de-data de-unit-data?
  else drop false then ;
: de-late-u ( r -- ) lf-lb-true = if lf-lb-true else lf-lb-undef then de-return ;
: de-late-type ( -- type flag ) de-t de-infer if de-whnf-m else false then ;
: de-late-unit ( type -- ) de-s de-infer 0= if 2drop exit then ['] de-late-u de-solve ;
\ isDefEqProjInst (ExprDefEq.lean:2356-2363): at instances or implicit
\ transparency each side's unfoldProjInstWhenInstances? (whnf.fs's
\ lf-meta-unfold-proj-inst); when either unfolds, isExprDefEqAux of the
\ two (each unfolded side in its place) is the answer: true when it
\ answered (or a step failed), false when the next cases follow. The
\ register y (0 on entry) notes a side that unfolded.
: de-unfold-pi ( t -- t' )
  ['] lf-meta-unfold-proj-inst de-mode-at c" isDefEqProjInst" de-as de-must and
  if true df df-y ! then ;
: de-proj-pair ( t' s' -- flag )
  de-aborted? if 2drop true exit then
  de-y if ['] de-pass de-solve true else 2drop false then ;
: de-proj-inst ( -- flag )
  de-mode-inst? if de-t de-unfold-pi de-s de-unfold-pi de-proj-pair else false then ;
: de-late-rest ( -- )
  de-string-lit? if c" isDefEqStringLit" de-refuse exit then
  de-late-type 0= if drop exit then
  dup de-unit-type? if de-late-unit else drop lf-lb-undef de-return then ;
: de-late ( -- ) de-proj-inst 0= if de-late-rest then ;

\ ---- Delta candidates, isDefEqNat, isDefEqEtaStruct.
: de-delta? ( t -- flag )
  lf-meta-head dup de-const? 0= if drop false exit then
  lf-const-name df df-mode @ lf-menv-unfoldable c" getUnfoldableConst?" de-as de-must
  if nip else 2drop true then ;
\ isDefEqNat (ExprDefEq.lean:237-249): hasFVar or hasMVar, exact
\ (reduce-nat.fs); a failed walk aborts (the answer then true, unused).
: de-open? ( t -- flag ) lf-meta-has-mvar-fvar? de-must 0= or ;
\ Neither side reduceNat?'s shape: both none (undef), so the walks are
\ skipped.
: de-nat-shape? ( -- flag ) de-t lf-meta-nat-shape? de-s lf-meta-nat-shape? or ;
: de-nat-closed? ( -- flag ) de-t de-open? de-s de-open? or 0= ;
\ reduceNat? of a side at the activation's transparency: its value, or
\ the side itself (none); a failure aborts.
: de-nat-side ( t -- t' )
  ['] lf-meta-reduce-nat? de-mode-at c" reduceNat?" de-as de-must 2drop ;
: de-nat-sides ( -- t' s' ) de-t de-nat-side de-s de-nat-side ;
: de-ctor? ( t -- flag ) lf-meta-head lf-kind-constructor de-kind? ;
: de-ctor-arity ( ctor -- n ) de-decl drop lf-menv-ctor-arity drop ;
: de-ctor-induct ( ctor -- data true | false )
  de-decl drop de-data lf-ict-induct lf-more-field de-named-data ;
: de-induct-nonrec? ( ctor -- flag )
  de-ctor-induct if lf-structure-like? else false then ;
: de-ctor-fields-of ( ctor -- n ) de-decl drop de-data lf-ict-fields lf-more-field ;
\ isDefEqEtaStruct a b with b a constructor application of a non-recursive
\ structure and a none: code 1 when it has no fields (Lean then compares
\ the two types under a checkpoint), else 0 (false); with fields Lean
\ compares each field's projection (not ported: unsupported, plan FE1c).
: de-eta-struct ( a b -- code )
  dup de-ctor? 0= if 2drop 0 exit then over de-ctor? if 2drop 0 exit then
  dup lf-meta-head de-ctor-arity over lf-meta-args# <> if 2drop 0 exit then
  nip lf-meta-head dup de-induct-nonrec? 0= if drop 0 exit then
  de-ctor-fields-of 0= if 1 else c" isDefEqEtaStruct (fields)" de-refuse 0 then ;

\ ---- isDefEqProj (ExprDefEq.lean:2263-2322), an activation called by
\ isExprDefEqExpensive (2414: after eta both ways, before whnfCore; its
\ false goes on with what it assigned, as Lean's: no checkpoint). Two
\ projection nodes: of one structure and field, isDefEqProjDelta of their
\ structures (backward.isDefEq.lazyProjDelta, default true; defeq-delta.fs
\ sets de-proj-delta-x, unsupported without it), at implicit transparency
\ or above for a class (withImplicitConfig); else false. Lean compares the
\ structures themselves in type class resolution (inTypeClassResolution):
\ no setting says so here, so under isDefEqStuckEx, which synthesis sets
\ (Lean's synthInstance?), that pair answers unsupported. Field 0 of a
\ structure against any v: isDefEqSingleton (below); anything else false.
defer de-proj-delta-x ( -- )
: de-proj-delta-none ( -- ) c" isDefEqProjDelta (not loaded)" de-refuse ;
' de-proj-delta-none is de-proj-delta-x
: de-same-field? ( -- flag ) de-t lf-proj-leaf de-s lf-proj-leaf lf-proj-same? ;
: de-class-proj? ( p -- flag ) lf-proj-leaf lf-proj-name lf-menv-class? ;
: de-proj-both ( -- )
  de-same-field? 0= if de-no exit then
  lf-defeq-stuck de-flag? if c" isDefEqProj (inTypeClassResolution)" de-refuse exit then
  de-t de-class-proj? ['] de-pass ['] de-proj-delta-x de-call if de-bump then ;
\ projectCore? (WHNF.lean:537): e, a natural literal made constructors
\ (toCtorIfLit; a string literal unsupported, as whnf.fs's), with a
\ constructor at its head and more than numParams + i arguments: its
\ argument numParams + i.
: de-lit-ctor ( e -- e' )
  dup de-str? if c" projectCore? (a string literal)" de-refuse exit then
  lf-meta-ctor-if-lit c" toCtorIfLit" de-as de-must drop ;
\ A constructor's numParams. Its declaration's found flag is dropped: the
\ caller (de-project) runs this only after de-ctor? found the head's
\ declaration as a constructor.
: de-ctor-params ( ctor -- n )
  de-decl drop lf-menv-ctor-params c" a constructor's parameters" de-as de-must
  drop 0 max ;
: de-arg? ( e k -- x true | false )
  over lf-meta-args# over > if lf-meta-app-arg true else 2drop false then ;
: de-project ( e i -- x true | false )
  swap de-lit-ctor de-aborted? if 2drop false exit then
  swap over de-ctor? 0= if 2drop false exit then
  over lf-meta-head de-ctor-params + de-arg? ;
\ isDefEqSingleton (2296-2322), p = .proj S 0 s against v: unless S is a
\ class, when S is a structure with one field, whose constructor is c,
\ the whnf of s's type has the constant S at its head and the whnf s' of
\ s an assignable metavariable, processAssignment' s' := c params v (the
\ type's universe arguments and arguments); else false. The activation's
\ registers: t := s, s := v, x := S, then the type, y := c.
: de-one-field ( ctor -- ctor|0 ) dup de-ctor-fields 1 = and ;
: de-single-ctor ( name -- ctor|0 )   \ getNonRecStructureCtor?, one field
  de-named-data 0= if 0 exit then
  dup lf-structure-like? if lf-ity-ctors@ drop @ de-one-field else drop 0 then ;
: de-cref ( -- cref identity true | false )
  de-y lf-name-generation @ de-x lf-meta-head lf-const-slot lf-cref-pairs lf-cref-new ;
: de-ctor-const ( -- c flag )   \ mkConst c sTypeFn.constLevels!
  de-cref if lf-cterm-new if drop true else false then else false then de-made ;
\ mkAppN f e.getAppArgs, e's arguments taken into de-spine.
1 cells context-slab: de-spine
: de-with-args ( f e -- f' flag ) de-spine lf-meta-app-args-of de-must ;
: de-single-assign ( s' -- )
  de-ctor-const 0= if 2drop exit then de-x de-with-args 0= if 2drop exit then
  de-s lf-term-app de-made 0= if 2drop exit then
  ['] de-pass de-then ['] de-assign2 de-invoke ;
: de-assignable? ( t -- flag )
  lf-meta-head dup lf-mvar? if de-assignable-mvar? else drop false then ;
: de-single-mvar ( -- )
  de-t de-whnf-m 0= if drop exit then
  dup de-assignable? if de-single-assign else drop de-no then ;
: de-type-of-x? ( type -- flag )
  lf-meta-head-name if de-x lf-name-same? else false then ;
: de-single-type ( -- )
  de-t de-infer 0= if drop exit then de-whnf-m 0= if drop exit then
  dup de-type-of-x? if df df-x ! de-single-mvar else drop de-no then ;
: de-single ( p v -- )
  de-s! dup lf-proj-struct de-t! lf-proj-leaf lf-proj-name df df-x !
  de-x lf-menv-class? if de-no exit then
  de-x de-single-ctor dup df df-y ! if de-single-type else de-no then ;
: de-proj0? ( t -- flag )
  dup lf-proj? if lf-proj-leaf lf-proj-idx 0= else drop false then ;
: de-proj ( -- )
  de-t lf-proj? de-s lf-proj? and if de-proj-both exit then
  de-t de-proj0? if de-t de-s de-single exit then
  de-s de-proj0? if de-s de-t de-single else de-no then ;

\ ---- isDefEqQuick.
defer de-quick-x ( -- )
: de-let-step ( e -- e' flag outcome )
  dup lf-let? 0= if false outcome-ok exit then
  dup lf-let-body lf-meta-loose ok-then? 0= if false swap exit then
  if false else lf-let-body true then outcome-ok ;
: de-consume ( e -- e' flag )
  begin de-let-step de-must 0= if drop false exit then 0= until true ;
: de-quick-lit ( -- ) de-t de-s lf-lit-same? lf-lb de-return ;
: de-quick-str ( -- ) de-t de-s lf-str-same? lf-lb de-return ;
: de-quick-sort ( -- )
  de-t lf-term-first@ de-s lf-term-first@ de-level-defeq? lf-lb de-return ;
: de-quick-binder ( -- )
  de-eqv? if lf-lb-true de-return exit then ['] de-pass de-then de-t
  de-s ['] de-binding de-invoke ;
: de-live? ( -- flag ) de-t lf-fvar-live? de-s lf-fvar-live? and ;
: de-quick-fvar ( -- )
  de-live? 0= if outcome-invalid de-abort exit then  de-t de-s =
  if lf-lb-true de-return exit then
  de-t lf-fvar-let? de-s lf-fvar-let? or if lf-lb-undef de-return exit then
  ['] de-pass ['] de-pirrel de-call ;
: de-assigned? ( head -- flag )
  dup lf-mvar? if lf-meta-unassigned? 0= else drop false then ;
: de-delayed? ( head -- flag ) dup lf-mvar? if lf-meta-delayed? else drop false then ;
\ expandDelayedAssigned?: a delayed head, when instantiating changes t.
: de-expand ( t -- t' flag )
  dup lf-meta-head de-delayed? 0= if false exit then
  dup de-inst 2dup de-eqv-of if drop false else nip true then ;
: de-same-mvar? ( -- flag ) de-t lf-meta-head dup lf-mvar? swap de-s lf-meta-head = and ;
: de-both-fixed-k ( r -- )
  dup lf-lb-undef <> if de-return exit then drop
  lf-defeq-stuck de-flag? if lf-meta-stuck de-abort else de-no then ;
: de-assignables ( -- )
  de-t de-assignable? de-s de-assignable? 2dup and if 2drop de-mvar-mvar exit then
  2dup or 0= if 2drop ['] de-both-fixed-k de-then de-t
  de-s ['] de-pirrel de-invoke exit then
  drop if de-t de-s else de-s de-t then ['] de-pass de-then ['] de-assign2 de-invoke ;
: de-requick ( t s -- true ) ['] de-quick-x de-goto true ;
\ An assigned head instantiated or a delayed one expanded, and
\ isDefEqQuick again.
: de-heads-again? ( -- flag )
  de-t lf-meta-head de-assigned? if de-t de-inst de-s de-requick exit then
  de-s lf-meta-head de-assigned? if de-t de-s de-inst de-requick exit then
  de-t de-expand if de-s de-requick exit then drop
  de-s de-expand if de-t swap de-requick else drop false then ;
: de-quick-heads ( -- )
  de-heads-again? if exit then de-same-mvar? 0= if de-assignables exit then
  ['] de-pass ['] de-mvar-self de-call ;
: de-eta1 ( a b -- flag )
  swap lf-meta-eta-expanded dup ok? 0= if de-abort 2drop drop false exit then drop
  if de-eqv-of else 2drop false then ;
: de-quick-other ( -- )
  de-eqv? if lf-lb-true de-return exit then
  de-t de-s de-eta1 de-s de-t de-eta1 or if lf-lb-true de-return exit then
  de-t lf-meta-mvar-headed? de-s lf-meta-mvar-headed? or
  if de-quick-heads else lf-lb-undef de-return then ;
: de-quick-same ( tag -- )
  case lf-tag-lit of de-quick-lit endof  lf-tag-str of de-quick-str endof
    lf-tag-symbolic-sort of de-quick-sort endof
    lf-tag-lam of de-quick-binder endof  lf-tag-pi of de-quick-binder endof
    lf-tag-fvar of de-quick-fvar endof  >r de-quick-other r> endcase ;
: de-quick ( -- )
  de-t de-consume 0= if drop exit then de-t!  de-s de-consume 0= if drop exit then de-s!
  de-t lf-term-tag@ de-s lf-term-tag@ over = if de-quick-same
  else drop de-quick-other then ;
' de-quick is de-quick-x

\ ---- isExprDefEqExpensive and isExprDefEqAuxImpl.
: de-consts ( -- )
  de-t lf-const-name de-s lf-const-name lf-name-same? 0=
  if de-no exit then
  de-t de-s de-levels de-return ;
\ isDefEqAppFallback: isDefEqOnFailure's answer r (undef: its stuck
\ signal), then, unless true, the late cases; the stuck signal caught,
\ raised again unless the late cases answer true.
: de-fb-late ( r -- ) lf-lb-true = lf-lb de-return ;
: de-fb-stuck ( r -- )
  lf-lb-true = if lf-lb-true de-return else lf-meta-stuck de-abort then ;
: de-fb-k ( r -- )
  dup lf-lb-true = if de-return exit then
  lf-lb-undef = if ['] de-fb-stuck else ['] de-fb-late then
  de-then de-t de-s ['] de-late de-invoke ;
: de-app-failed ( -- ) ['] de-fb-k ['] de-on-failure de-call ;
: de-exp-app ( r -- ) ['] de-app-failed de-true-or ;
: de-ol-k ( r -- ) dup lf-lb-undef = if drop lf-meta-stuck de-abort else de-return then ;
: de-late-failed ( -- ) ['] de-ol-k ['] de-on-failure de-call ;
: de-exp-late ( r -- ) ['] de-late-failed de-undef-do ;
: de-exp-shape ( -- )
  de-t de-const? de-s de-const? and if de-consts exit then
  de-t lf-meta-app? de-s lf-meta-app? and
  if ['] de-exp-app ['] de-app de-call exit then
  ['] de-exp-late ['] de-late de-call ;
\ Structure eta both ways (each a checkpointed isDefEq of the types).
: de-es-types ( a b -- )
  de-infer 0= if 2drop exit then swap de-infer 0= if 2drop drop exit then
  swap ['] de-top-x de-invoke ;
\ isDefEqEtaStruct a b: the types compared, their answer to k; a pair that
\ is no such case gives k false at once.
: de-es-try ( a b k -- )
  -rot 2dup de-eta-struct if rot de-then de-es-types exit then
  2drop lf-lb-false swap execute ;
: de-es-k2 ( r -- ) lf-lb-true = if lf-lb-true de-return else de-exp-shape then ;
: de-exp-es2 ( -- ) de-s de-t ['] de-es-k2 de-es-try ;
: de-es-k1 ( r -- ) lf-lb-true = if lf-lb-true de-return else de-exp-es2 then ;
: de-exp-es ( -- ) de-t de-s ['] de-es-k1 de-es-try ;
\ isDefEqDelta, an activation (defeq-delta.fs sets de-delta-x; without it
\ an unfoldable head answers unsupported, as before plan S2), then
\ structure eta.
: de-delta-none ( -- )
  de-t de-delta? de-s de-delta? or
  if c" isDefEqDelta (not loaded)" de-refuse else lf-lb-undef de-return then ;
defer de-delta-x ( -- )
' de-delta-none is de-delta-x
: de-delta-k ( r -- ) ['] de-exp-es de-undef-do ;
: de-exp-delta ( -- ) ['] de-delta-k ['] de-delta-x de-call ;
: de-exp-o ( r -- ) ['] de-exp-delta de-undef-do ;
: de-changed? ( t' s' -- t' s' flag ) over de-t de-eqv-of 0= over de-s de-eqv-of 0= or ;
\ isDefEqNat, then (when it is undef) isDefEqOffset: with no free
\ variable and no metavariable on either side, a side reduceNat? folds
\ (a literal or a Bool, never the side itself) makes isExprDefEqAux of
\ the two (each folded side in its place) the answer.
: de-exp-off ( -- ) ['] de-exp-o ['] de-offset de-call ;
: de-nat-k ( t' s' -- ) de-changed? if ['] de-solve-x de-goto else 2drop de-exp-off then ;
: de-exp-nat ( -- )
  de-nat-shape? if de-nat-closed? if de-nat-sides de-nat-k exit then then de-exp-off ;
\ Both sides by whnf ( t -- t' flag ): when either changes,
\ isExprDefEqAux again; else the step xt. isExprDefEqAuxImpl uses
\ whnfCoreAtDefEq (de-solve-p), isExprDefEqExpensive whnfCore, whose
\ projections reduce their structure with whnf (ExprDefEq.lean:2414).
: de-rewhnf ( xt whnf -- )
  dup de-t swap execute 0= if 2drop drop exit then
  swap de-s swap execute 0= if 2drop drop exit then
  de-changed? if ['] de-solve-x de-goto drop else 2drop execute then ;
\ isDefEqProj, then (when it is not true) whnfCore of both sides.
: de-proj-rest ( -- ) ['] de-exp-nat ['] de-whnf-c de-rewhnf ;
: de-proj-k ( r -- ) ['] de-proj-rest de-true-or ;
: de-exp-proj ( -- ) ['] de-proj-k ['] de-proj de-call ;
: de-exp-e2 ( r -- ) ['] de-exp-proj de-undef-do ;
: de-exp-e1 ( r -- )
  dup lf-lb-undef <> if de-return exit then drop
  ['] de-exp-e2 de-then de-s de-t ['] de-eta de-invoke ;
: de-expensive ( -- ) ['] de-exp-e1 ['] de-eta de-call ;
: de-solve-inst ( -- )
  de-t de-inst de-t! de-s de-inst de-s! de-aborted? 0= if de-expensive then ;
: de-solve-p ( r -- )
  dup lf-lb-undef = if drop ['] de-solve-inst ['] de-whnf de-rewhnf else de-return then ;
: de-solve-q ( r -- )
  dup lf-lb-undef <> if de-return exit then drop
  ['] de-solve-p ['] de-pirrel de-call ;
: de-solve-entry ( -- )
  de-spend? if ['] de-solve-q ['] de-quick de-call then ;
' de-solve-entry is de-solve-x

\ ---- isDefEq: checkpointDefEq of isExprDefEqAux.
: de-top ( -- ) de-mark? if de-t de-s ['] de-close-k de-solve then ;
' de-top is de-top-x
: de-config ( -- )
  lf-meta-config df df-mode ! dup df df-flags ! df df-flags0 ! outcome-ok df df-outcome !
  0 df df-why !
  df df-limit @ ?dup 0= if lf-defeq-default-fuel then df df-fuel !
  lf-lb-undef df df-result ! ;
: de-start ( t s -- )
  de-frames slab-clear de-cells slab-clear 0 df df-m ! ['] de-top de-regs! de-config
  lf-locals-mark df df-mark0 ! df df-view0 ! ;
\ The local context as on entry, the entries made since dropped.
: de-leave ( -- ) df df-view0 @ df df-mark0 @ lf-locals-back ;
: de-answer ( -- flag outcome )
  df df-result @ dup lf-lb-undef =
  if drop false outcome-invalid exit then lf-lb-true = outcome-ok ;
: de-finish ( -- flag outcome )
  df df-outcome @ ok? if de-answer else de-unwind false df df-outcome @ then de-leave ;
: de-invalid ( t s -- flag outcome )
  2drop outcome-invalid df df-outcome ! false outcome-invalid ;
: lf-meta-defeq ( t s -- flag outcome )
  2dup lf-term-pair-valid? 0= if de-invalid exit then
  de-start ['] de-loop catch ?dup if de-unwind de-leave throw then de-finish ;
\ isDefEqGuarded (Basic.lean:2546): the stuck signal answers false; every
\ other failure passes on.
: lf-meta-defeq-guarded ( t s -- flag outcome )
  lf-meta-defeq dup lf-meta-stuck = if 2drop false outcome-ok then ;

base !   \ the BASE this file was loaded with
