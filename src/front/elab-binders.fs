\ Binders inside terms (statement slice B) and type ascriptions (slice
\ C), ports of Lean 4.35.0's
\ Elab/Binders.lean over the natural reader's nodes (syntax.fs's
\ syn-k-forall, syn-k-fun and syn-k-arrow, each with one binder), and the
\ binder step the declaration's header shares. Each node is a visit of
\ the elaborator's frames (elab-app.fs; elab-term.fs's
\ lf-elab-binder-call), its type and body child visits, never a pass:
\ - forall (elabForall, :278; elabDepArrow, :310, builds the same): the
\   binder as elabBinderViews reads one (:208): its type by elabType (a
\   visit against Sort ?u, lf-elab-sort-new, then lf-elab-ensure-type at
\   the type's node); for an instance binder checkBinderAnnotations (a
\   type isClass? does not find a class is Lean's error 521 at the type,
\   with its note) and checkLocalInstanceParameters (:199: through whnf,
\   a parameter the rest does not use and whose kind is not instance is
\   Lean's 522 at the type, its type shown; one the presentation table
\   records as instance, or not at all, is not supported yet, 139: a
\   shared node may hide its kind); then withLocalDecl (lf-elab-local),
\   the body by elabType, and mkForallFVars (telescope.fs).
\ - fun (elabFun, :678; elabFunBinderViews, :423): the type by elabType,
\   a new free variable, propagateExpectedType (:410: the expected type
\   through whnfForall; a pi's domain made defeq to the type, the answer
\   dropped, its body opened at the variable the body's expected type;
\   anything else leaves none; cleanupAnnotations of the domain not
\   ported: an optParam or autoParam domain is compared as it is), then
\   the variable's local (a local instance when its type is a class), the
\   body by elabTermEnsuringType and mkLambdaFVars. No annotation check.
\ - arrow (elabArrow, :293): the domain and the range by elabType apart,
\   the range outside any binder, and Lean's mkForall of them, the binder
\   named a._@._internal._hyg.0 (addMacroScope `_internal `a
\   reservedMacroScope) and explicit.
\ - type ascription (statement slice C; syntax.fs's syn-k-ascription, e
\   T :; elabTypeAscription, BuiltinNotation.lean:428): the type by
\   elabType (the same visit as a binder's type) inside withSynthesize
\   with postpone := .yes (elab-pending.fs's lf-elab-synth{, then
\   }lf-elab-synth with lf-postpone-yes, default instances included; the
\   list put back when the type fails), the term against it (the
\   elaborator's visit with its implicit-lambda test), then
\   ensureHasType at the ascription (a mismatch is a coercion Lean would
\   try, not ported: 131). So a numeral ascribed a type is elabNumLit
\   against it (OfNat of that type). It is never an implicit lambda's
\   place (blockImplicitLambda, elab-term.fs). Lean's (e :) has no
\   spelling.
\ A binder named _ (or anonymous) is not supported yet (523: Lean names
\ it x✝ with a macro scope). The binder's local stays in the
\ local-context store after its scope, as Lean's does for a metavariable
\ made inside; the view before the binder is made current again however
\ the body ends. A metavariable left in the body that sees the binder is
\ reverted by mkForallFVars' and mkLambdaFVars' elimMVarDeps when it is
\ natural or synthetic (telescope.fs), else not supported yet (139); so
\ is a default instance its reverted type then needs (∀ k : Nat, 0 = 0).
\ Universe level metavariables are elab-level.fs's, named by
\ levelMVarToParam at the declaration.
\ Public words:
\ - lf-elab-local ( type name kind -- fvar outcome ): withLocalDecl's
\   local: a new free variable of type, its local named name, of kind
\   kind, a local instance when its type is a class (telescope.fs's
\   lf-local-decl-new), pushed on the current view, which becomes current.
\ - lf-elab-binder ( name kind tnode -- outcome ): one binder of the
\   declaration's header (elabBinderViews as elabHeaders runs it,
\   elab-decl.fs): its type by elabType as a pass, the instance checks,
\   lf-elab-local.
\ Outcomes: ok; invalid (Lean's errors, recorded); unsupported;
\ exhausted; full. Untrusted: only the kernel's check of a finished term
\ decides.
\ State: the cell eb-x, the free variable mkForallFVars or mkLambdaFVars
\ reads, written and read within one step, in the checker context (ADR
\ 0009). Loads in decimal whatever BASE is, then restores it.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ../lib/lib.fs
require ../lib/frame.fs
require ../core/terms.fs
require ../core/local-context.fs
require ../present/binder-table.fs
require ../present/print-job.fs
require ../author/errors.fs
require ../author/declarations.fs
require ./syntax.fs
require ./mvars.fs
require ./lctx-views.fs
require ./instantiate.fs
require ./whnf.fs
require ./meta-must.fs
require ./telescope.fs
require ./local-instances.fs
require ./elab-pending.fs
require ./elab-app.fs
require ./elab-term.fs

1 cells context-record: eb-x

521 lfa-lean s" invalid binder annotation, type is not a class instance"
  lfa-code: lf-e-binder-class
522 lfa-lean s" invalid parametric local instance, parameter with type"
  lfa-code: lf-e-local-instance
523 outcome-unsupported s" a binder named _ inside a term is not supported yet"
  lfa-code: lf-e-binder-anonymous

: eb-fr ( -- frames ) lf-elab-frames ;
synonym eb-failed lf-elab-failed   ( outcome -- -1 outcome frames 0 )
synonym eb-unported lf-elab-unported   ( -- -1 outcome )
synonym eb-at! lf-elab-node-at!   ( node -- )
\ A forall's or fun's binder node; its type's node; its name and kind.
: eb-binder ( node -- binder ) syn-b@ ;
: eb-type-of ( node -- tnode ) eb-binder syn-c@ ;
: eb-name-kind ( node -- name kind ) eb-binder dup syn-a@ swap syn-b@ ;
: eb-kind-type ( node -- kind tnode ) dup eb-binder syn-b@ swap eb-type-of ;
: eb-anonymous? ( node -- flag )
  eb-binder syn-a@ ?dup 0= if true else lf-name-text lfa-underscore? then ;
: eb-unnamed ( node -- -1 outcome frames 0 )
  eb-binder eb-at! lf-e-binder-anonymous lf-elab-fail eb-failed ;

\ ---- withLocalDecl's local, made current.
: eb-current ( fvar view' outcome -- fvar outcome )
  lf-elab-meta ok-then? if lf-mctx-view! outcome-ok then ;
\ A binder's local is of LocalDeclKind.ofBinderName's kind (BindersUtil
\ .lean:21; withLocalDecl, Binders.lean:221; elabFunBinderViews, :434):
\ a name whose first part begins with __ (Name.isImplementationDetail,
\ Data/Name.lean:167) makes an implementation detail, which is no local
\ instance (:444; Meta/Basic.lean:1417); not ported (139). _x is
\ .default, as here.
: eb-dunder? ( str-id -- flag ) lf-name-text 2 min s" __" compare 0= ;
: eb-detail? ( name -- flag )
  lf-name-root dup lf-name-str? if eb-dunder? else drop false then ;
: eb-detail ( x name kind -- -1 outcome )
  drop 2drop s" a binder named __x (an implementation detail)" lfa-detail+
  lfa-e-elab-step lf-elab-fail no-result ;
: lf-elab-local ( type name kind -- fvar outcome )
  over eb-detail? if eb-detail exit then
  ['] lf-local-decl-new 3 2 lf-meta-catch eb-current ;
: eb-pushed ( fvar name kind -- fvar outcome )
  over eb-detail? if eb-detail exit then ['] lf-local-push 3 2 lf-meta-catch eb-current ;

\ ---- checkBinderAnnotations and checkLocalInstanceParameters.
: eb-note. ( -- outcome )
  s\" \n\nNote: Use the command `set_option checkBinderAnnotations false`" lf-pp-emit
  s"  to disable the check" lf-pp-emit outcome-ok ;
: eb-not-class ( type -- -1 outcome )
  ['] eb-note. lf-elab-below! lf-e-binder-class lf-elab-fail-term no-result ;
: eb-class? ( type -- type outcome )
  dup lf-class-whnf? lf-elab-meta ok-then? 0= if nip no-result exit then
  if drop outcome-ok else eb-not-class then ;
: eb-forward. ( -- outcome )
  s\" \ndoes not have forward dependencies, type class resolution cannot use" lf-pp-emit
  s"  this kind of local instance because it will not be able to infer a value" lf-pp-emit
  s"  for this parameter." lf-pp-emit outcome-ok ;
: eb-param-error ( pi -- -1 outcome )
  ['] eb-forward. lf-elab-below! lf-term-first@ lf-e-local-instance lf-elab-fail-term
  no-result ;
: eb-uses? ( pi -- flag outcome )
  lf-term-second@ lf-meta-loose lf-elab-meta swap 0> swap ;
: eb-maybe-instance? ( pi -- flag )
  lf-binder-of if nip lf-binder-instance = else true then ;
: eb-unused ( pi -- -1 outcome )
  dup eb-maybe-instance? if drop eb-unported exit then eb-param-error ;
\ withLocalDecl n bi d, then the rest at its variable through whnf.
: eb-param-next ( pi -- t outcome )
  dup lf-term-first@ lf-lctx-local lf-elab-meta ok-then? 0= if nip no-result exit then
  lf-meta-open lf-elab-meta ['] lf-meta-whnf ok-apply lf-elab-meta ;
: eb-param-by ( pi used? -- t outcome ) if eb-param-next else eb-unused then ;
: eb-param ( pi -- t outcome ) dup eb-uses? ['] eb-param-by ok-apply2 ;
: eb-params ( type -- outcome )
  lf-meta-whnf lf-elab-meta
  begin ok-then? while dup lf-term-pi? while eb-param repeat drop outcome-ok then ;
: eb-instance-checks ( type -- type outcome )
  eb-class? ok-then? if dup eb-params else no-result then ;
\ The checks of a binder of kind at its type's node.
: eb-checked ( type kind tnode -- type outcome )
  swap lf-binder-instance = if eb-at! eb-instance-checks else drop outcome-ok then ;

\ ---- The header's binder (a pass).
: eb-header-type ( kind tnode -- type outcome )
  dup lf-elab-type ok-then? if -rot eb-checked else nip nip no-result then ;
: lf-elab-binder ( name kind tnode -- outcome )
  over swap eb-header-type ok-then? 0= if nip nip exit then -rot lf-elab-local nip ;

\ ---- elabType as a child visit: Sort ?u the expected type, cont ( term
\ outcome frames -- ... ) after it (a Sort ?u refused goes to cont at
\ once); ensureType at the node in the continuation.
: eb-sorted-call ( node cont -- ... frames next )
  lf-elab-sort-new ok-then? if swap eb-fr swap lf-elab-term-call exit then
  swap >r nip no-result eb-fr r> execute ;
: eb-ensured ( term outcome node -- type outcome )
  over ok? if eb-at! drop lf-elab-ensure-type else drop then ;
: eb-typed ( type outcome node -- node type outcome )
  >r r@ eb-type-of eb-ensured r> -rot ;

\ ---- The scope: the binder's free variable, its local and the view
\ before, kept on the frames while the body is visited (node on top);
\ mkForallFVars or mkLambdaFVars (xt) of the variable, then the view
\ put back.
\ The binder's local made by xt ( x name kind -- fvar outcome ): a new
\ one of type x, or the free variable x pushed.
: eb-viewed ( x name kind xt -- fvar view outcome ) lf-mctx-view >r execute r> swap ;
: eb-local-by ( node x xt -- node fvar view outcome ) >r over eb-name-kind r> eb-viewed ;
: eb-scope ( node type -- node fvar view outcome ) ['] lf-elab-local eb-local-by ;
: eb-push ( node fvar -- node fvar view outcome ) ['] eb-pushed eb-local-by ;
\ The scope saved, the body's node given.
: eb-saved-body ( node fvar view -- body )
  eb-fr frame-save eb-fr frame-save dup eb-fr frame-save syn-c@ ;
: eb-restored ( frames -- node fvar view )
  dup frame-restore over frame-restore rot frame-restore ;
: eb-bound ( e fvar xt -- e' outcome )
  >r eb-x ! eb-x 1 r> 3 1 lf-meta-catch lf-elab-meta ;
: eb-close ( e outcome fvar xt -- e' outcome )
  2>r ok-then? if 2r> eb-bound else 2r> 2drop no-result then ;
: eb-closed ( e outcome fvar view xt -- e' outcome ) swap >r eb-close r> lf-mctx-view! ;

\ ---- elabForall.
: eb-forall-body ( body outcome frames -- term outcome frames 0 )
  eb-restored 2>r syn-c@ eb-ensured 2r> ['] lf-mk-forall-fvars eb-closed eb-fr 0 ;
: eb-forall-scope ( node type -- ... frames next )
  eb-scope ok-then? 0= if nip nip eb-failed exit then
  eb-saved-body ['] eb-forall-body eb-sorted-call ;
: eb-forall-checked ( type outcome node -- node type outcome )
  eb-typed ok-then? 0= if no-result exit then over eb-kind-type eb-checked ;
: eb-forall-typed ( type outcome frames -- ... frames next )
  frame-restore eb-forall-checked ok-then? if eb-forall-scope else nip eb-failed then ;
: eb-forall ( node expected -- ... frames next )
  drop dup eb-anonymous? if eb-unnamed exit then
  dup eb-fr frame-save eb-type-of ['] eb-forall-typed eb-sorted-call ;

\ ---- elabFun: the expected type kept on the frames under the scope's
\ three (eb-saved-expected once they are saved), replaced by the one
\ propagateExpectedType gives.
synonym eb-expected lf-elab-parent   ( -- expected )
: eb-saved-expected ( -- expected ) 3 eb-fr frame-pick ;
: eb-expected! ( expected -- ) eb-fr frame-restore drop eb-fr frame-save ;
: eb-unexpected ( outcome -- -1 outcome frames 0 ) 1 eb-fr frame-drop eb-failed ;
: eb-domain-defeq ( type pi -- outcome ) lf-term-first@ lf-elab-defeq nip lf-elab-meta ;
: eb-pi-propagate ( type fvar pi -- expected' outcome )
  rot over eb-domain-defeq dup ok? 0= if nip nip no-result exit then
  drop swap lf-meta-open lf-elab-meta ;
: eb-whnf-propagate ( type fvar expected -- expected' outcome )
  lf-meta-whnf-forall lf-elab-meta ok-then? 0= if nip nip no-result exit then
  dup lf-term-pi? if eb-pi-propagate else drop 2drop -1 outcome-ok then ;
: eb-propagate ( type fvar expected -- expected' outcome )
  dup 0< if nip nip outcome-ok else eb-whnf-propagate then ;
: eb-fun-fvar ( node type -- node fvar outcome )
  dup lf-lctx-local lf-elab-meta ok-then? 0= if nip -1 swap exit then
  tuck eb-expected eb-propagate ok-then? if eb-expected! outcome-ok then ;
: eb-fun-ensured ( e outcome node expected -- e' outcome )
  2swap ok-then? 0= if nip nip no-result exit then rot syn-c@ eb-at! swap lf-elab-ensure ;
: eb-fun-body ( e outcome frames -- term outcome frames 0 )
  eb-restored 2>r eb-fr frame-restore eb-fun-ensured 2r> ['] lf-mk-lambda-fvars eb-closed
  eb-fr 0 ;
: eb-fun-push ( node fvar -- ... frames next )
  eb-push ok-then? 0= if nip nip eb-unexpected exit then
  eb-saved-body eb-saved-expected eb-fr ['] eb-fun-body lf-elab-term-call ;
: eb-fun-typed ( type outcome frames -- ... frames next )
  frame-restore eb-typed ok-then? 0= if nip eb-unexpected exit then
  eb-fun-fvar ok-then? if eb-fun-push else nip eb-unexpected then ;
: eb-fun ( node expected -- ... frames next )
  over eb-anonymous? if drop eb-unnamed exit then
  eb-fr frame-save dup eb-fr frame-save eb-type-of ['] eb-fun-typed eb-sorted-call ;

\ ---- elabArrow: the domain, then the range, each by elabType apart.
: eb-arrow-name ( -- name ) s" a._@._internal._hyg.0" lfa-intern ;
: eb-arrow-named ( pi -- pi outcome )
  dup eb-arrow-name lf-binder-default lf-pres-binder! ;
: eb-pi ( dom rng outcome -- pi outcome )
  ok-then? 0= if nip no-result exit then
  lf-term-pi room-result lf-elab-meta ['] eb-arrow-named ok-apply lf-elab-meta ;
: eb-arrow-rng ( rng outcome frames -- pi outcome frames 0 )
  dup frame-restore swap frame-restore >r syn-c@ eb-ensured r> -rot eb-pi eb-fr 0 ;
: eb-arrow-dom ( dom outcome frames -- ... frames next )
  frame-restore >r r@ syn-b@ eb-ensured r> -rot ok-then? 0= if nip eb-failed exit then
  eb-fr frame-save dup eb-fr frame-save syn-c@ ['] eb-arrow-rng eb-sorted-call ;
: eb-arrow ( node expected -- ... frames next )
  drop dup eb-fr frame-save syn-b@ ['] eb-arrow-dom eb-sorted-call ;

: eb-call ( node expected -- ... frames next )
  over syn-kind@ case syn-k-forall of eb-forall endof  syn-k-fun of eb-fun endof
    >r eb-arrow r> endcase ;
' eb-call is lf-elab-binder-call

\ ---- elabTypeAscription (BuiltinNotation.lean:428), (e : T): T by
\ elabType inside withSynthesize (postpone := .yes), e against T, then
\ ensureHasType T e at the ascription. The node stays on the frames
\ (lf-elab-parent), under the pending list set aside while T is visited.
\ withSynthesize's end: the synthesis when T was made, the list back.
: eb-synth ( outcome saved -- outcome )
  over ok? if nip lf-postpone-yes }lf-elab-synth else }lf-elab-window then ;
: eb-ascribed ( e outcome T node -- e' outcome )
  2swap ok-then? 0= if nip nip no-result exit then swap eb-at! swap lf-elab-ensure ;
: eb-ascribed-end ( e outcome frames -- e' outcome frames 0 )
  frame-restore eb-fr frame-restore eb-ascribed eb-fr 0 ;
: eb-against ( T -- ... frames next )
  lf-elab-parent syn-b@ over eb-fr frame-save
  swap eb-fr ['] eb-ascribed-end lf-elab-term-call ;
: eb-type-ensured ( T outcome -- T outcome ) lf-elab-parent syn-c@ eb-ensured ;
: eb-ascribed-type ( T outcome frames -- ... frames next )
  frame-restore >r eb-type-ensured r> eb-synth
  ok-then? if eb-against else 1 eb-fr frame-drop eb-failed then ;
: eb-ascription ( node expected -- ... frames next )
  drop dup eb-fr frame-save lf-elab-synth{ eb-fr frame-save
  syn-c@ ['] eb-ascribed-type eb-sorted-call ;
' eb-ascription is lf-elab-ascription-call

base !   \ the BASE this file was loaded with
