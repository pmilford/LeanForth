\ Binders and telescopes of the tactic library (docs/design/
\ TACTIC_PLUGINS.md 2.3; plan slice a2-i), after Lean 4.35.0's
\ Meta/Basic.lean and MetavarContext.lean. Every word but the two kind
\ lookups throws on failure (meta-must.fs).
\ Public words (stack effect; the Lean function ported):
\   lf-binder-of ( pi -- name kind true | false )  a binder node's own
\       name and kind as recorded (present/binder-table.fs's
\       lf-pres-binder@: an input binder's record, else the presentation
\       table's), false when none is
\   lf-binder-name ( pi -- name ) its recorded name, else 0 (anonymous)
\   lf-binder-kind! ( pi d k -- kind ) lf-binder-kind-at, unknown thrown
\       unsupported; lf-walk-kind ( pi addr -- kind ) the same of d and k
\       kept in two cells at addr (a walk's frame)
\   lf-binder-mvar ( pi kind -- mvar ) mkFreshExprMVar of the binder's type,
\       synthetic for an instance binder, else natural, named as the binder
\   lf-binder-kind-at ( pi d k -- kind true | false )  the kind of binder
\       pi, the k-th (from 0) of declaration d's type: THE source of
\       binder kinds for a telescope; see below; with no declaration
\       (d -1), the node's recorded kind (present/binder-table.fs's
\       lf-pres-kind@, which the telescope's other callers use too)
\   lf-with-local-decl ( i*x type name bi xt -- j*x )  withLocalDecl
\       (Basic.lean:1835): xt ( i*x fvar -- j*x ) runs with a new free
\       variable of type in a new local whose view is current; the view
\       and the local context put back on both paths. lf-lctx-drop drops
\       every local made inside xt, not only this one: nothing made
\       inside may escape (a metavariable made there and kept would name
\       a dead local, which lf-fvar-live? tells; Lean's keeps its context)
\   lf-with-new-locals ( i*x xt -- j*x )  the same scope for the locals
\       xt opens itself, one by one (lf-local-decl-new): the view and the
\       local context put back on both paths
\   lf-binder-local ( pi type -- fvar )  withLocalDecl's local of binder
\       node pi: a new free variable of type, named and of the kind the
\       node records (none: unsupported), pushed on the view, made current
\   lf-binder-local-kind ( pi -- bi true | false )  the flags of such a
\       local: the node's recorded kind (lf-pres-kind@), plus
\       lctx-views.fs's lf-local-lent when the kind is the export's
\       (lf-pres-lent?), so that mkBinding writes the local's binder back
\       as the export's, never as its own (re-check R1 of simp batch 7)
\   lf-local-decl-new ( type name bi -- fvar view' )  mkFreshFVarId and
\       LocalContext.mkLocalDecl: a new free variable of type and its local,
\       named name, of kind bi, pushed on the current view (view' the
\       result, not made current); the local a local instance when its
\       type is a class (lf-local-classed below)
\   lf-local-push ( fvar name bi -- fvar view' )  the same for a free
\       variable made already (elabFunBinderViews' mkLocalDecl after
\       propagateExpectedType: front/elab-binders.fs)
\   lf-local-classed ( local -- local' outcome )  deferred: withNewFVar
\       (Basic.lean:1819) and withNewLocalInstances (:1441), the local
\       with its class when isClass? of its type finds one; every local
\       this file pushes goes through it (withLocalDecl, withLetDecl, and
\       introNImp's locals, Intro.lean:25 and :59). Until
\       front/local-instances.fs sets it, the local as it is
\   lf-forall-meta-telescope-reducing ( acc type d xt -- acc' body )
\       forallMetaTelescopeReducing (Basic.lean:1751-1791, maxMVars?
\       none, kind natural): a new metavariable per binder, synthetic for
\       an instance binder, named as the binder (Lean's userName), each
\       given to xt ( acc mvar kind -- acc' ) in order; a body that is no
\       pi is put through whnf (the transparency in force) and walked on
\       when that gives a pi, else returned as it was before whnf
\   lf-forall-open ( type xt -- body )  forallTelescopeReducing's walk
\       (Basic.lean:1714-1747): each binder opened as a new local
\       (lf-binder-local), given to xt ( fvar -- ) in order, a body that is
\       no pi whnf'd likewise; the locals left open for the caller's
\       scope (lf-with-new-locals)
\   lf-forall-telescope ( type xt -- body )  forallTelescope (Basic.lean:
\       1595): the same with no whnf; the body the first node that is no pi
\   lf-let-decl-new ( type val name nondep -- fvar view' )  mkFreshFVarId
\       and LocalContext.mkLetDecl: a new let variable of type and value
\       val (with nondep a have, its value hidden: Lean's nondep := true),
\       its local named name, explicit, pushed on the current view (view'
\       not made current)
\   lf-mk-lambda-fvars ( e fvars n -- e' ), lf-mk-forall-fvars  mkLambdaFVars
\       and mkForallFVars (Basic.lean:1174-1180; MetavarContext.lean's
\       mkBinding and elimMVar): fvars the address of n free variables,
\       oldest first, each a local of the current view
\   lf-mk-lambda1 ( e fvar -- e' )  mkLambdaFVars #[x] e of one variable
\   lf-lambda-local ( i*x xt type name bi -- j*x e )  withLocalDecl name
\       bi type fun x => do mkLambdaFVars #[x] (<- k x): xt ( i*x fvar --
\       j*x b ) makes b with the new local x in view, e is fun x => b; the
\       local is kept (a goal made inside may name it: by-cases.fs);
\       lf-with-new-locals around it scopes it (omega's om-under)
\   lf-mk-let-fvars ( e fvars n -- e' )  mkLetFVars (Basic.lean:1183,
\       usedLetOnly and generalizeNondepLet false) as elabLetDeclAux
\       (Elab/Binders.lean:832) calls it: the same, a
\       let or have variable bound by let x : T := v (nondep kept), every
\       one whether e uses it or not
\ Binder kinds: lf-binder-kind-at reads declaration d's own kinds
\ (meta-env.fs's lf-menv-kind@, the tier's or the text's binder tags)
\ while k is one of its type's binders, else the node's record
\ (lf-pres-kind@, which does not ask whose the record is: an input node's
\ may be another binder's of the export, review of simp batch 7 M1, and a
\ shared store node's another's of the store); d -1 means no declaration.
\ A telescope walks d's kinds
\ only until whnf first makes a pi (whnf's pis are no binder of d's
\ type), and refuses a binder whose kind is unknown (unsupported: Lean
\ reads binderInfo from the node, which a shared node may hide here,
\ review C4 of 2026-11-18).
\ mkBinding, as Lean's: e instantiated; each binder's type instantiated,
\ head-beta reduced and abstracted over the variables before it; each
\ binder named and of the kind of its local. elimMVar's case is ported
\ for e itself an unassigned metavariable whose context ends with the
\ variables (intro's fun x => ?n x): a new metavariable ?n of type
\ (xs : types) -> e's type in the context before them (synthetic opaque
\ when e's is not assignable, else e's kind) and e := ?n xs, delayed
\ when e is synthetic opaque, else assigned; with a let variable among
\ the xs (mkLetFVars only) ?n's type as mkAuxMVarType makes it for a
\ synthetic opaque ?n (a let past the first variable, or another kind of
\ ?n, unsupported). Not ported: a let variable among mkLambdaFVars' or
\ mkForallFVars' xs, a context where locals follow the xs or that holds only
\ some of them, and any other metavariable left in e (delayed-assigned,
\ or inside e) whose context holds one of the xs: all unsupported
\ (Lean's elimMVarDeps would revert it), but for one inside e that is
\ unassigned, assignable and natural or synthetic, its context ending
\ with the xs: reverted as elimMVar does, assigned ?n xs (statement
\ slice B: a fun's pending instance problems; tl-closed).
\ Untrusted: only the kernel's check of the finished term decides.
\ State: tl-frames (a telescope's frame, one per telescope open,
\ meta-must.fs's lf-with-record, in the checker context, ADR 0009) and
\ tlb (the binding loop's fields: not re-entrant within one binding,
\ whose loop builds no other binding).
\ Loads in decimal whatever BASE is, then restores it.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ../lib/lib.fs
require ../lib/runs.fs
require ../lib/slab.fs
require ../core/terms.fs
require ../core/let-terms.fs
require ../core/local-context.fs
require ../present/binder-table.fs
require ./mvars.fs
require ./lctx-views.fs
require ./instantiate.fs
require ./meta-env.fs
require ./term-eqv.fs
require ./meta-must.fs

\ ---- Binder kinds: the declaration's, else the node's.
: lf-binder-of ( pi -- name kind true | false ) lf-pres-binder@ ;
: tl-decl-kind ( d k -- kind true | false )
  over 0< if 2drop false else lf-menv-kind@ then ;
: lf-binder-kind-at ( pi d k -- kind true | false )
  tl-decl-kind if nip true else lf-pres-kind@ then ;
: lf-binder-kind! ( pi d k -- kind )
  lf-binder-kind-at 0= if lf-unported then ;
\ A walk's binder kind: d and k in two cells at addr (d first).
: lf-walk-kind ( pi addr -- kind ) cell-pair@ lf-binder-kind! ;
: lf-binder-name ( pi -- name ) lf-binder-of if drop else 0 then ;
\ The flags of a local made from binder node pi (withLocalDecl's and
\ introN's binderInfo): the node's recorded kind, plus lf-local-lent when
\ it is the export's (lf-pres-lent?), which mkBinding writes back as the
\ export's (tl-named).
: lf-binder-local-kind ( pi -- bi true | false )
  dup lf-pres-kind@ if swap lf-pres-lent? lf-local-lent and or true else drop false then ;

\ ---- withLocalDecl.
\ The local of fvar, named name, of kind flags, a local instance when its
\ type is a class, pushed on the current view.
defer lf-local-classed ( local -- local' outcome )
' outcome-ok is lf-local-classed
: tl-classed ( fvar name flags -- local ) lf-local-new lf-must lf-local-classed lf-must ;
: tl-pushed ( fvar name flags -- fvar view' )
  2>r dup 2r> tl-classed lf-mctx-view swap lf-view-push lf-must ;
: lf-local-decl-new ( type name bi -- fvar view' )
  rot lf-lctx-local lf-must -rot tl-pushed ;
synonym lf-local-push tl-pushed   ( fvar name bi -- fvar view' )
\ mkLetDecl: a let variable, or with nondep a have (its value hidden).
: tl-let-fvar ( type val nondep -- fvar ) if lf-lctx-have else lf-lctx-let then lf-must ;
: lf-let-decl-new ( type val name nondep -- fvar view' )
  swap >r tl-let-fvar r> lf-binder-default tl-pushed ;
: tl-opened ( i*x type name bi xt -- j*x ) >r lf-local-decl-new r> swap lf-with-view ;
: tl-scoped ( i*x xt -- j*x ) lf-term-mark >r catch r> lf-lctx-drop throw ;
: lf-with-local-decl ( i*x type name bi xt -- j*x ) ['] tl-opened tl-scoped ;
: tl-kept-view ( i*x xt -- j*x ) lf-mctx-view lf-with-view ;
: lf-with-new-locals ( i*x xt -- j*x ) ['] tl-kept-view tl-scoped ;
\ withLocalDecl's local of binder node pi, opened in a scope that
\ mvars.fs's lf-locals-mark and lf-locals-back hold.
: tl-local-naming ( pi -- name bi )
  dup lf-binder-name swap lf-binder-local-kind 0= if lf-unported then ;
: lf-binder-local ( pi type -- fvar )
  swap tl-local-naming lf-local-decl-new lf-mctx-view! ;
\ forallTelescopeReducing (Basic.lean:1714-1747): each binder of type
\ opened as a new local (lf-binder-local), a type that is no pi whnf'd at
\ the transparency in force to find one; the body as it stands once none
\ shows. xt ( fvar -- ) sees each local, in order; they stay open, for
\ the caller's scope (lf-with-new-locals) to drop.
: tl-open-pi ( xt pi -- xt body )
  dup dup lf-term-first@ lf-binder-local tuck lf-meta-open lf-must
  >r over execute r> ;
: tl-pi-reduced ( t -- t' pi? )
  dup lf-whnf! dup lf-term-pi? if nip true else drop false then ;
: lf-forall-open ( type xt -- body )
  swap begin dup lf-term-pi? if tl-open-pi true else tl-pi-reduced then 0= until nip ;
\ forallTelescope (Basic.lean:1595, forallTelescopeReducingAuxAux with
\ reducing false, :1586): the same with no whnf, the body the first node
\ that is no pi (simp's dischargeRfl, simp/discharge.fs).
: lf-forall-telescope ( type xt -- body )
  swap begin dup lf-term-pi? while tl-open-pi repeat nip ;

\ ---- forallMetaTelescopeReducing: a frame per telescope open.
begin-structure /tlf
  field: tlf-acc         \ the caller's cell
  field: tlf-type        \ the rest of the type
  field: tlf-d           \ the declaration whose kinds are read, or -1
  field: tlf-k           \ binders passed
  field: tlf-xt          \ ( acc mvar kind -- acc' )
  field: tlf-max         \ Lean's maxMVars?: the binders to pass at most, -1 none
end-structure
/tlf context-slab: tl-frames
: tl ( -- addr ) tl-frames slab-last ;
: tl-fill ( acc type d max xt frame -- )
  tuck tlf-xt ! tuck tlf-max ! tlf-acc cell-triple! ;
: tl-kind ( pi -- kind ) tl tlf-d lf-walk-kind ;
: tl-mv-kind ( kind -- mvkind )
  lf-binder-instance = if mv-synthetic else mv-natural then ;
: lf-binder-mvar ( pi kind -- mvar )
  tl-mv-kind over lf-term-first@ swap lf-mvar-new lf-must
  dup rot lf-binder-name lf-mvar-tag! lf-must ;
: tl-call ( mvar kind -- ) tl tlf-acc @ -rot tl tlf-xt @ execute tl tlf-acc ! ;
: tl-binder ( pi -- )
  dup tl-kind 2dup lf-binder-mvar tuck swap tl-call lf-meta-open lf-must tl tlf-type !
  1 tl tlf-k +! ;
: tl-reduced ( -- more? )
  tl tlf-type @ lf-whnf! dup lf-term-pi? 0= if drop false exit then
  tl tlf-type ! -1 tl tlf-d ! true ;
: tl-full? ( -- flag ) tl dup tlf-k @ swap tlf-max @ = ;   \ maxMVars reached
: tl-step ( -- more? )
  tl-full? if false exit then
  tl tlf-type @ lf-term-pi? if tl tlf-type @ tl-binder true else tl-reduced then ;
: tl-walk ( -- ) begin tl-step 0= until ;
: tl-run ( -- acc body ) tl-walk tl dup tlf-acc @ swap tlf-type @ ;
: tl-framed ( acc type d max xt -- acc' body ) tl tl-fill tl-run ;
\ With maxMVars? some max (Basic.lean:1755): at most max binders, the
\ rest of the type returned as it is once max are passed; -1 for none.
: lf-forall-meta-bounded-telescope ( acc type d max xt -- acc' body )
  tl-frames ['] tl-framed lf-with-record ;
: lf-forall-meta-telescope-reducing ( acc type d xt -- acc' body )
  -1 swap lf-forall-meta-bounded-telescope ;

\ ---- getExpectedNumArgsAux (Meta/Tactic/Apply.lean:21): the binders of
\ e under forallTelescopeReducing at default transparency, and whether the
\ body's head is a metavariable. The telescope is walked with new
\ metavariables in place of Lean's free variables and rolled back
\ (commitWhen false); a head among those new ones is a bound variable of
\ e, no metavariable.
: tl-count ( n mvar kind -- n' ) 2drop 1+ ;
: tl-older-mvar? ( e mark -- flag )
  >r lf-meta-head dup lf-mvar? if lf-term-first@ r> < else r> 2drop false then ;
: tl-expected ( e -- n mvar-head? false )
  lf-mvar-count >r 0 swap -1 ['] tl-count lf-forall-meta-telescope-reducing
  r> tl-older-mvar? false ;
: tl-expected-at ( e -- n mvar-head? false ) ['] tl-expected lf-tr-default lf-meta-at ;
: lf-expected-num-args ( e -- n mvar-head? ) ['] tl-expected-at lf-commit-when drop ;

\ ---- mkBinding (mkLambdaFVars, mkForallFVars, mkLetFVars).
begin-structure /tlb
  field: tlb-xs          \ the variables' address
  field: tlb-view        \ the context their locals are read in
  field: tlb-mode        \ the binding's mode (tl-mode, below)
end-structure
\ A binding's mode: how a variable and a let variable are bound.
begin-structure /tlm
  field: tlm-binder      \ a variable's binder ( dom body -- t flag )
  field: tlm-let         \ a let variable's ( body i -- t )
end-structure
/tlb context-record: tlb
: tl-cell ( addr i -- x ) cells + @ ;
: tl-x ( i -- x ) tlb tlb-xs @ swap tl-cell ;
: tl-local ( i -- local ) tlb tlb-view @ swap tl-x lf-view-local-of ;
\ Binder i's domain: x_i's type instantiated, head-beta reduced and
\ abstracted over x_0 .. x_i-1 (tl-abstract).
: tl-abstract ( t i -- t' ) tlb tlb-xs @ swap lf-meta-abstract lf-must ;
: tl-domain ( i -- dom )
  dup tl-x lf-fvar-type lf-instantiate! lf-meta-head-beta lf-must swap tl-abstract ;
\ The binder of t named as local, of its kind; the export's
\ (lf-pres-marked!) when the local's kind was lent (lf-local-lent).
: tl-marked-kind ( local -- kind' )
  dup lf-local-binder swap lf-local-lent? lf-binder-export and + ;
: tl-named ( t local -- t )
  over swap dup lf-local-name swap tl-marked-kind lf-pres-marked! lf-must ;
\ x_i's binder over body (the mode's lambda or pi), named as its local.
: tl-wrapped ( body i -- t )
  dup tl-local >r tl-domain swap tlb tlb-mode @ tlm-binder @
  execute lf-made! r> tl-named ;
: tl-let ( body i -- t ) tlb tlb-mode @ tlm-let @ execute ;
: tl-wrap ( body i -- t ) dup tl-x lf-fvar-ldecl? if tl-let else tl-wrapped then ;
: tl-binders ( e n -- e' ) begin dup while 1- tuck tl-wrap swap repeat drop ;
: tl-bound ( e addr n view mode -- e' )   \ e instantiated, elimMVar's case done
  tlb tlb-mode ! tlb tlb-view ! over tlb tlb-xs ! dup >r lf-meta-abstract lf-must r>
  tl-binders ;

\ A let variable x_i (a let, or a have: Lean's ldecl, nondep or not),
\ mkBinding's ldecl case with usedLetOnly false: let x : T := v; body, T
\ as a binder's domain, v instantiated and abstracted over x_0 .. x_i-1,
\ nondep kept (the let's binder named as x_i's local). In ?n's type
\ (mkAuxMVarType) for a synthetic opaque ?n, a have is a pi as a variable
\ is and a let is (x : T) -> let x : T := v; body (Lean's "gruesome
\ details", MetavarContext.lean), for x_0 only, whose let needs no lift
\ (else unsupported). mkLambdaFVars' and mkForallFVars' callers give none:
\ unsupported, as for ?n of any other kind.
: tl-unported ( body i -- t ) lf-unported ;
: tl-value ( i -- v ) dup tl-x lf-fvar-value lf-instantiate! swap tl-abstract ;
: tl-let-of ( i lam -- let )
  swap dup tl-x lf-fvar-nondep? swap tl-value -rot lf-let-make lf-made! ;
: tl-let-bound ( body i -- t ) tuck tl-wrapped tl-let-of ;
: tl-relam ( pi -- lam ) dup lf-term-first@ swap lf-term-second@ lf-term-lam lf-made! ;
: tl-over ( pi t -- pi' ) swap lf-term-first@ swap lf-term-pi lf-made! ;
: tl-pi-let ( body i -- t ) tuck tl-wrapped tuck tl-relam tl-let-of tl-over ;
: tl-aux-let ( body i -- t )
  dup tl-x lf-fvar-nondep? if tl-wrapped exit then dup if tl-unported then tl-pi-let ;
\ The four modes (/tlm records, made once at load).
: tl-mode ( binder let -- mode ) align here /tlm allot tuck tlm-let ! tuck tlm-binder ! ;
' lf-term-lam ' tl-unported tl-mode constant tl-lambdas
' lf-term-pi ' tl-unported tl-mode constant tl-foralls
' lf-term-lam ' tl-let-bound tl-mode constant tl-lets
' lf-term-pi ' tl-aux-let tl-mode constant tl-auxes

\ elimMVar's case: e an unassigned metavariable whose context holds some
\ of the n variables, all at its end (else unsupported).
begin-structure /tle
  field: tle-mvar        \ e
  field: tle-n           \ the variables' count
  field: tle-xs          \ and address (2! stores the pair)
  field: tle-found       \ a metavariable inside e that sees them (tl-closed)
end-structure
/tle context-record: tle
: tle! ( mvar addr n -- ) tle tle-n 2! tle tle-mvar ! ;
: tle-x ( i -- x ) tle tle-xs @ swap tl-cell ;
: tle-view ( -- view ) tle tle-mvar @ lf-goal-view ;
: tle-index ( i -- k true | false ) tle-view swap tle-x lf-view-find ;
: tle-placed? ( i -- flag )
  dup tle-index 0= if drop false exit then swap tle-view lf-view-count tle tle-n @ - + = ;
\ Whether a context holds one of the variables.
: tle-holds? ( view i -- view flag ) tle-x over swap lf-view-has? ;
: tle-sees? ( view -- flag ) tle tle-n @ ['] tle-holds? any? nip ;
: tle-tail? ( -- flag ) tle tle-n @ ['] tle-placed? all? ;
\ ?n's type, kind and context; ?n xs; e delayed-assigned or assigned.
: tl-aux-kind ( -- kind )
  tle tle-mvar @ dup lf-mvar-assignable? if lf-mvar-kind drop else drop mv-opaque then ;
: tl-aux-view ( -- view ) tle-view dup lf-view-count tle tle-n @ - run-take lf-must ;
: tl-aux ( type -- aux ) tl-aux-kind tl-aux-view lf-mvar-new-at lf-must ;
: tl-applied ( aux -- r ) tle tle-n @ 0 ?do i tle-x lf-term-app lf-made! loop ;
: tl-delayed ( aux -- )
  tle tle-n @ 0 ?do i tle-x lf-delay-fvar lf-must loop
  tle tle-mvar @ tle tle-n @ lf-mvar-delay lf-must ;
: tl-assigned ( r -- r ) tle tle-mvar @ over lf-mvar-assign lf-must ;
: tl-settle ( aux r -- r )
  tle tle-mvar @ lf-mvar-kind drop mv-opaque =
  if swap tl-delayed else nip tl-assigned then ;
defer tl-bind-in ( e addr n view mode -- e' )
: tl-aux-mode ( -- mode ) tl-aux-kind mv-opaque = if tl-auxes else tl-foralls then ;
: tl-aux-type ( mvar addr n -- type )
  >r >r dup lf-goal-type swap lf-goal-view r> r> rot tl-aux-mode tl-bind-in ;
: tl-revert ( mvar addr n -- r )
  2>r dup 2r@ tl-aux-type swap 2r> tle! tl-aux dup tl-applied tl-settle ;
: tl-elim ( e addr n -- e' )
  >r over swap r> tle! dup lf-mvar-open? 0= if exit then
  tle-view tle-sees? 0= if exit then
  tle-tail? 0= if lf-unported then tle tle-xs @ tle tle-n @ tl-revert ;
\ elimMVarDeps beyond that case (statement slice B): each metavariable
\ left inside e that sees one of the variables is reverted as elimMVar
\ does, when it is unassigned and assignable, natural or synthetic, its
\ context ending with them (assigned ?n xs, ?n of its kind in the context
\ before them), and e instantiated again; any other (synthetic opaque,
\ whose ?n xs Lean puts in e's place, delayed-assigned, not assignable,
\ with locals after the variables, or with no context) is refused
\ (unsupported). The test throws nothing and writes only tle-found (it
\ runs inside lf-term-holds-skip-with?'s walk, whose context is the cell).
\ The walk skips a node whose word shows no term metavariable, the root
\ first (elimMVarDeps' visit, !e.hasMVar: MetavarContext.lean:1127; the
\ test passes only on a term metavariable, so skipping a node with level
\ ones only too finds the same).
: tl-sees-xs? ( x leaf -- x flag )
  dup lf-mvar? 0= if drop false exit then lf-mvar-view 0= if true exit then tle-sees? ;
: tl-keep ( addr leaf -- addr flag )
  2dup tl-sees-xs? nip if over ! true else drop false then ;
: tl-offender ( e -- mvar true | false )
  dup lf-term-expr-mvar-free? if drop false exit then
  tle tle-found ['] tl-keep ['] lf-term-expr-mvar-free? lf-term-holds-skip-with? lf-must
  dup if tle tle-found @ swap then ;
: tl-assignable? ( mvar -- flag )
  dup lf-mvar-open? over lf-mvar-assignable? and 0= if drop false exit then
  lf-mvar-kind dup if drop mv-opaque <> then ;
: tl-xs ( -- addr n ) tle tle-n 2@ ;
: tl-inner ( e mvar -- e' )
  dup tl-assignable? 0= if lf-unported then
  dup tl-xs tle! tle-tail? 0= if lf-unported then tl-xs tl-revert drop lf-instantiate! ;
: tl-closed ( e -- e ) begin dup tl-offender 0= if exit then tl-inner again ;
: tl-binding ( e addr n view mode -- e' )
  2>r 2>r lf-instantiate! 2r@ tl-elim tl-closed 2r> 2r> tl-bound ;
' tl-binding is tl-bind-in
\ (Lean's mkLambdaFVars, mkForallFVars and mkLetFVars give e as it is
\ for no variable.)
: tl-made ( e fvars n mode -- e' )
  over 0= if drop 2drop exit then lf-mctx-view swap tl-binding ;
: lf-mk-lambda-fvars ( e fvars n -- e' ) tl-lambdas tl-made ;
: lf-mk-forall-fvars ( e fvars n -- e' ) tl-foralls tl-made ;
: lf-mk-let-fvars ( e fvars n -- e' ) tl-lets tl-made ;
\ mkLambdaFVars #[x] e, x's cell set just before it runs (it runs no
\ caller's code, so it never meets another).
1 cells context-record: tl-one
: lf-mk-lambda1 ( e fvar -- e' ) tl-one ! tl-one 1 lf-mk-lambda-fvars ;
: tl-under ( i*x xt fvar -- j*x e ) tuck >r execute r> lf-mk-lambda1 ;
: lf-lambda-local ( i*x xt type name bi -- j*x e ) ['] tl-under tl-opened ;
base !   \ the BASE this file was loaded with
