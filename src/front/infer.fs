\ The front end's type inference, first cases (plan FE1c; ADR 0021 D6): a
\ port of Lean 4.35.0's Meta.inferType (Lean/Meta/InferType.lean,
\ inferTypeImp) over the term store, with no use of src/kernel/. Like
\ Lean's, it infers without checking: an ill-typed term may get a type.
\ lf-infer ( term -- type outcome ):
\ - a constant: its declaration's type with the universe parameters
\   instantiated (inferConstType; another number of levels is invalid, as
\   Lean throws); a free variable: its local declaration's type; a
\   metavariable: its declaration's type; Sort u: Sort (u + 1);
\ - an application f a1 .. an whose head is one of those or a lambda
\   (a beta redex; the lambda's type nested as below) (inferAppType):
\   the head's type with each pi's bound variable instantiated by the
\   next argument, with beta where a bound variable heads an application
\   (instantiateBetaRevRange); a type that is no pi is reduced by whnfCore
\   (front/whnf.fs) and must then be one (Lean's whnf: a result whnf could
\   unfold further, its head a definition or unknown, answers unsupported;
\   one with a free variable, metavariable, sort, lambda or any other
\   constant at the head is invalid, as Lean throws "function expected").
\ - a lambda (inferLambdaType): its binders opened with new free
\   variables, the body's type (one of the above) inferred and closed
\   into pis over them (mkForallFVars), each with its lambda's name and
\   kind.
\ - a pi (inferForallType): its binders opened, the body's level and the
\   domains' (getLevel) combined with mkLevelIMax' and normalized; a
\   domain, or a lambda's body, that is itself a pi is inferred so,
\   nested (statement slice B).
\ - a projection e.i, alone or at an application's head (inferProjType,
\   S2 merge B: n + 0 unfolds to instAddNat.1 n 0): e's type, whnf'd,
\   must be the inductive type S with one constructor applied to its
\   parameters (invalid otherwise, Lean's "invalid projection"); the
\   constructor's type at those, its fields before i put in as e.j, then
\   field i's domain with its parameter annotations consumed.
\ A number literal's type is Nat, a string literal's String (Lean's
\ Literal.type; the string's since statement slice C).
\ Never a guess: unsupported for a let, an
\ application with any other head, a lambda or pi whose body or domain
\ is a lambda, a let or none of the above (let telescopes: plan FE1c),
\ a projection of a structure with indices or
\ of a term that is or is headed by a projection, lambda, pi or let (a
\ nested inference: plan FE1c), a level Lean would get by
\ assigning a metavariable Sort ?u, a beta step under a binder of the
\ type (front/beta-inst.fs), and Sort's legacy numeric form.
\ Outcomes: ok; invalid for no term, a loose bound variable, a stale
\ leaf, an unknown constant, a wrong number of levels, a function
\ expected; unsupported as above; full when a store or slab has no room;
\ exhausted when whnfCore's fuel runs out (the fuel is per lf-whnf-core
\ call, so one inference may spend it once per argument and binder). A
\ failure gives -1.
\ lf-get-level ( type -- level outcome ): Lean's getLevel, the level u of
\ the type's inferred type once whnfCore makes it Sort u, with the same
\ outcomes (FE1g-3's by-sorry uses it, as Lean's mkSorry does);
\ lf-whnf-firm? ( term -- flag outcome ): whether whnf's delta could go
\ further than whnfCore's result (FE1g-4's by-intro asks); a refused
\ decode of the head's declaration passed on.
\ lf-meta-dec-level ( type -- level outcome ): Lean's getDecLevel
\ (Meta/DecLevel.lean:57-76): the type's level (getLevel), its level
\ metavariables instantiated and normalized (normalizeLevel), then
\ decremented (decLevel): succ u gives u; a max or imax whose two sides
\ both decrement gives mkLevelMax' of the two (no assignment below the
\ root, processMax); an assignable level metavariable at the root is
\ assigned succ ?w for a fresh ?w, the answer (one of an outer depth,
\ levelAssignDepth, is read-only); zero, a parameter or anything else is
\ Lean's "invalid universe level" (invalid; error 100 where a user sees
\ it). Full when a store has no room (a fresh ?w may then stay, unassigned
\ and named by no term: Lean's assignment cannot fail, so it has nothing
\ to restore).
\ lf-meta-dec-fixed ( level -- level' outcome ): decAux? with
\ canAssignMVars false (processMax's, and level-defeq.fs's solve for a
\ successor against a max or an imax), on an instantiated level: the
\ decrement as above, or -1 when there is none; assigns nothing; full
\ when a store has no room.
\ Not re-entrant: one inference at a time per context uses the slabs
\ below (whnfCore and the instantiations it calls keep their own). Each
\ lambda or pi inferred adds its binders' free variables to the local
\ context, which only grows while a declaration is elaborated
\ (core/local-context.fs): the context is emptied with the declaration.
\ Untrusted: only the kernel's check of a finished term decides anything.
\ State: the record if-state (inferProjType's projection) and the slabs
\ if-args (the arguments, last first), if-levels (a constant's universe
\ arguments), if-xs and if-lams (a lambda's free variables and binders),
\ in the checker context. Loads in decimal
\ whatever BASE is, then restores it.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ../lib/lib.fs
require ../core/terms.fs
require ../core/levels.fs
require ../core/generation-handles.fs
require ../core/local-context.fs
require ../core/constant-references.fs
require ../core/constant-term-boundary.fs
require ../core/input.fs
require ../core/projections.fs
require ../core/string-literals.fs
require ../core/name-equal.fs
require ./mvars.fs
require ./instantiate.fs
require ./level-params.fs
require ../present/binder-table.fs
require ./level-simp.fs
require ./level-normalize.fs
require ./meta-spine.fs
require ./whnf.fs
require ./term-eqv.fs
require ./beta-inst.fs
require ./nat-offset.fs

begin-structure /if
  field: if-proj    \ inferProjType's projection
end-structure
/if context-record: if-state
1 cells context-slab: if-args     \ the application's arguments, last first
1 cells context-slab: if-levels   \ a constant's universe arguments

: if-tag ( term -- tag ) lf-term-tag@ ;
: if-fail ( x outcome -- -1 outcome ) nip no-result ;
: if-bad ( x -- -1 outcome ) outcome-invalid if-fail ;

\ ---- Leaves.
: if-const-type ( const d -- type outcome )
  swap if-levels lf-meta-levels-fill ok-then? 0= if no-result exit then
  dup lf-menv-type swap lf-menv-params 0 if-levels slab-at swap
  lf-meta-instantiate-level-params ;
\ d's type at const's universe arguments, another number of them invalid.
: if-at-levels ( const d -- type outcome )
  2dup swap lf-meta-arity? 0= if 2drop -1 outcome-invalid exit then
  if-const-type ;
: if-const ( const -- type outcome ) dup lf-meta-const-decl ['] if-at-levels ok-apply2 ;
: if-fvar ( fvar -- type outcome )
  dup lf-fvar-live? if lf-fvar-type outcome-ok else outcome-invalid if-fail then ;
: if-mvar ( mvar -- type outcome )
  lf-mvar-type if outcome-ok else -1 outcome-invalid then ;
: if-sort-new ( level -- type outcome )
  dup lf-level-identity 0= if drop -1 outcome-full exit then
  lf-hterm-sort lf-made-term ;
: if-sort ( sort -- type outcome )
  lf-term-first@ lf-level-succ if if-sort-new else -1 outcome-full then ;
\ A number's type (Lean's Literal.type; branch s2-tactics: Meta.check of
\ rewriting's motive meets OfNat.ofNat Nat 1 (instOfNatNat 1)).
: if-lit ( lit -- type outcome ) drop lf-meta-nat ;
: if-str ( lit -- type outcome ) drop lf-meta-string ;
: if-leaf ( term tag -- type outcome )
  case lf-tag-constant of if-const endof  lf-tag-fvar of if-fvar endof
    lf-tag-mvar of if-mvar endof  lf-tag-symbolic-sort of if-sort endof
    lf-tag-lit of if-lit endof  lf-tag-str of if-str endof  lf-tag-bvar of if-bad endof
    >r outcome-unsupported if-fail r> endcase ;

\ ---- Applications (inferAppType): the arguments in if-args. As Lean's,
\ the pis of the head's type are entered without putting the arguments
\ in; at a type that is no pi, and at the end, the arguments since the
\ last such point, j to i - 1, are put in at once, with beta
\ (instantiateBetaRevRange, front/beta-inst.fs). In if-args, last first,
\ they are the m = i - j cells from n - i on, the last one first, as
\ instantiateRev takes them.
: if-spine ( term -- head outcome ) if-args lf-meta-spine ;
: if-lam? ( term -- flag ) if-tag lf-tag-lam = ;
: if-pi? ( term -- flag ) if-tag lf-tag-pi = ;
\ A type that is no pi: whnfCore's result must be one; an inert head
\ (no pi whnf could make) is "function expected", anything else needs
\ whnf's delta.
lf-tag-fvar lf-tag-mvar lf-tag-symbolic-sort lf-tag-lam 4 lf-tags constant if-inerts
: if-inert? ( term -- flag ) if-inerts lf-term-in? ;
\ A constant no declaration has is not firm; one whose declaration could
\ not be decoded passes that outcome on (full as full): lf-meta-firm-const?.
: if-firm ( head -- flag outcome )
  dup if-tag lf-tag-constant = if lf-meta-firm-const? else if-inert? outcome-ok then ;
\ Invalid where whnf leaves the head (Lean throws), unsupported where its
\ delta might go on, a refused decode passed on.
: if-firm-or ( head -- outcome )
  if-firm ok-then? if if outcome-invalid else outcome-unsupported then then ;
: if-no-pi ( type -- outcome ) lf-meta-app-head if-firm-or ;
\ Where whnfCore leaves a definition at the head, Lean's whnfD unfolds it
\ (inferAppType's whnf, getLevel's whnfD: outParam (Type) in HAdd.hAdd's
\ binders; branch s2-tactics, with merge A's delta).
\ (A declaration that could not be decoded passes its outcome on.)
: if-unfolds? ( type -- flag outcome )
  lf-meta-app-head dup if-tag lf-tag-constant = 0= if drop false outcome-ok exit then
  lf-meta-firm-const? ok-then? if 0= outcome-ok else false swap then ;
\ At least default transparency (withAtLeastTransparency .default,
\ InferType.lean:229): all stays all.
: if-whnf-d ( type -- type' outcome ) ['] lf-meta-whnf lf-tr-default lf-with-at-least ;
: if-delta-by ( type flag -- type' outcome ) if if-whnf-d else outcome-ok then ;
: if-delta ( type -- type' outcome ) dup if-unfolds? ['] if-delta-by ok-apply2 ;
: if-pi-of ( type -- pi outcome )
  dup if-pi? if outcome-ok else dup if-no-pi if-fail then ;
: if-to-pi ( type -- pi outcome )
  lf-whnf-core ['] if-delta ok-apply ['] if-pi-of ok-apply ;
: if-n ( -- n ) if-args slab-count ;
\ inferAppType's loop, j (the first argument not put in yet) on the stack:
\ arguments j .. i-1 put into type (instantiateRevRange j i), its whnf a pi.
: if-rev ( i j -- addr m ) over swap - swap if-n swap - if-args slab-at swap ;
: if-flush ( type i j -- type' outcome ) if-rev lf-meta-instantiate-rev-beta ;
: if-pi-body ( type -- body outcome )
  if-to-pi ok-then? if lf-term-second@ outcome-ok else no-result then ;
: if-flushed ( type i j -- body outcome ) if-flush ['] if-pi-body ok-and ;
: if-enter ( type j i -- type' j' outcome )
  2 pick if-pi? if drop swap lf-term-second@ swap outcome-ok exit then
  dup >r swap if-flushed r> swap ;
: if-flush-rest ( type j -- type' outcome ) if-n swap if-flush ;
: if-args-in ( type -- type' outcome )
  0 if-n ['] if-enter ok-each ['] if-flush-rest ok-apply2 ;
\ A spine's head is no application; a pi or let there answers
\ unsupported (if-leaf), a projection and a lambda are inferred below
\ (if-head-type). The head's type
\ comes first, then the arguments fill if-args: inferring a projection's
\ structure uses if-args too.
: if-leaf-type ( head -- type outcome ) dup if-tag if-leaf ;
: if-app-of ( term type -- type' outcome )
  swap if-spine ok-then? if drop if-args-in else nip no-result then ;
\ A term, its head's type by xt ( head -- type outcome ).
: if-body-by ( term xt -- type outcome )
  over lf-meta-app? 0= if execute exit then
  over lf-meta-app-head swap execute ['] if-app-of ok-apply2 ;

\ ---- Projections (inferProjType, InferType.lean:128): e.i of the
\ structure S has the type of field i of S's one constructor applied to
\ the parameters of e's type (whnf'd), each earlier field j put in as
\ e.j, the field's type whnf'd to a pi whose domain is the answer, its
\ optParam, autoParam, outParam and semiOutParam annotations consumed.
\ Invalid (Lean's "invalid projection") when e's type is not an
\ application of the inductive type S with one constructor and
\ parameters plus indices arguments, or a field type is no pi.
\ Unsupported: S with indices (no structure has them), and e itself a
\ projection, lambda, pi or let or headed by one (inferring it would
\ nest this inference: plan FE1c, nested telescopes).
: if-p ( -- addr ) if-state if-proj ;
: if-s ( -- name ) if-p @ lf-proj-leaf lf-proj-name ;
: if-e ( -- e ) if-p @ lf-proj-struct ;
: if-e-type ( -- type outcome )
  if-e ['] if-leaf-type if-body-by ['] if-whnf-d ok-apply ;
: if-named? ( d -- flag ) lf-menv-name if-s lf-name-same? ;
: if-induct? ( d -- flag ) dup lf-menv-kind lf-kind-inductive = swap if-named? and ;
: if-one-ctor ( data -- name true | false )
  lf-ity-ctors@ 1 = if @ true else drop false then ;
: if-arity ( data -- params indices ) dup lf-ity-params lf-more-field
  swap lf-ity-indices lf-more-field ;
\ S's data, after the head was found S: its constructor's name.
: if-shape ( data -- ctor outcome )
  dup if-arity tuck + if-n <> if drop if-bad exit then
  if outcome-unsupported if-fail exit then
  if-one-ctor if outcome-ok else -1 outcome-invalid then ;
: if-ctor-kind ( d -- d outcome )
  dup lf-menv-kind lf-kind-constructor = if outcome-ok else if-bad then ;
: if-ctor ( name -- d outcome ) lf-menv-find ['] if-ctor-kind ok-apply ;
\ e's type's head, a constant naming S: S's constructor's declaration.
: if-data ( d -- data outcome ) lf-menv-data dup if outcome-ok else if-bad then ;
: if-induct-data ( d -- data outcome ) dup if-induct? if if-data else if-bad then ;
: if-struct ( head -- d outcome )
  lf-meta-const-decl ['] if-induct-data ok-apply ['] if-shape ok-apply
  ['] if-ctor ok-apply ;
: if-ctor-type ( head -- type outcome )
  dup if-tag lf-tag-constant <> if if-bad exit then
  dup if-struct ['] if-at-levels ok-apply2 ;
\ The constructor's type applied to the parameters, which if-args holds.
: if-params-in ( type -- type' outcome )
  if-spine ['] if-ctor-type ok-apply ['] if-args-in ok-apply ;
: if-pi-or-bad ( type -- pi outcome ) dup if-pi? if outcome-ok else if-bad then ;
: if-pi-whnf ( type -- pi outcome ) if-whnf-d ['] if-pi-or-bad ok-apply ;
: if-field ( j -- proj outcome ) if-e swap if-s swap lf-proj-of ;
: if-skip-body ( j pi -- type' outcome )
  lf-term-second@ swap if-field ['] lf-meta-instantiate1 ok-apply2 ;
: if-skip ( type j -- type' outcome ) swap if-pi-whnf ['] if-skip-body ok-apply2 ;
: if-fields ( type -- type' outcome )
  if-p @ lf-proj-leaf lf-proj-idx 0 ?do
    i if-skip dup ok? 0= if unloop exit then drop
  loop outcome-ok ;
: if-domain ( type -- type' outcome )
  if-pi-whnf ok-then? if lf-term-first@ lf-meta-consume-annotations outcome-ok
  else no-result then ;
: if-proj-type ( p -- type outcome )
  if-p ! if-e-type ['] if-params-in ok-apply ['] if-fields ok-apply
  ['] if-domain ok-apply ;
\ A lambda at an application's head (a beta redex: simp's rewrite with a
\ hypothesis rule, fun h => eq_true (h1 h) applied): its type by
\ inferLambdaType (below), its binders above the enclosing telescope's
\ and popped again, as Lean's inferAppType infers any head. A
\ projection's structure headed by a lambda stays unsupported (if-leaf:
\ its body's projections would share if-state's record).
defer if-lam-head ( lam -- type outcome )
: if-head-type ( head -- type outcome )
  dup lf-proj? if if-proj-type exit then
  dup if-lam? if if-lam-head exit then if-leaf-type ;
: if-app ( term -- type outcome ) ['] if-head-type if-body-by ;

\ ---- Lambdas (inferLambdaType, with mkForallFVars): each binder opened
\ with a new free variable of its domain (lambdaTelescope; the local
\ context keeps them, as it only grows while a declaration is
\ elaborated), the body's type inferred, then closed again into pis over
\ the variables, each with its lambda's name and kind. The type and each
\ domain are instantiated first (lf-instantiate-mvars), as mkBinding's
\ elimMVarDeps follows assignments; a metavariable left is kept as it is
\ (MetavarContext.lean:1201-1206: getInScope of its local context and
\ the variables is empty, since they are new and in no view, so no
\ metavariable's context holds them; DiscrTree's isProof of a lambda
\ over an instance's telescope, `fun a b => a ≤ b` in Std.Refl).
1 cells context-slab: if-xs     \ the telescope's free variables, first first
1 cells context-slab: if-lams   \ and the lambdas they opened
: if-x ( i -- fvar ) if-xs slab-at @ ;
\ The variables from cell base to cell i of if-xs: those a telescope
\ opened above an enclosing one's (base: the count when it began).
: if-span ( base i -- addr n ) over - swap if-xs slab-at swap ;
: if-open ( lam -- body outcome )
  dup if-lams slab-push ok-then? 0= if no-result exit then
  dup lf-term-first@ lf-lctx-local ok-then? 0= if if-fail exit then
  dup if-xs slab-push ok-then? 0= if if-fail exit then
  lf-meta-open ;
: if-fresh ( -- ) if-xs slab-clear if-lams slab-clear ;
\ Each binder of the node kind tag opened, outermost first, above any an
\ enclosing telescope opened (lambdaTelescope, forallTelescope).
: if-opened ( term tag -- body outcome )
  begin over if-tag over = while
    swap if-open ok-then? 0= if nip no-result exit then swap
  repeat drop outcome-ok ;
: if-telescope ( term -- body outcome ) lf-tag-lam if-opened ;
\ A term, instantiated, abstracted over the variables of if-xs from cell
\ base to cell i.
: if-over ( term base i -- term' outcome ) if-span lf-meta-abstract ;
: if-pi-named ( i pi -- pi outcome ) swap if-lams slab-at @ lf-meta-named ;
: if-pi-made ( body i dom -- pi outcome )
  rot lf-term-pi room-result ['] if-pi-named ok-apply2 ;
\ Variable i's domain over the variables from base before it.
: if-dom-over ( base i dom -- dom' outcome ) -rot if-over ;
: if-dom ( base i -- dom outcome )
  dup if-x lf-fvar-type lf-instantiate-mvars ['] if-dom-over ok-apply3 ;
: if-pi ( body base i -- pi outcome ) tuck if-dom ['] if-pi-made ok-apply3 ;
\ mkForallFVars over the variables above base: the type abstracted over
\ them, then a pi for each, the newest first, each popped once closed, so
\ that the enclosing telescope's are left as they were.
: if-x-drop ( -- ) if-xs slab-drop if-lams slab-drop ;
\ ok-fold's arguments for a step ( x k base -- x' outcome ) run once for
\ each variable above base, each step popping one.
: if-above ( base x -- x n base ) swap dup if-xs slab-since swap ;
: if-pi-last ( type k base -- pi outcome )
  nip if-xs slab-count 1- if-pi if-x-drop ;
: if-close-at ( base type -- base type' outcome ) over if-xs slab-count if-over ;
: if-closing ( base type -- type' outcome ) if-above ['] if-pi-last ok-fold ;
: if-close ( base type -- type' outcome )
  lf-instantiate-mvars ok-then? 0= if nip no-result exit then
  if-close-at ['] if-closing ok-apply2 ;
\ A lambda's body or a pi's domain that is itself a pi: its type by
\ inferForallType, nested (statement slice B: (p → q) → q, fun x => ∀ y,
\ p); its binders pushed above the enclosing telescope's and popped again.
defer if-nested ( pi -- type outcome )
: if-body ( term -- type outcome ) dup if-tag lf-tag-pi = if if-nested exit then if-app ;
: if-lambda ( lam -- type outcome )
  if-xs slab-count swap if-telescope ['] if-body ok-apply ['] if-close ok-apply2 ;
' if-lambda is if-lam-head

\ ---- Pis (inferForallType): the binders opened (forallTelescope), the
\ body's level and each domain's (getLevel: the type of the type, by
\ whnfCore a sort), combined from the last binder to the first with
\ mkLevelIMax' (front/level-simp.fs) and normalized
\ (front/level-normalize.fs): Sort of that. A type of a type that is no
\ sort is invalid (Lean: type expected) when whnf could not make one,
\ unsupported when it might (a definition) or when Lean would assign a
\ metavariable Sort ?u.
: if-sort? ( term -- flag ) if-tag lf-tag-symbolic-sort = ;
: if-no-sort ( type -- outcome )
  lf-meta-app-head dup if-tag lf-tag-mvar = if drop outcome-unsupported exit then
  if-firm-or ;
: if-sort-of ( T -- level outcome )
  dup if-sort? if lf-term-first@ outcome-ok else dup if-no-sort if-fail then ;
: if-sort-level ( T -- level outcome )
  dup if-sort? if lf-term-first@ outcome-ok exit then
  lf-whnf-core ['] if-delta ok-apply ['] if-sort-of ok-apply ;
: if-get-level ( type -- level outcome )
  if-body ['] if-sort-level ok-apply ;
: if-pi-telescope ( term -- body outcome ) lf-tag-pi if-opened ;
: if-imax-of ( lvl level -- lvl' outcome ) swap lf-meta-imax ;
\ The last binder opened, popped: a nested pi in its domain pushes its own.
: if-x-pop ( -- fvar ) if-lams slab-drop if-xs slab-pop ;
: if-imax-step ( lvl k base -- lvl' outcome )
  2drop if-x-pop lf-fvar-type if-get-level ['] if-imax-of ok-apply2 ;
\ The binders above base, the slabs' count when the telescope began.
: if-imaxes ( base lvl -- lvl' outcome ) if-above ['] if-imax-step ok-fold ;
: if-forall ( pi -- type outcome )
  if-xs slab-count swap if-pi-telescope ['] if-get-level ok-apply ['] if-imaxes ok-apply2
  ['] lf-meta-level-normalize ok-apply ['] if-sort-new ok-apply ;
' if-forall is if-nested

: if-run ( term -- type outcome )
  if-fresh dup lf-term-root? 0= if outcome-invalid if-fail exit then
  dup if-lam? if if-lambda else if-body then ;
\ withInferTypeConfig (InferType.lean:228-234): whnfCore's settings at
\ their defaults (meta-config.fs) while the type is inferred, put back
\ after; at the defaults, as Lean, no scope at all.
: if-defaults ( -- flags mode ) lf-defeq-flags lf-meta-defaults lf-defeq-mode ;
: lf-infer ( term -- type outcome )
  lf-defeq-flags lf-meta-settings and 0= if if-run exit then
  ['] if-run if-defaults lf-meta-with ;
\ Whether Lean's whnf would leave a term whnfCore made as it is: its head
\ inert (a free variable, metavariable, sort or lambda) or a constant of
\ the input that is no definition; false where delta might go on (a
\ definition, or a constant the input does not hold); a head whose
\ declaration could not be decoded passes that outcome on.
: lf-whnf-firm? ( term -- flag outcome ) lf-meta-app-head if-firm ;
\ Lean's getLevel (Meta/InferType.lean): the level u of a type's type,
\ which whnf must make Sort u; the cases as inferForallType's above.
: lf-get-level ( type -- level outcome )
  lf-infer ['] if-sort-level ok-apply ;

\ ---- getDecLevel. Below the root a bottom-up walk (dag-walk.fs) whose
\ image is the decrement + 1, 0 for none (a walk's images are not
\ negative); the root may assign.
begin-structure /idl
  /dw +field idl-walk
end-structure
/idl context-record: idl
: idl-walk@ ( -- walk ) idl idl-walk ;
: idl-max? ( l -- flag )
  lf-level-tag@ lf-level-tag-max lf-level-tag-imax one-of2? ;
: idl-pending ( l walk -- child true | false )
  over idl-max? 0= if 2drop false exit then
  >r dup lf-level-first@ swap lf-level-second@ r> dw-want2 ;
: idl-img ( l -- image ) idl-walk@ dw-image ;
: idl-both ( l -- a b ) dup lf-level-first@ idl-img swap lf-level-second@ idl-img ;
: idl-max ( l walk -- image )
  >r idl-both 2dup 0= swap 0= or if 2drop r> drop 0 exit then
  1- swap 1- swap lf-meta-max dup ok? if drop r> drop 1+ else r> dw-refuse drop 0 then ;
: idl-build ( l walk -- image )
  over lf-level-tag@ lf-level-tag-succ = if drop lf-level-first@ 1+ exit then
  over idl-max? if idl-max else 2drop 0 then ;
:noname ( -- ) ['] idl-pending idl-walk@ dw-pending ! ['] idl-build idl-walk@ dw-build ! ;
  context-setup
: idl-image ( level -- image outcome )
  lf-level-count @ idl-walk@ dw-size ! idl-walk@ dw-run ;
\ decAux? that may not assign (the walk); level-defeq.fs's solve uses it.
: lf-meta-dec-fixed ( level -- level' outcome ) idl-image swap 1- swap ;
: idl-answer ( image -- level outcome ) ?dup if 1- outcome-ok else -1 outcome-invalid
  then ;
: idl-dec ( level -- level' outcome ) idl-image ['] idl-answer ok-apply ;
\ An assignable ?u at the root: ?u := succ ?w for a fresh ?w, the answer.
\ Lean's assignment cannot fail; here the stores may have no room (full),
\ and then ?w, made already, stays unassigned and named by no term.
: idl-assign ( w mvar succ -- w outcome )
  lf-level-mvar-assign ok-or-none ;
: idl-succ-of ( mvar w -- w outcome )
  tuck lf-level-succ if idl-assign else 2drop -1 outcome-full then ;
: idl-fresh ( mvar -- w outcome )
  lf-level-mvar-new ['] idl-succ-of ok-apply2 ;
: idl-open? ( level -- flag outcome )
  dup lf-level-mvar? if lf-level-assignable-mvar? else drop false outcome-ok then ;
: idl-by ( level flag -- level' outcome ) if idl-fresh else idl-dec then ;
: idl-decrement ( level -- level' outcome ) dup idl-open? ['] idl-by ok-apply2 ;
: lf-meta-dec-level ( type -- level outcome )
  lf-get-level ['] lf-level-instantiate-mvars ok-apply
  ['] lf-meta-level-normalize ok-apply ['] idl-decrement ok-apply ;

base !   \ the BASE this file was loaded with
