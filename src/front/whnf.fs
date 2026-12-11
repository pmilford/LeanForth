\ The front end's whnfCore and whnf (plan FE1c, S1 appendix D, S2 merge A;
\ ADR 0021 D6): ports of Lean 4.35.0's Meta.whnfCore (Lean/Meta/WHNF.lean,
\ with whnfEasyCases, reduceRec and projectCore?) under Meta's default
\ configuration (beta, zeta, zetaDelta, zetaHave, iota and proj :=
\ yesWithDelta on), of whnf (whnfImp, 1060) and of unfoldDefinition? (844),
\ over the term store, with no use of src/kernel/.
\ lf-whnf-core ( term -- term' outcome ) repeats one step on the term
\ until none applies:
\ - a sort, binder, literal or constant is itself; a loose bound variable
\   is invalid (Lean panics);
\ - an assigned metavariable is its value; a let variable of the local
\   context its value (zetaDelta); a let is its body with the value put in;
\ - a projection reduces its structure with whnf first (a frame, below);
\   when that is a constructor applied to more than its parameters and the
\   field's index, it is that argument; else the projection stays;
\ - an application f a1 .. an: a lambda head takes the arguments
\   (lf-meta-head-beta); an assigned metavariable, a let variable, a let
\   or a projection at the head is replaced as above, the arguments kept;
\   a recursor at the head reduces its major premise with whnf first (at
\   transparency all for Acc.rec and WellFounded.rec at default, isWFRec),
\   then, when that is a constructor application, fires the constructor's
\   rule (iota: the rule's right side, its universe parameters
\   instantiated, applied to the parameters, motives and minor premises,
\   the constructor's fields and the arguments after the major premise);
\   any other major premise leaves it; any other head, an unassigned
\   metavariable included, ends the reduction.
\ lf-whnf-core-at-defeq ( term -- term' outcome ) is whnfCoreAtDefEq
\ (ExprDefEq.lean, backward.isDefEq.lazyWhnfCore true: proj :=
\ yesWithDeltaI): a projection's structure, and everything inside that
\ reduction, by whnfAtMostI (instances transparency in place of all,
\ default or implicit).
\ lf-meta-whnf ( e -- e' outcome ) is whnf at the configured transparency
\ (meta-config.fs): whnfCore, then reduceNat? (front/reduce-nat.fs, plan
\ S3a: Nat.succ or one of the fourteen operations whose arguments pass
\ withNatValue's test and whose whnf are literals or Nat.zero folds to a
\ literal, or Bool.true or Bool.false; an exponent above 256 answers
\ unsupported), then unfoldDefinition? (front/unfold.fs, lf-unfold-step-at):
\ when it unfolds, whnf again on the result. lf-meta-unfold ( e -- e' flag outcome ) is
\ unfoldDefinition? alone: the result and true, or e and false (none);
\ lf-meta-unfold-at ( e mode -- e' flag outcome ) the same with the head's
\ unfoldability at transparency mode (lf-tr-all: ignoreTransparency).
\ lf-meta-unfold-proj-inst ( e -- e' flag outcome ) is
\ unfoldProjInstWhenInstances? alone (isDefEqProjInst's, defeq.fs).
\ lf-reduce-matcher ( e -- e' flag outcome ) is reduceMatcher? (below).
\ lf-meta-reduce-nat? ( e -- e' flag outcome ) is Meta.reduceNat? alone
\ (WHNF.lean:1010-1035, isDefEqNat's; below): the folded literal and
\ true, or e and false (none); lf-meta-nat-shape? ( e -- flag ) its
\ match alone.
\ Where unfold.fs asks for a class field (reduceProj? at instances
\ transparency), the structure's whnf runs at instances and, when it is a
\ constructor, the field applied to the unfolded term's arguments with
\ head beta is the result; else unfoldDefault's result stands (ask-keep)
\ or nothing unfolds (ask-none, unfoldProjInst?).
\ Machine: an activation is whnfCore (lf-whnf-core's), whnf (every part:
\ a projection's structure, a recursor's major premise, a class field's
\ structure, reduceNat?'s arguments; lf-meta-whnf's) or unfoldDefinition?
\ (lf-meta-unfold's).
\ Where Lean calls whnf on a part, the step keeps (term, aux, kind, the
\ activation, the transparency) on the heap stack wc-frames and goes on
\ with the part in a whnf activation; when the part is done the frame
\ resumes with it, its activation and transparency restored. No host
\ recursion (plan task 6.2.0 (b)); the transparency on entry is restored
\ on every exit.
\ A definition at the head (S2 merge B): a matcher reduces by
\ reduceMatcher? (below, at the matchers), an auxiliary definition
\ (casesOn, noConfusion) unfolds by deltaBetaDefinition, any other stays.
\ A recursor's major premise is cleaned up after its whnf: a natural
\ literal becomes constructors (toCtorIfLit), an offset s + k Nat.succ of
\ s + (k - 1) (cleanupNatOffsetMajor).
\ Never a guess: unsupported for what Lean decides with a fact or a step
\ not ported yet -- a matcher's value naming dite at reducible,
\ instances or implicit transparency (unfoldNestedDIte), a definition
\ not known to have a `_sunfold` or not (unfold.fs), a quotient's lift or ind, a
\ delayed-assigned metavariable at the head, a string literal or a
\ literal beyond a cell as a major premise, and, for a recursor: K-like
\ ones (toCtorWhenK infers the major premise's type), a stuck major
\ premise of a structure-like type (toCtorWhenStructure eta-expands it),
\ and a recursor of a mutual or nested block.
\ Let variables: Lean unfolds a let variable only when it is no "have"
\ (nondep) declaration; lf-fvar-let? is false for a have
\ (core/local-context.fs, lf-lctx-have, plan FE1g-1), which therefore
\ stays as it is, as Lean's whnfEasyCases leaves it.
\ Fuel: each step spends one; lf-whnf-fuel! sets the steps a call may
\ take (0: lf-whnf-default-fuel); none left is exhausted, never a term.
\ Each unfolding attempt (at least one per whnf, and one per part) also
\ spends one step of meta-config.fs's budget (none left: exhausted).
\ Outcomes: ok; invalid for a term or leaf that is not live, a loose
\ bound variable, a malformed let or an unknown constant whnf would
\ unfold; unsupported as above; full when a store or slab has no room;
\ exhausted. A failure gives -1 for the term.
\ lf-whnf-stuck ( term -- mvar true outcome | false outcome ), Lean's
\ getStuckMVar? for the same cases: the unassigned metavariable at the
\ head, a recursor's major premise or a projection's structure that is
\ one; none at once for a term with no metavariable and no let variable
\ whose value holds one or a free variable (nothing whnf reaches holds
\ one); unsupported where it would need whnf
\ or a definition's facts; full when the walk for let variables has no
\ room. It runs inside a whnf activation too (the smart path's stuck
\ match), where whnf of a part cannot run. lf-meta-stuck-mvar ( term --
\ mvar true outcome | false outcome ) is getStuckMVar? complete, for
\ callers outside whnf (defeq.fs's isDefEqOnFailure and trySynthPending):
\ every arm, the parts Lean reduces reduced by lf-meta-whnf (a
\ projection's structure, a recursor's or a quotient's major premise, a
\ class projection's instance), a class projection's explicit arguments
\ looked at in order after its instance; unsupported only for an
\ argument past the data's binder kinds that may reach a metavariable
\ and for a definition that may be an auxiliary parent projection;
\ whnf's failures pass on. lf-meta-whnf-r is whnfR (reducible),
\ lf-meta-whnf-d whnfD (default), each
\ at its transparency whatever the configured one, which it gives back;
\ lf-meta-whnf-at-least-d ( e -- e' outcome ) is withAtLeastTransparency
\ .default whnf (InferType.lean:229, FunInfo.lean:78): default below it,
\ all stays all, the configured one given back;
\ lf-meta-whnf-forall ( e -- e' outcome ) whnfForall (whnf's result when
\ it is a pi, else e); lf-meta-instantiate-forall ( e addr n -- e'
\ outcome ) instantiateForall (Basic.lean:2186): e's first n pis, each
\ made a pi by whnf when it is none, instantiated with the n terms at
\ addr; invalid when one is still no pi (Lean: too many parameters) or
\ n is negative.
\ Untrusted: only the kernel's check of a finished term decides anything.
\ State: the record wc (fuel, the activation, the projection mode,
\ lf-meta-unfold's answer, the transparency and flags on entry, the recursor or
\ matcher step's term, head, data and declaration, a matcher's sizes) and
\ the slabs wc-args, wc-margs, wc-levels, wc-hs (the open matchers'
\ alternative variables), wc-frames and ws-todo (lf-meta-stuck-mvar's
\ waiting terms; one call at a time per context: whnf never calls
\ it), in the checker context. Loads
\ in decimal whatever BASE is, then restores it.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ../lib/lib.fs
require ../lib/find.fs
require ../core/terms.fs
require ../core/local-context.fs
require ../core/constant-references.fs
require ../core/constant-term-boundary.fs
require ../core/let-terms.fs
require ../core/literals.fs
require ../core/nat-ops.fs
require ../core/string-literals.fs
require ../core/projections.fs
require ../core/mvar-leaves.fs
require ../core/annotations.fs
require ../core/input.fs
require ./mvars.fs
require ./instantiate.fs
require ./level-params.fs
require ./meta-config.fs
require ./meta-env.fs
require ./meta-spine.fs
require ./term-eqv.fs
require ./nat-offset.fs
require ./unfold.fs
require ./term-find.fs
require ./reduce-nat.fs

100000 constant lf-whnf-default-fuel
begin-structure /wc
  field: wc-limit    \ steps a call may take; 0: the default
  field: wc-fuel     \ steps left in this call
  field: wc-act      \ the running activation: wc-core-act, -full- or -unfold-
  field: wc-proj-i   \ true: projections' structures by whnfAtMostI
  field: wc-unfolded \ lf-meta-unfold's answer: whether its term unfolded
  field: wc-mode0    \ the transparency on entry
  field: wc-flags0   \ and the configuration's flags
  field: wc-e        \ the recursor step's term,
  field: wc-head     \ its head constant,
  field: wc-data     \ the recursor's inductive data
  field: wc-aux      \ a frame's third cell: the recursor's declaration,
                     \ or a class field's unfolded term
  field: wc-fault    \ the first declaration that could not be decoded:
                     \ its outcome (full, unsupported), else ok
  field: wc-mpre     \ a matcher's parameters, motive and discriminants
  field: wc-malts    \ and its alternatives
  field: wc-sm-out   \ the smart path's reduceMatcher?: wc-sm-fail .. -reduced
end-structure
/wc context-record: wc
1 cells context-slab: wc-args     \ the term's arguments, last first
1 cells context-slab: wc-margs    \ the major premise's arguments, last first
1 cells context-slab: wc-levels   \ the recursor's universe arguments
1 cells context-slab: wc-hs       \ open matchers' alternatives' variables
1 cells context-slab: ws-todo     \ lf-meta-stuck-mvar's waiting terms
begin-structure /wcf
  field: wcf-kind    \ wc-proj-kind, wc-rec-kind or unfold.fs's ask code
  field: wcf-term    \ the step's term
  field: wcf-aux     \ a recursor's declaration, a class field's unfolded term
  field: wcf-act     \ the activation the frame resumes
  field: wcf-mode    \ the transparency it resumes at
  field: wcf-flags   \ and the flags (lf-meta-at-matcher)
end-structure
/wcf context-slab: wc-frames      \ the frames, the newest last
0 constant wc-core-act   1 constant wc-full-act   2 constant wc-unfold-act
: lf-whnf-fuel! ( n -- ) wc wc-limit ! ;
: wc-start ( -- )
  wc-frames slab-clear wc-hs slab-clear
  wc wc-limit @ ?dup 0= if lf-whnf-default-fuel then wc wc-fuel !
  outcome-ok wc wc-fault ! ;
: wc-full? ( -- flag ) wc wc-act @ wc-full-act = ;

\ ---- Results of a step ( -- term flag outcome ): flag true goes on.
: wc-done ( term -- term false outcome ) false outcome-ok ;
: wc-fail ( outcome -- -1 false outcome ) -1 swap false swap ;
: wc-go ( term outcome -- term flag outcome )
  ok-then? if true outcome-ok else no-result-flag then ;
: wc-drop-fail ( x outcome -- -1 false outcome ) nip no-result-flag ;
: wc-2drop-fail ( x y outcome -- -1 false outcome ) nip nip no-result-flag ;

\ ---- Spines: the arguments of f a1 .. an in a slab, an first.
: wc-rebuild ( head -- term outcome ) wc-args lf-meta-apply-all ;

\ ---- Frames: a step that needs the whnf of a part keeps (term, aux,
\ kind, activation, transparency) on wc-frames and goes on with the part
\ in a whnf activation; when the part is done, the frame resumes with it
\ (wc-resume), as Lean's call of whnf returns.
0 constant wc-proj-kind   1 constant wc-rec-kind
lf-unfold-ask-none 1+ constant wc-match-kind
wc-match-kind 1+ constant wc-smart-kind   wc-smart-kind 1+ constant wc-smatch-kind
wc-smatch-kind 1+ constant wc-srec-kind
: wc-top ( -- frame ) wc-frames slab-last ;
: wc-keep ( frame -- )
  wc wc-act @ over wcf-act ! lf-defeq-mode over wcf-mode !
  lf-defeq-flags swap wcf-flags ! ;
\ One frame claimed whole, or none (full); the part's activation is whnf.
: wc-frame ( e aux kind -- outcome )
  1 wc-frames slab-claim nip dup ok? 0= if nip nip nip exit then drop
  wc-top tuck wcf-kind ! tuck wcf-aux ! tuck wcf-term ! wc-keep
  wc-full-act wc wc-act ! outcome-ok ;
: wc-restore ( frame -- )
  dup wcf-act @ wc wc-act ! dup wcf-mode @ lf-defeq-mode! wcf-flags @ lf-defeq-flags! ;
: wc-pop ( -- kind )
  wc-top dup wc-restore dup wcf-aux @ wc wc-aux ! dup wcf-term @ wc wc-e ! wcf-kind @
  wc-frames slab-drop ;
: wc-framed? ( -- flag ) wc-frames slab-count 0> ;

\ ---- Leaves: metavariables, let variables, lets.
: wc-delayed? ( mvar -- flag ) lf-mvar-delayed? ;
: wc-let-value ( fvar -- value true | false )   \ zetaDelta (WHNF.lean:404)
  dup lf-fvar-let? lf-meta-no-zeta-delta lf-meta-on? and
  if lf-fvar-value true else drop false then ;
: wc-zeta ( let -- term outcome )
  dup lf-let-well? if dup lf-let-body swap lf-let-value lf-meta-instantiate1
  else drop -1 outcome-invalid then ;
: wc-mvar ( e -- e' flag outcome )
  dup lf-mvar-live? 0= if outcome-invalid wc-drop-fail exit then
  dup lf-mvar-value if nip true outcome-ok else wc-done then ;
: wc-fvar ( e -- e' flag outcome )
  dup lf-fvar-live? 0= if outcome-invalid wc-drop-fail exit then
  dup wc-let-value if nip true outcome-ok else wc-done then ;

\ ---- Heads of applications ( e head -- e' flag outcome ).
: wc-mvar-head ( e head -- e' flag outcome )
  dup lf-mvar-live? 0= if outcome-invalid wc-2drop-fail exit then
  dup lf-mvar-value if nip nip wc-rebuild wc-go exit then
  wc-delayed? if outcome-unsupported wc-drop-fail else wc-done then ;
: wc-fvar-head ( e head -- e' flag outcome )
  dup lf-fvar-live? 0= if outcome-invalid wc-2drop-fail exit then
  wc-let-value if nip wc-rebuild wc-go else wc-done then ;
: wc-let-head ( e head -- e' flag outcome )
  nip wc-zeta ['] wc-rebuild ok-apply wc-go ;
\ zeta off (WHNF.lean:631-633) keeps a let or drops an unused binding,
\ which no caller's setting asks for yet: unsupported, never a guess.
: wc-zeta-on? ( -- flag ) lf-meta-no-zeta lf-meta-on? ;
: wc-unsupported ( e head -- e' flag outcome ) outcome-unsupported wc-2drop-fail ;
: wc-invalid ( e head -- e' flag outcome ) outcome-invalid wc-2drop-fail ;

\ ---- Constants: the input's declaration of the name (Lean's find?). A
\ declaration that could not be decoded is no unknown constant: wc-kind
\ keeps its outcome as the call's fault, which ends the call (wc-checked).
0 constant wc-no-kind   \ not a constant, or one no declaration has
: wc-const-kind ( const -- kind ) wc-no-kind lf-meta-kind-or wc wc-fault outcome-first! ;
: wc-kind ( term -- kind )
  dup lf-term-const? if wc-const-kind else drop wc-no-kind then ;
: wc-faulted ( -- outcome ) wc wc-fault @ ;

\ ---- Recursors (reduceRec). The step's term, head and inductive data
\ are kept in wc; the arguments in wc-args, the major premise's in
\ wc-margs.
: wc-irc ( k -- x ) wc wc-data @ swap lf-more-field ;
: wc-prefix ( -- n ) lf-irc-params wc-irc lf-irc-motives wc-irc + lf-irc-minors wc-irc + ;
: wc-major-at ( -- k ) wc-prefix lf-irc-indices wc-irc + ;
: wc-k? ( -- flag ) lf-irc-k wc-irc 0<> ;
\ One motive: neither mutual nor nested, so the major premise's type is
\ the block's one type.
: wc-single? ( -- flag ) lf-irc-motives wc-irc 1 = ;
: wc-term ( -- e ) wc wc-e @ ;
: wc-stay ( -- e false outcome ) wc-term wc-done ;
: wc-short? ( -- flag ) wc-args slab-count wc-major-at > 0= ;
: wc-major ( -- term ) wc-major-at wc-args lf-meta-arg ;

\ The rule of a constructor: its right side and fields, or none.
: wc-rule? ( name rule -- flag ) lf-irule-ctor = ;
: wc-rule ( name -- rule true | false )
  wc wc-data @ lf-irc-rules@ 0 ?do
    2dup i lf-irc-rule wc-rule? if i lf-irc-rule nip true unloop exit then
  loop 2drop false ;

\ A major premise's argument that whnf leaves as it is, and is a literal
\ only if it is one: Nat.succ of it is not folded differently.
: wc-unassigned? ( term -- flag )
  dup lf-mvar-live? if lf-mvar-value dup if nip then 0= else drop false then ;
: wc-plain-mvar? ( term -- flag )
  dup wc-unassigned? if wc-delayed? 0= else drop false then ;
: wc-plain-fvar? ( term -- flag )
  dup lf-fvar-live? if lf-fvar-let? 0= else drop false then ;
: wc-inert? ( term -- flag )
  dup wc-plain-fvar? over wc-plain-mvar? or over lf-term-binder? or swap lf-sort? or ;
\ Nat.succ applied to one argument that whnf might fold (reduceNat?).
: wc-succ? ( head -- flag )
  dup lf-term-const? if lf-const-name lf-nat-succ-name? wc-margs slab-count 1 = and
  else drop false then ;
: wc-foldable? ( head -- flag )
  wc-succ? 0= if false exit then
  0 wc-margs lf-meta-arg dup wc-inert? swap lf-lit-leaf? or 0= ;

\ The universe arguments of the recursor's constant, as levels, and its
\ declaration's parameters (wc-aux: the recursor's d, from wc-iota).
: wc-levels-at ( -- addr ) 0 wc-levels slab-at ;
: wc-rec-params ( -- names n ) wc wc-aux @ lf-menv-params ;
: wc-levels-ok? ( -- flag ) wc wc-aux @ wc wc-head @ lf-meta-arity? ;
: wc-rhs-levels ( rhs -- rhs' outcome )
  wc wc-head @ wc-levels lf-meta-levels-fill dup ok? 0= if nip no-result exit then drop
  wc-rec-params >r wc-levels-at r> lf-meta-instantiate-level-params ;

\ rhs applied to the prefix, the constructor's fields (the last nfields
\ of its arguments, all when it has fewer) and the rest.
: wc-fields ( rhs nfields -- rhs' outcome )
  wc-margs slab-count tuck swap - 0 max tuck - swap wc-margs lf-meta-apply-from ;
: wc-rest ( rhs -- rhs' outcome )
  wc-major-at 1+ dup wc-args slab-since swap wc-args lf-meta-apply-from ;
: wc-prefixed ( rhs -- rhs' outcome ) wc-prefix 0 wc-args lf-meta-apply-from ;
: wc-fire ( rule -- term outcome )
  dup lf-irule-nfields swap lf-irule-rhs wc-rhs-levels
  ok-then? 0= if nip no-result exit then
  wc-prefixed ok-then? 0= if nip no-result exit then
  swap wc-fields ['] wc-rest ok-apply ;
: wc-ctor-major ( mhead -- e' flag outcome )
  lf-const-name wc-rule 0= if wc-stay exit then
  wc-levels-ok? 0= if drop wc-stay exit then wc-fire wc-go ;

\ The block's one type (toCtorWhenStructure): when it is structure-like,
\ a major premise that is not a constructor applied to exactly its
\ parameters and fields is eta-expanded with its inferred type. Its data,
\ or 0 and unsupported when no declaration has its name; a declaration
\ that could not be decoded passes its outcome on (full as full).
: wc-induct-data ( -- data outcome )
  wc wc-data @ lf-irc-all@ drop @ lf-menv-find
  ok-then? if lf-menv-data outcome-ok exit then
  dup outcome-invalid = if drop outcome-unsupported then 0 swap ;
\ Lean's isStructureLike: an inductive type of one constructor, no indices,
\ not recursive (also defeq.fs's eta for structures).
: lf-structure-like? ( data -- flag )
  dup lf-ity-indices lf-more-field 0= over lf-ity-ctors@ nip 1 = and
  swap lf-ity-flags lf-more-field lf-ity-rec-bit and 0= and ;
: wc-ctor? ( mhead -- flag ) wc-kind lf-kind-constructor = ;
\ A constructor's parameters and fields (meta-env.fs's
\ lf-menv-ctor-arity). Called only after wc-ctor? found mhead's
\ declaration, a constructor, so neither lookup can fail (the outcomes
\ dropped here and in wc-ctor-params are ok).
: wc-ctor-arity ( mhead -- n ) lf-meta-const-decl drop lf-menv-ctor-arity drop ;
: wc-exact? ( mhead -- flag )
  dup wc-ctor? if wc-ctor-arity wc-margs slab-count = else drop false then ;
: wc-eta? ( mhead data -- flag ) lf-structure-like? if wc-exact? 0= else drop false then ;
\ Heads whose application whnf leaves as it is and no rule matches
\ (getStuckMVar? below asks them).
: wc-head-inert? ( mhead -- flag )
  dup wc-plain-fvar? over wc-plain-mvar? or swap lf-sort? or ;
: wc-leaf-inert? ( mhead -- flag )
  wc-margs slab-count 0= if lf-term-binder? else drop false then ;
: wc-const-inert? ( mhead -- flag )
  wc-kind lf-kind-inductive lf-kind-axiom lf-kind-theorem one-of3? ;
: wc-inert-major? ( mhead -- flag )
  dup wc-head-inert? over wc-leaf-inert? or swap wc-const-inert? or ;
\ The major premise's whnf, cleaned up: a constructor fires its rule,
\ any other head leaves the recursor.
: wc-major-head ( mhead -- e' flag outcome )
  wc-induct-data ok-then? 0= if nip no-result-flag exit then
  over swap wc-eta? if drop outcome-unsupported no-result-flag exit then
  dup wc-ctor? if wc-ctor-major else drop wc-stay then ;
\ isWFRec: Acc.rec and WellFounded.rec reduce their major premise at
\ transparency all when it is default.
: wc-wf-bump ( -- )
  wc wc-head @ lf-const-name lf-menv-wf-rec? lf-defeq-mode lf-tr-default = and
  if lf-tr-all lf-defeq-mode! then ;
\ The major premise's frame: its whnf first, then wc-rec-frame resumes.
: wc-major-frame ( -- e' outcome ) wc-major wc-term wc wc-aux @ wc-rec-kind wc-frame ;
: wc-reduce-rec ( -- e' flag outcome )
  wc-short? if wc-stay exit then
  wc-k? wc-single? 0= or if outcome-unsupported no-result-flag exit then
  wc-major-frame ok-then? 0= if no-result-flag exit then
  wc-wf-bump true outcome-ok ;
: wc-iota ( e head d -- e' flag outcome )
  dup wc wc-aux ! lf-menv-data wc wc-data ! wc wc-head ! wc wc-e !
  wc-reduce-rec ;
\ Resumed with the major premise's whnf r: the step's state again, then
\ r's head decides.
: wc-rec-frame ( -- outcome )
  wc wc-aux @ lf-menv-data wc wc-data !
  wc-term wc-args lf-meta-spine ok-then? if wc wc-head ! outcome-ok then ;
\ reduceRec's clean-up (WHNF.lean:247-248): toCtorIfLit, then
\ cleanupNatOffsetMajor (front/nat-offset.fs); a string literal, which
\ toCtorIfLit reduces through String.ofList, answers unsupported (S5).
: wc-clean ( r -- r' outcome )
  dup lf-str-leaf? if drop outcome-unsupported no-result exit then
  lf-meta-ctor-if-lit ['] lf-meta-cleanup-offset ok-apply ;
: wc-rec-resume ( r -- e' flag outcome )
  wc-rec-frame dup ok? 0= if wc-drop-fail exit then drop
  wc-clean ok-then? 0= if no-result-flag exit then
  wc-margs lf-meta-spine ok-then? if wc-major-head else no-result-flag then ;

\ ---- Projections (projectCore?): the structure's whnf r, a constructor
\ applied to more than its parameters and the field's index, gives that
\ argument; any other r leaves the projection; a literal, which
\ toCtorIfLit turns into constructors, answers unsupported.
\ whnfAtMostI (proj := yesWithDeltaI): all, default and implicit become
\ instances.
: wc-at-most-i ( mode -- mode' )
  dup lf-tr-all lf-tr-default lf-tr-implicit one-of3? if drop lf-tr-instances then ;
: wc-lower ( -- ) lf-defeq-mode wc-at-most-i lf-defeq-mode! ;
: wc-proj-at ( p -- k ) lf-proj-leaf lf-proj-idx ;
\ Only after wc-ctor? (wc-project), as wc-ctor-arity.
: wc-ctor-params ( ctor -- n ) lf-meta-const-decl drop lf-menv-ctor-params drop ;
: wc-field ( rhead p -- x true | false )
  wc-proj-at swap wc-ctor-params + dup wc-margs slab-count <
  if wc-margs lf-meta-arg true else drop false then ;
: wc-project ( rhead p -- x true | false )
  over wc-ctor? if wc-field else 2drop false then ;
: wc-proj-frame ( -- p outcome ) wc-term wc-args lf-meta-spine ;
: wc-proj-resume ( r -- e' flag outcome )
  wc-margs lf-meta-spine ok-then? 0= if no-result-flag exit then
  dup lf-lit-leaf? if drop outcome-unsupported no-result-flag exit then
  wc-proj-frame ok-then? 0= if wc-drop-fail exit then
  wc-project if wc-rebuild wc-go else wc-stay then ;
\ The proj setting (WHNF.lean:677-682): no leaves the projection, yes
\ reduces the structure by whnfCore, yesWithDelta by whnf,
\ yesWithDeltaI by whnfAtMostI (and lf-whnf-core-at-defeq always).
: wc-proj-setting ( -- kind ) wc wc-proj-i @ if lf-proj-delta-i else lf-meta-proj then ;
: wc-part-act ( kind -- )
  dup lf-proj-yes = if wc-core-act wc wc-act ! then lf-proj-delta-i = if wc-lower then ;
: wc-proj-part ( e head -- e' flag outcome )
  lf-proj-struct swap 0 wc-proj-kind wc-frame ok-then? 0= if no-result-flag exit then
  wc-proj-setting wc-part-act true outcome-ok ;
: wc-proj-head ( e head -- e' flag outcome )
  wc-proj-setting lf-proj-no = if drop wc-done else wc-proj-part then ;

: wc-recursor? ( d -- flag ) lf-menv-kind lf-kind-recursor = ;
\ ---- Matchers (reduceMatcher?, WHNF.lean:509; plan S2 merge B): the
\ matcher's value at the head's universe arguments, its first prefix
\ (parameters, motive, discriminants) lambdas taking the application's
\ arguments and its next alts lambdas opened with new free variables hs
\ (forallBoundedTelescope of inferType: a lambda's application has its
\ binders' domains); the body's whnf (whnfMatcher, a part) whose head is
\ hs[i] gives the i-th alternative applied to its arguments and to the
\ arguments after the alternatives, with head beta, and whnfCore goes on;
\ any other head leaves e (stuck), as do fewer arguments than prefix and
\ alts (partialApp). A value with fewer lambdas answers unsupported. At
\ reducible, instances and implicit transparency the part runs with
\ meta-config.fs's lf-meta-at-matcher (whnfMatcher's
\ withCanUnfoldAtMatcherPred: meta-env.fs's canUnfoldAtMatcher), kept
\ in its frame and given back when it resumes; Lean also unfolds every
\ dite in the value there (unfoldNestedDIte): a value naming dite
\ answers unsupported (not ported yet: plan S3, literal patterns), one
\ without is its own unfoldNestedDIte.
: wc-defn-fail ( e head d outcome -- -1 false outcome ) nip nip nip no-result-flag ;
: wc-minfo! ( d -- outcome )
  lf-menv-matcher-sizes 0= if outcome-unsupported exit then
  wc wc-malts ! wc wc-mpre ! outcome-ok ;
: wc-partial? ( -- flag ) wc-args slab-count wc wc-mpre @ wc wc-malts @ + < ;
\ all, default and none: whnfMatcher's plain whnf (a bit per mode).
1 lf-tr-all lshift 1 lf-tr-default lshift or
1 lf-tr-none lshift or constant wc-plain-modes
: wc-plain-mode? ( -- flag ) 1 lf-defeq-mode lshift wc-plain-modes and 0<> ;
\ whnfMatcher's predicate for the part just framed (wc-frame keeps the
\ flags it gives back).
: wc-at-matcher ( -- )
  wc-plain-mode? 0= if lf-defeq-flags lf-meta-at-matcher or lf-defeq-flags! then ;
: wc-dite? ( leaf -- flag )
  dup lf-term-const? if lf-const-name lf-menv-dite? else drop false then ;
: wc-nested-dite ( value -- value outcome )
  wc-plain-mode? if outcome-ok exit then
  dup ['] wc-dite? lf-term-holds? ok-then? 0= if nip no-result exit then
  if drop -1 outcome-unsupported else outcome-ok then ;
: wc-take ( v i -- v' outcome )
  over lf-term-lam? 0= if 2drop outcome-unsupported no-result exit then
  wc-args lf-meta-arg swap lf-term-second@ swap lf-meta-instantiate1 ;
: wc-take-at ( v k y -- v' outcome ) + wc-take ;
: wc-new-h ( lam -- lam x outcome )
  dup lf-term-first@ lf-lctx-local ok-then? 0= if no-result exit then
  dup wc-hs slab-push ;
: wc-open-h ( v k y -- v' outcome )
  2drop dup lf-term-lam? 0= if drop outcome-unsupported no-result exit then
  wc-new-h ok-then? 0= if nip no-result exit then lf-meta-open ;
: wc-match-body ( value -- part outcome )
  wc wc-mpre @ 0 ['] wc-take-at ok-fold ok-then? 0= if no-result exit then
  wc wc-malts @ 0 ['] wc-open-h ok-fold ;
: wc-match-value ( -- value outcome )
  wc wc-aux @ wc wc-head @ lf-unfold-value
  ['] wc-nested-dite ok-apply ;
: wc-match-keep ( e head d kind -- kind )
  swap wc wc-aux ! swap wc wc-head ! swap wc wc-e ! ;
: wc-match-part ( e head d kind -- e' flag outcome )
  wc-match-keep wc-match-value ok-then? 0= if wc-drop-fail exit then
  wc-match-body ok-then? 0= if wc-drop-fail exit then
  swap wc-term wc wc-aux @ rot wc-frame wc-at-matcher wc-go ;
: wc-matcher ( e head d -- e' flag outcome )
  dup wc-minfo! dup ok? 0= if wc-defn-fail exit then drop
  wc-partial? if 2drop wc-done else wc-match-kind wc-match-part then ;
\ Resumed with the body's whnf r: hs[i] at r's head, or none.
: wc-h@ ( i -- x ) wc-hs slab-count wc wc-malts @ - + wc-hs slab-at @ ;
: wc-h-is? ( head i -- head flag ) wc-h@ over = ;
: wc-alt-of ( head -- i true | false ) wc wc-malts @ ['] wc-h-is? find-index ;
: wc-hs-drop ( -- ) wc wc-malts @ negate wc-hs slab-commit ;
: wc-alt-apply ( i -- e' outcome )
  wc wc-mpre @ + wc-args lf-meta-arg wc-margs lf-meta-apply-all
  ok-then? 0= if no-result exit then
  wc wc-mpre @ wc wc-malts @ + dup wc-args slab-since swap wc-args lf-meta-apply-from
  ['] lf-meta-head-beta ok-apply ;
: wc-match-frame ( -- outcome )
  wc wc-aux @ wc-minfo! dup ok? 0= if exit then drop
  wc-term wc-args lf-meta-spine ok-then? if drop outcome-ok then ;
: wc-match-resume ( r -- e' flag outcome )
  wc-match-frame dup ok? 0= if wc-drop-fail exit then drop
  wc-margs lf-meta-spine ok-then? 0= if wc-fail exit then
  wc-alt-of wc-hs-drop if wc-alt-apply wc-go else wc-stay then ;

\ A definition at the head (whnfCore, WHNF.lean:659-675): a matcher
\ reduces (reduceMatcher?, above); an auxiliary
\ definition (isAuxDef: an auxiliary recursor or a noConfusion) unfolds
\ by deltaBetaDefinition (its value, front/unfold.fs, applied to the
\ arguments with head beta: betaRev), and stays when its universe
\ arguments are not as many as its parameters; any other stays.
: wc-aux-def ( e head d -- e' flag outcome )
  2dup swap lf-meta-arity? 0= if 2drop wc-done exit then
  swap lf-unfold-value ok-then? 0= if wc-drop-fail exit then
  nip wc-rebuild ['] lf-meta-head-beta ok-apply wc-go ;
: wc-defn-head ( e head d -- e' flag outcome )
  dup lf-menv-matcher? ok-then? 0= if wc-defn-fail exit then if wc-matcher exit then
  dup lf-menv-aux-def? ok-then? 0= if wc-defn-fail exit then
  if wc-aux-def else 2drop wc-done then ;
\ iota off (WHNF.lean:651): a constant head stays.
: wc-decl-head ( e head d -- e' flag outcome )
  lf-meta-no-iota lf-meta-flag? if 2drop wc-done exit then
  dup lf-menv-kind dup lf-kind-definition = if drop wc-defn-head exit then
  lf-kind-quotient = if drop wc-unsupported exit then
  dup wc-recursor? if wc-iota else 2drop wc-done then ;
\ A constant no declaration has stays; one that could not be decoded fails.
: wc-const-head ( e head -- e' flag outcome )
  dup lf-meta-const-known ok-then? 0= if nip nip no-result-flag exit then
  if wc-decl-head else drop wc-done then ;

\ ---- One step of whnfCore. An annotation (a smart-unfolding marker,
\ core/annotations.fs) is looked through, at the term or at the head of
\ an application (whnfEasyCases' mdata case).
: wc-annot-head ( e head -- e' flag outcome ) nip lf-annot-strip wc-rebuild wc-go ;
: wc-annot ( e -- e' flag outcome ) lf-annot-strip true outcome-ok ;
: wc-head-tag ( e head tag -- e' flag outcome )
  case lf-tag-mvar of wc-mvar-head endof  lf-tag-fvar of wc-fvar-head endof
    lf-tag-constant of wc-const-head endof  lf-tag-projection of wc-proj-head endof
    lf-tag-annotation of wc-annot-head endof
    lf-tag-bvar of wc-invalid endof  >r drop wc-done r> endcase ;
\ beta off (WHNF.lean:639-649): Lean still takes a lambda a step made at
\ the head, which this loop does not tell apart: unsupported.
: wc-beta ( e head -- e' flag outcome )
  lf-meta-no-beta lf-meta-flag? if outcome-unsupported wc-2drop-fail exit then
  drop lf-meta-head-beta wc-go ;
: wc-let-at-head ( e head -- e' flag outcome )
  wc-zeta-on? if wc-let-head else outcome-unsupported wc-2drop-fail then ;
: wc-head-step ( e head -- e' flag outcome )
  dup lf-term-lam? if wc-beta exit then
  dup lf-let? if wc-let-at-head else dup lf-term-tag@ wc-head-tag then ;
: wc-app ( e -- e' flag outcome )
  dup wc-args lf-meta-spine ok-then? if wc-head-step else wc-drop-fail then ;
: wc-leaf-step ( e tag -- e' flag outcome )
  case lf-tag-mvar of wc-mvar endof  lf-tag-fvar of wc-fvar endof
    lf-tag-projection of dup wc-proj-head endof  lf-tag-annotation of wc-annot endof
    lf-tag-bvar of outcome-invalid wc-drop-fail endof  >r wc-done r> endcase ;
: wc-let-step ( let -- e' flag outcome )
  wc-zeta-on? if wc-zeta wc-go else outcome-unsupported wc-drop-fail then ;
: wc-core-step ( e -- e' flag outcome )
  dup lf-let? if wc-let-step exit then
  dup lf-meta-app? if wc-app else dup lf-term-tag@ wc-leaf-step then ;

\ ---- Delta: whnf's step once whnfCore ends (reduceNat?, then
\ unfoldDefinition?), and lf-meta-unfold's one step. An unfolding goes on
\ in a whnf activation and ends lf-meta-unfold's (wc-unfolded); a class
\ field's structure goes on as a part at instances transparency.
: wc-advance ( e' -- e' flag outcome )
  wc-full? if true else true wc wc-unfolded ! false then outcome-ok ;
: wc-field-of ( -- s ) wc-top wcf-aux @ lf-meta-head lf-proj-struct ;
: wc-ask ( e e' code -- s flag outcome )
  wc-frame dup ok? 0= if no-result-flag exit then drop
  lf-tr-instances lf-defeq-mode! wc-field-of true outcome-ok ;
\ ---- getStuckMVar?: the unassigned metavariable at the head, or one
\ that is a recursor's major premise (isRecStuck?: none for a K-like
\ recursor); a definition's application without metavariables has none
\ (its data word is known), one with them needs its projection facts.
: ws-plain ( e -- mvar true outcome | false outcome )
  dup wc-plain-mvar? if true outcome-ok else drop false outcome-unsupported then ;
: ws-mvar ( mvar -- mvar true outcome | false outcome )
  dup lf-mvar-live? 0= if drop false outcome-invalid exit then ws-plain ;
: ws-none? ( flag -- false outcome )
  false swap if outcome-ok else outcome-unsupported then ;
: ws-major-head ( mhead -- mvar true outcome | false outcome )
  dup wc-plain-mvar? if true outcome-ok exit then
  dup wc-foldable? if drop false outcome-unsupported exit then
  dup wc-ctor? swap wc-inert-major? or ws-none? ;
: ws-major ( -- mvar true outcome | false outcome )
  wc-k? wc-short? or if false outcome-ok exit then
  wc-major wc-margs lf-meta-spine ok-then? if ws-major-head else false swap then ;
: ws-rec ( head d -- mvar true outcome | false outcome )
  lf-menv-data wc wc-data ! drop ws-major ;
\ A binary node's data word is known only when no metavariable is in it
\ (core/terms.fs): Lean's hasExprMVar is false.
\ With metavariables, Lean looks for a projection function's facts
\ (getProjectionFnInfo?, WHNF.lean:345-370; branch s2-tactics, from the
\ data's projection records): one not from a class has none; a class's is
\ its instance argument's (the one after its parameters) after whnf: its
\ own when it is a plain metavariable, not supported yet when it holds one
\ otherwise; when it holds none, Lean goes on to the explicit arguments
\ (issue 1408; their binders as the data's kinds give them): the first
\ with a metavariable is stuck on it when it is a plain one, else not
\ supported yet unless one level of Lean's recursion answers none, as is
\ one past the kinds the data has (Lean's getFunInfo reduces the type).
\ Lean's auxiliary parent projections (diamonds,
\ getAuxParentProjectionInfo?) are not in the data: a definition named
\ S.toP answers unsupported.
: ws-to-name? ( d -- flag )
  lf-menv-name dup lf-name-tag@ lf-name-tag-str <> if drop false exit then
  lf-name-text 2 min s" to" compare 0= ;
\ An explicit argument holding a metavariable below its head, one level of
\ Lean's recursion: none when its head is a constant Lean answers none for
\ (no recursor, quotient, class projection function or S.toP) or no
\ metavariable, projection or constant; else not supported yet.
: ws-inner-decl? ( d -- flag )
  dup wc-recursor? over lf-menv-kind lf-kind-quotient = or if drop false exit then
  dup lf-menv-proj-class? ok-then? 0= if 2drop false exit then
  if drop false else ws-to-name? 0= then ;
: ws-inner-none? ( e -- flag )
  lf-meta-head-args drop dup lf-term-const? if
    lf-meta-const-decl ok-then? if ws-inner-decl? else drop false then exit then
  lf-term-tag@ dup lf-tag-mvar <> swap lf-tag-projection <> and ;
: ws-skip? ( e -- flag ) dup wc-plain-mvar? if drop false else ws-inner-none? then ;
: ws-arg@ ( i -- e ) wc-args lf-meta-arg ;
: ws-seen? ( d i -- flag )
  dup ws-arg@ lf-meta-mvar-free? if 2drop true exit then
  tuck lf-menv-kind@ 0= if drop false exit then
  lf-binder-default <> if drop true else ws-arg@ ws-skip? then ;
: ws-found ( d i -- mvar true outcome | false outcome )
  tuck lf-menv-kind@ if drop ws-arg@ ws-plain else drop false outcome-unsupported then ;
: ws-later ( d -- mvar true outcome | false outcome )
  0 begin dup wc-args slab-count < while 2dup ws-seen? while 1+ repeat ws-found
  else 2drop false outcome-ok then ;
: ws-struct ( d n -- mvar true outcome | false outcome )
  ws-arg@ dup lf-meta-mvar-free? if drop ws-later else nip ws-plain then ;
\ The major at numParams; no record (which ws-class's answer rules out)
\ is -1, past every count (u<): unsupported as a short spine.
: ws-proj-fn ( d -- mvar true outcome | false outcome )
  dup lf-menv-proj-params 0= if -1 then
  dup wc-args slab-count u< 0= if 2drop false outcome-unsupported exit then ws-struct ;
: ws-class ( d -- mvar true outcome | false outcome )
  dup lf-menv-proj-class? ok-then? 0= if nip false swap exit then
  if ws-proj-fn else drop false outcome-ok then ;
: ws-defn ( e d -- mvar true outcome | false outcome )
  swap lf-meta-mvar-free? if drop false outcome-ok exit then
  dup lf-menv-proj-fn? ok-then? 0= if nip false swap exit then
  if ws-class else ws-to-name? 0= ws-none? then ;
: ws-kind ( e d -- mvar true outcome | false outcome )
  dup lf-menv-kind dup lf-kind-quotient = if drop 2drop false outcome-unsupported exit
    then
  lf-kind-definition = if ws-defn else 2drop false outcome-ok then ;
: ws-unknown ( e head outcome -- false outcome ) nip nip false swap ;
: ws-const ( e head -- mvar true outcome | false outcome )
  dup lf-meta-const-known ok-then? 0= if ws-unknown exit then
  0= if outcome-ok ws-unknown exit then
  dup wc-recursor? if rot drop ws-rec else nip ws-kind then ;
\ A projection (Lean: getStuckMVar? of its structure's whnf): a structure
\ whose head is a plain metavariable is stuck on it, as whnf leaves it;
\ any other would need whnf first.
: ws-proj ( proj -- mvar true outcome | false outcome )
  lf-proj-struct wc-margs lf-meta-spine ok-then? 0= if false swap exit then ws-plain ;
: ws-app ( e -- mvar true outcome | false outcome )
  dup wc-args lf-meta-spine ok-then? 0= if nip false swap exit then
  dup lf-term-tag@ case
    lf-tag-mvar of nip ws-mvar endof  lf-tag-constant of ws-const endof
    lf-tag-projection of nip ws-proj endof  >r 2drop false outcome-ok r> endcase ;
\ A fault (wc-kind's, the first failure) replaces the answer.
: ws-checked ( mvar true outcome | false outcome -- mvar true outcome | false outcome )
  wc-faulted dup ok? if drop exit then nip swap if nip then false swap ;
: ws-run ( term -- mvar true outcome | false outcome )
  dup lf-term-tag@ case lf-tag-mvar of ws-mvar endof  lf-tag-app of ws-app endof
    lf-tag-projection of ws-proj endof  >r drop true ws-none? r> endcase ;
\ A term that reaches no metavariable has none stuck: every branch of
\ Lean's getStuckMVar? answers a metavariable of e or of whnf of a part of
\ e, and whnf of such a term makes none (definitions' values hold none), as
\ its definition branch's `unless e.hasExprMVar` says. Such a term holds no
\ metavariable and no let variable whose value may reach one: Lean's whnf
\ unfolds a let variable to its value (zetaDelta, Meta/Basic.lean:196,
\ WHNF.lean:400; a have keeps its value hidden). A value with a
\ metavariable or a free variable (another let, perhaps) may; such a term
\ takes the walk below.
: ws-let? ( leaf -- flag )
  dup lf-meta-fvar? 0= if drop false exit then
  dup lf-fvar-let? if lf-fvar-value lf-meta-open? else drop false then ;
: ws-reaches-none? ( term -- flag outcome )
  dup lf-meta-mvar-free? 0= if drop false outcome-ok exit then
  dup lf-meta-has-fvar? 0= if drop true outcome-ok exit then
  ['] ws-let? lf-term-holds? swap 0= swap ;
: lf-whnf-stuck ( term -- mvar true outcome | false outcome )
  dup lf-term-root? 0= if drop false outcome-invalid exit then
  dup ws-reaches-none? ok-then? 0= if nip false swap exit then
  if drop false outcome-ok exit then
  outcome-ok wc wc-fault ! ws-run ws-checked ;

\ ---- The smart path of unfoldDefinition? (WHNF.lean:851-905, plan S2
\ merge B). e1 (unfold.fs, lf-unfold-ask-smart) is smartUnfoldingReduce?'d
\ when its head is a sunfoldMatch annotation of a matcher's application
\ m: a smart frame keeps (e, e1) and reduceMatcher? of m runs (wc-smatch,
\ its part the matcher's body as in whnfCore); a result whose top is a
\ sunfoldMatchAlt annotation gives that annotation's term applied to e1's
\ arguments; a stuck m gives none, unless getStuckMVar? finds a
\ metavariable (synthPending might unstick it: unsupported); a head that
\ is no matcher's full application gives none. Then e's recursion
\ argument (rec_arg, getStructuralRecArgPos?), when it has one, must be a
\ constructor's application after whnf (whnfMatcher, a part;
\ isConstructorApp with toCtorIfLit), else none. Not ported yet,
\ unsupported: a marker elsewhere in e1 (go's walk under lambdas, lets and
\ arguments) and a reduced result without an alternative marker at its
\ top. At reducible, instances and implicit transparency the parts run
\ with lf-meta-at-matcher, as the matchers above.
0 constant wc-sm-fail   1 constant wc-sm-stuck   2 constant wc-sm-reduced
: wc-sm! ( state -- ) wc wc-sm-out ! ;
: wc-sm-none ( m -- m false outcome ) wc-sm-fail wc-sm! wc-done ;
: wc-smatch-sizes ( m head d -- e' flag outcome )
  dup wc-minfo! dup ok? 0= if wc-defn-fail exit then drop
  wc-partial? if 2drop wc-sm-none else wc-smatch-kind wc-match-part then ;
: wc-smatch-decl ( m head d -- e' flag outcome )
  dup lf-menv-matcher? ok-then? 0= if wc-defn-fail exit then
  if wc-smatch-sizes else 2drop wc-sm-none then ;
: wc-smatch-head ( m head -- e' flag outcome )
  dup lf-term-const? 0= if drop wc-sm-none exit then
  dup lf-meta-const-known ok-then? 0= if wc-2drop-fail exit then
  if wc-smatch-decl else drop wc-sm-none then ;
: wc-smatch ( m -- e' flag outcome )
  dup wc-args lf-meta-spine ok-then? if wc-smatch-head else wc-drop-fail then ;
: wc-smart-m ( e1 -- m true | false ) lf-meta-head lf-annot-match lf-annot-keyed? ;
\ A marker in one of e1's arguments (Lean's go walks them): not ported,
\ unsupported (review s2-finish M3).
: wc-arg-marked? ( app -- flag outcome ) lf-term-second@ ['] lf-annot? lf-term-holds? ;
: lf-whnf-args-marked? ( e1 -- flag outcome )
  begin dup lf-meta-app? while
    dup wc-arg-marked? ok-then? 0= if nip false swap exit then
    if drop true outcome-ok exit then lf-term-first@
  repeat drop false outcome-ok ;
: wc-smart-ok ( e1 -- e1 outcome )
  dup lf-whnf-args-marked? ok-then? 0= if exit then
  if outcome-unsupported else outcome-ok then ;
: wc-smart ( e e1 -- e' flag outcome )
  dup wc-smart-m 0= if drop outcome-unsupported wc-drop-fail exit then drop
  wc-smart-ok dup ok? 0= if wc-2drop-fail exit then drop
  tuck wc-smart-kind wc-frame dup ok? 0= if wc-drop-fail exit then drop
  wc-smart-m drop wc-smatch ;
\ Resumed: reduceMatcher?'s answer (the frame of m) for the smart frame;
\ its alternative i applied, the match reduced, or none, stuck.
: wc-sm-apply ( r i -- e' flag outcome )
  nip wc-alt-apply ok-then? 0= if no-result-flag exit then
  wc-sm-reduced wc-sm! wc-done ;
: wc-smatch-resume ( r -- e' flag outcome )
  wc-match-frame dup ok? 0= if wc-drop-fail exit then drop
  dup wc-margs lf-meta-spine ok-then? 0= if wc-drop-fail exit then
  wc-alt-of wc-hs-drop if wc-sm-apply exit then
  wc-sm-stuck wc-sm! wc-done ;
\ The smart frame resumed (wc-term e, wc-aux e1): none leaves e.
: wc-sfail ( -- e flag outcome ) wc-term wc-done ;
: wc-sstuck ( r -- e' flag outcome )
  lf-whnf-stuck ok-then? 0= if no-result-flag exit then
  if drop outcome-unsupported no-result-flag else wc-sfail then ;
: wc-s-extra ( c -- r outcome )
  wc wc-aux @ wc-args lf-meta-spine ok-then? 0= if nip no-result exit then drop
  wc-args lf-meta-apply-all ;
: wc-rec-pos ( -- k true | false )
  wc-term lf-meta-head lf-meta-const-decl
  ok-then? if lf-menv-rec-arg else drop false then ;
: wc-srec-arg ( r k -- e' flag outcome )
  wc-term wc-args lf-meta-spine ok-then? 0= if nip wc-drop-fail exit then drop
  dup wc-args slab-count u< 0= if 2drop wc-sfail exit then
  wc-args lf-meta-arg swap wc-term swap wc-srec-kind wc-frame wc-at-matcher wc-go ;
: wc-srec ( r -- e' flag outcome ) wc-rec-pos if wc-srec-arg else wc-advance then ;
: wc-sreduced ( t -- e' flag outcome )
  lf-annot-match-alt lf-annot-keyed? 0= if outcome-unsupported no-result-flag exit then
  wc-s-extra ok-then? if wc-srec else no-result-flag then ;
: wc-smart-resume ( t -- e' flag outcome )
  wc wc-sm-out @ dup wc-sm-reduced = if drop wc-sreduced exit then
  wc-sm-stuck = if wc-sstuck else drop wc-sfail then ;
\ The recursion argument's whnf a: e1's reduct (wc-aux) when a is a
\ constructor's application, else none.
: wc-ctor-app? ( a -- flag outcome )
  lf-meta-ctor-if-lit ok-then? 0= if false swap exit then
  wc-margs lf-meta-spine ok-then? 0= if false swap exit then wc-exact? outcome-ok ;
: wc-srec-resume ( a -- e' flag outcome )
  wc-ctor-app? ok-then? 0= if no-result-flag exit then
  if wc wc-aux @ wc-advance else wc-sfail then ;

: wc-unfold-code ( e e' code -- e'' flag outcome )
  dup lf-unfold-none = if 2drop wc-done exit then
  dup lf-unfold-made = if drop nip wc-advance exit then
  dup lf-unfold-ask-smart = if drop wc-smart else wc-ask then ;
\ unfoldDefinition?'s step, one step of fuel spent first, the head's
\ unfoldability at transparency mode.
: wc-unfolded-by ( e e' code outcome -- e'' flag outcome )
  ok-then2? if wc-unfold-code else wc-drop-fail then ;
: wc-unfold-at ( e mode -- e' flag outcome ) over swap lf-unfold-step-at wc-unfolded-by ;
: wc-unfold-spent-at ( e mode -- e' flag outcome )
  lf-meta-spend? if wc-unfold-at else drop outcome-exhausted wc-drop-fail then ;
\ unfoldProjInstWhenInstances? alone (unfold.fs's lf-unfold-proj-inst),
\ one step of fuel spent first.
: wc-proj-inst-at ( e -- e' flag outcome ) dup lf-unfold-proj-inst wc-unfolded-by ;
: wc-proj-inst-spent ( e -- e' flag outcome )
  lf-meta-spend? if wc-proj-inst-at else outcome-exhausted wc-drop-fail then ;
: wc-unfold-spent ( e -- e' flag outcome ) lf-defeq-mode wc-unfold-spent-at ;
\ ---- reduceNat? (whnfImp, WHNF.lean:1068-1074; front/reduce-nat.fs):
\ when whnfCore leaves e an application reduceNat? matches, each argument
\ withNatValue's test lets through is put in whnf as a part (kind
\ wc-nat1-kind, then wc-nat2-kind with the first's literal its frame's
\ aux), and the literals fold: the result ends whnf (Lean reduces it no
\ further). An argument without a value leaves e to unfoldDefinition?, as
\ whnfImp's none does.
wc-srec-kind 1+ constant wc-nat1-kind   wc-nat1-kind 1+ constant wc-nat2-kind
\ The frame (e, x, kind) is kept first; an argument a that the test finds
\ no value for gives it back at once (wc-pop) and e unfolds.
: wc-nat-part ( a e x kind -- e' flag outcome )
  wc-frame ok-then? 0= if no-result-flag exit then
  lf-meta-nat-guard ok-then2? 0= if no-result-flag exit then
  if true outcome-ok else drop wc-pop drop wc-term wc-unfold-spent then ;
: wc-nat ( e a b i -- e' flag outcome ) 2drop swap 0 wc-nat1-kind wc-nat-part ;
: wc-folded ( e outcome -- e' flag outcome )
  ok-then? if wc-done else no-result-flag then ;
: wc-nat-none ( lit -- e' flag outcome ) drop wc-term wc-unfold-spent ;
: wc-nat-args ( -- a b i ) wc-term lf-meta-nat-op? drop ;
\ Resumed with the first argument's whnf w: Nat.succ folds; an operation
\ goes on with its second argument.
: wc-nat-second ( v1 b -- e' flag outcome ) swap wc-term swap wc-nat2-kind wc-nat-part ;
: wc-nat-succ ( v1 a b i -- e' flag outcome ) nip nip 0 swap lf-meta-nat-fold wc-folded ;
: wc-nat1-resume ( w -- e' flag outcome )
  lf-meta-nat-value? ok-then2? 0= if no-result-flag exit then 0= if wc-nat-none exit then
  wc-nat-args dup lf-meta-nat-succ = if wc-nat-succ exit then drop nip wc-nat-second ;
: wc-nat2-resume ( w -- e' flag outcome )
  lf-meta-nat-value? ok-then2? 0= if no-result-flag exit then 0= if wc-nat-none exit then
  wc wc-aux @ swap wc-nat-args nip nip lf-meta-nat-fold wc-folded ;
: wc-delta ( e -- e' flag outcome )
  wc-full? if dup lf-meta-nat-op? if wc-nat exit then then wc-unfold-spent ;
\ After a whnfCore step: when it ends, a whnf activation tries delta.
: wc-then-delta ( e flag outcome -- e' flag' outcome )
  dup ok? 0= if exit then drop dup if outcome-ok exit then
  drop wc-full? if wc-delta else false outcome-ok then ;
: wc-step ( e -- e' flag outcome ) wc-core-step wc-then-delta ;

\ ---- Resuming a frame with its part's whnf r. A class field: the field
\ applied to the unfolded term's arguments with head beta, else the
\ unfolded term (ask-keep) or nothing (ask-none).
: wc-field-arg ( r -- x flag outcome )
  wc-margs lf-meta-spine ok-then? 0= if no-result-flag exit then
  dup lf-lit-leaf? if drop outcome-unsupported no-result-flag exit then
  wc wc-aux @ lf-meta-head wc-project if true else -1 false then outcome-ok ;
: wc-field-apply ( x -- y outcome )
  wc wc-aux @ wc-args lf-meta-spine ok-then? 0= if nip no-result exit then drop
  wc-rebuild ['] lf-meta-head-beta ok-apply ;
: wc-field-none ( kind -- e' flag outcome )
  lf-unfold-ask-keep = if wc wc-aux @ wc-advance else wc-stay then ;
: wc-field-got ( kind x flag -- e' flag outcome )
  if nip wc-field-apply ok-then? if wc-advance else no-result-flag then
  else drop wc-field-none then ;
: wc-field-resume ( r kind -- e' flag outcome )
  swap wc-field-arg ok-then2? if wc-field-got else nip no-result-flag then ;
: wc-resume-proj ( r -- e' flag outcome ) wc-proj-resume wc-then-delta ;
: wc-resume-rec ( r -- e' flag outcome ) wc-rec-resume wc-then-delta ;
: wc-resume-keep ( r -- e' flag outcome ) lf-unfold-ask-keep wc-field-resume ;
: wc-resume-none ( r -- e' flag outcome ) lf-unfold-ask-none wc-field-resume ;
: wc-resume-match ( r -- e' flag outcome ) wc-match-resume wc-then-delta ;
\ The resumer of each frame kind, by kind (0 .. wc-nat2-kind; review
\ s3a-decide L4): a kind added without its entry stops the load.
align here
  ' wc-resume-proj , ' wc-resume-rec , ' wc-resume-keep , ' wc-resume-none ,
  ' wc-resume-match , ' wc-smart-resume , ' wc-smatch-resume , ' wc-srec-resume ,
  ' wc-nat1-resume , ' wc-nat2-resume ,
dup here swap - cell / wc-nat2-kind 1+ =
lf-unfold-ask-keep 2 = and lf-unfold-ask-none 3 = and
0= [if] .( whnf.fs: one resumer per frame kind, in their order) cr abort [then]
constant wc-resumers
: wc-resume ( r -- e' flag outcome ) wc-pop cells wc-resumers + @ execute ;

\ ---- The loop.
: wc-spend ( -- flag ) wc wc-fuel cell-spend? ;
: wc-next ( e flag -- e' flag' outcome )
  begin dup 0= wc-framed? and while drop wc-resume dup ok? 0= if exit then drop repeat
  outcome-ok ;
\ After a step, a fault (wc-kind's, the first failure) ends the call with
\ its outcome, whatever the step gave.
: wc-checked ( e flag outcome -- e' flag outcome )
  wc-faulted dup ok? if drop else nip nip nip wc-fail then ;
: wc-turn ( e -- e' flag outcome ) wc-step dup ok? if drop wc-next then wc-checked ;
: wc-loop ( e -- e' outcome )
  begin wc-spend 0= if drop -1 outcome-exhausted exit then
    wc-turn dup ok? 0= if nip exit then drop
  0= until outcome-ok ;
\ A call: the activation, the projection mode and the facts flag set, the
\ transparency on entry restored at the end.
: wc-enter ( act proj-i -- )
  wc wc-proj-i ! wc wc-act ! false wc wc-unfolded ! lf-defeq-mode wc wc-mode0 !
  lf-defeq-flags wc wc-flags0 ! wc-start ;
: wc-leave ( -- ) wc wc-mode0 @ lf-defeq-mode! wc wc-flags0 @ lf-defeq-flags! ;
: wc-run ( e act proj-i -- e' outcome )
  wc-enter dup lf-term-root? if wc-loop else drop -1 outcome-invalid then wc-leave ;
: lf-whnf-core ( term -- term' outcome ) wc-core-act false wc-run ;
: lf-whnf-core-at-defeq ( term -- term' outcome ) wc-core-act true wc-run ;

\ ---- whnf (lf-meta-whnf) and unfoldDefinition? (lf-meta-unfold).
: lf-meta-whnf ( e -- e' outcome ) wc-full-act false wc-run ;
\ A first step xt (the delta step, the matcher step), then any frame it
\ left resumed (the smart path's, when reduceMatcher? answers none at
\ once: e itself, plan 9.4.8l AB), as the loop resumes them; a failure
\ of either is the answer.
: wc-step-run ( e xt -- e' outcome )
  execute ok-then2? if wc-next ok-then2? else false then
  0= if no-result exit then if wc-loop else outcome-ok then ;
: wc-answer ( e' outcome -- e' flag outcome )
  dup ok? if wc wc-unfolded @ else false then swap ;
\ unfoldDefinition? with the head's unfoldability at transparency mode
\ (lf-tr-all: its ignoreTransparency, WHNF.lean:844), the rest at the
\ configured one.
: wc-unfold-run ( i*x e xt -- e' flag outcome )
  wc-unfold-act false wc-enter wc-step-run wc-leave wc-answer ;
: lf-meta-unfold-at ( e mode -- e' flag outcome )
  over lf-term-root? 0= if 2drop -1 false outcome-invalid exit then
  ['] wc-unfold-spent-at wc-unfold-run ;
: lf-meta-unfold ( e -- e' flag outcome ) lf-defeq-mode lf-meta-unfold-at ;
\ unfoldProjInstWhenInstances? (WHNF.lean:787): at instances or implicit
\ transparency a class projection's application unfolded and its
\ instance's field taken (reduceProj?, as lf-meta-unfold's class field):
\ the result and true; else e and false.
: lf-meta-unfold-proj-inst ( e -- e' flag outcome )
  dup lf-term-root? 0= if drop -1 false outcome-invalid exit then
  ['] wc-proj-inst-spent wc-unfold-run ;
\ reduceMatcher? (WHNF.lean:509-541), public (simp family slice 2: unfold's
\ pre step and simpMatch): e a matcher's full application whose body's
\ whnf (whnfMatcher, the smart path's matcher step above) picks an
\ alternative gives that alternative applied with head beta and true
\ (.reduced), reduced no further; any other e gives e and false (.stuck,
\ .partialApp, .notMatcher).
: lf-reduce-matcher ( e -- e' flag outcome )
  dup lf-term-root? 0= if drop -1 false outcome-invalid exit then
  wc-sm-fail wc-sm! wc-core-act false wc-enter dup ['] wc-smatch wc-step-run wc-leave
  ok-then? 0= if nip no-result-flag exit then
  wc wc-sm-out @ wc-sm-reduced = if nip true else drop false then outcome-ok ;
\ whnfR and whnfD: whnf at reducible or default transparency, the
\ configured one restored.
: wm-at ( e mode -- e' outcome ) ['] lf-meta-whnf swap lf-meta-at ;
: lf-meta-whnf-r ( e -- e' outcome ) lf-tr-reducible wm-at ;
: lf-meta-whnf-d ( e -- e' outcome ) lf-tr-default wm-at ;
\ withAtLeastTransparency .default whnf: all stays all.
: lf-meta-whnf-at-least-d ( e -- e' outcome )
  ['] lf-meta-whnf lf-tr-default lf-with-at-least ;

\ ---- reduceNat? alone (WHNF.lean:1010-1035), public (isDefEqNat,
\ defeq.fs). lf-meta-nat-shape? ( e -- flag ): whether e is Nat.succ a
\ or one of the fourteen operations of a and b (reduceNat?'s match, its
\ answer none otherwise). withNatValue (976): v, an argument's literal
\ after its test and its whnf at the configured transparency, or -1 for
\ none; Nat.succ has no second argument (0); an operation without both
\ values is none (r, the fold, is -1).
: lf-meta-nat-shape? ( e -- flag ) lf-meta-nat-op? dup if 2drop 2drop true then ;
: wn-a ( e -- a ) lf-meta-nat-op? 2drop drop ;
: wn-bi ( e -- b i ) dup lf-meta-nat-op? 2drop nip swap lf-meta-nat-op? drop nip nip ;
: wn-lit ( w -- v outcome ) lf-meta-nat-value? nip ;
: wn-whnf ( a flag -- v outcome )
  if lf-meta-whnf ['] wn-lit ok-apply else drop -1 outcome-ok then ;
: wn-value ( a -- v outcome ) lf-meta-nat-guard ['] wn-whnf ok-apply2 ;
: wn-second ( b i -- v2 outcome )
  lf-meta-nat-succ = if drop 0 outcome-ok else wn-value then ;
: wn-fold ( v1 v2 i -- r outcome )
  over 0< if 2drop drop -1 outcome-ok else lf-meta-nat-fold then ;
: wn-then ( v1 b i -- r outcome )
  tuck wn-second ok-then? 0= if nip nip no-result exit then swap wn-fold ;
: wn-ops ( e -- r outcome )
  dup wn-a wn-value ok-then? 0= if nip no-result exit then
  dup 0< if nip outcome-ok else swap wn-bi wn-then then ;
: wn-reduce ( e -- r outcome )
  dup lf-meta-nat-shape? if wn-ops else drop -1 outcome-ok then ;
: wn-some ( e r -- e' flag ) dup 0< if drop false else nip true then ;
\ lf-meta-reduce-nat? ( e -- e' flag outcome ): the folded literal (or
\ Bool.true, Bool.false) and true, or e and false (none); an exponent
\ above 256 unsupported (reduce-nat.fs); whnf's failures pass on; a term
\ that is not live invalid.
: lf-meta-reduce-nat? ( e -- e' flag outcome )
  dup lf-term-root? 0= if drop -1 false outcome-invalid exit then
  dup wn-reduce ok-then? 0= if nip no-result-flag exit then wn-some outcome-ok ;
: lf-meta-whnf-forall ( e -- e' outcome )
  dup lf-meta-whnf ok-then? 0= if nip no-result exit then
  dup lf-term-pi? if nip else drop then outcome-ok ;
\ instantiateForall's step: e made a pi (whnf when it is none), its body
\ instantiated with p.
: wm-to-pi ( e -- pi outcome )
  dup lf-term-pi? if outcome-ok else drop -1 outcome-invalid then ;
: wm-pi ( e -- pi outcome )
  dup lf-term-pi? if outcome-ok exit then
  lf-meta-whnf ['] wm-to-pi ok-apply ;
: wm-inst ( e p -- e' outcome )
  swap wm-pi ok-then? 0= if nip no-result exit then
  lf-term-second@ swap lf-meta-instantiate1 ;
: wm-inst-at ( e k addr -- e' outcome ) swap cells + @ wm-inst ;
: lf-meta-instantiate-forall ( e addr n -- e' outcome )
  dup 0< if drop 2drop outcome-invalid no-result exit then
  swap ['] wm-inst-at ok-fold ok-or-none ;

\ ---- getStuckMVar? (WHNF.lean:322-377, with isRecStuck? and
\ isQuotRecStuck?, 295-319), every arm, the parts Lean reduces by whnf
\ reduced (lf-meta-whnf): lf-meta-stuck-mvar. The terms Lean looks at
\ next wait on ws-todo, the next on top. A step looks at one term and
\ answers ( found outcome ): true and ok for the metavariable stuck,
\ pushed on top (gs-found); false and ok to go on with the waiting
\ terms (a step that goes on with x pushes it, gs-next; gs-on pushes
\ nothing); or a failure, under it false or outcome.fs's -1 (ok-apply's),
\ which the walk's answer makes false. A class projection's explicit
\ arguments, which Lean looks at after its instance and in order, are
\ pushed from the last before the instance's whnf, so the instance comes
\ first; -1 waits for an argument only getFunInfo's reduced type could
\ judge: unsupported when reached.
: gs-on ( -- false outcome ) false outcome-ok ;
: gs-push ( x found -- found outcome ) swap ws-todo slab-push ;
: gs-next ( x -- false outcome ) false gs-push ;
: gs-found ( mvar -- true outcome ) true gs-push ;
: gs-whnf ( part -- found outcome ) lf-meta-whnf ['] gs-next ok-apply ;
\ xt ( a -- found outcome ) on a when the flag is true, else none here.
: gs-if ( a flag xt -- found outcome ) swap if execute exit then 2drop gs-on ;
\ Unsupported when the flag is true, else none here.
: gs-refuse-if ( flag -- false outcome )
  false swap if outcome-unsupported else outcome-ok then ;
\ Argument k's whnf, or none for a shorter application (k -1: no place).
: gs-whnf-at ( k -- flag outcome )
  dup wc-args slab-count u< if wc-args lf-meta-arg gs-whnf else drop gs-on then ;
\ A metavariable at the head: instantiateMVars, then a metavariable still
\ at the head is the one stuck, else the instantiated term goes on.
: gs-head-mvar ( e -- found outcome )
  dup lf-meta-head dup lf-mvar? if nip gs-found else drop gs-next then ;
: gs-inst ( e -- found outcome ) lf-instantiate-mvars ['] gs-head-mvar ok-apply ;
\ isRecStuck?: none for a K-like recursor, else its major premise.
: gs-rec ( d -- flag outcome )
  lf-menv-data wc wc-data ! wc-k? if gs-on else wc-major-at gs-whnf-at then ;
\ isQuotRecStuck?: Quot.lift's major premise is argument 5, Quot.ind's 4;
\ Quot and Quot.mk have none.
: gs-quot-at ( d -- k )
  lf-menv-name lf-name-text 2dup s" lift" compare 0= if 2drop 5 exit then
  s" ind" compare if -1 else 4 then ;
\ getFunInfo's explicit parameters (the data's binder kinds, as ws-seen?
\ reads them), pushed from the last: an argument past the kinds that may
\ reach a metavariable waits as -1, unsupported (getFunInfo reduces the
\ type further).
: gs-unknown ( e -- outcome )
  ws-reaches-none? ok-then? 0= if exit then if outcome-ok else -1 ws-todo slab-push then ;
: gs-arg ( d i -- outcome )
  tuck lf-menv-kind@ 0= if wc-args lf-meta-arg gs-unknown exit then
  lf-binder-default = if wc-args lf-meta-arg ws-todo slab-push else drop outcome-ok then ;
: gs-arg-back ( d k -- d outcome ) wc-args slab-count 1- swap - over swap gs-arg ;
: gs-args ( d -- outcome ) wc-args slab-count ['] gs-arg-back ok-each nip ;
\ A class's projection function: its instance (at numParams), then its
\ explicit arguments; a projection function of no class has none.
: gs-instance ( d -- flag outcome ) lf-menv-proj-params 0= if -1 then gs-whnf-at ;
: gs-class ( d -- flag outcome ) dup gs-args ['] gs-instance ok-apply ;
: gs-class? ( d flag -- flag outcome ) ['] gs-class gs-if ;
: gs-proj-fn ( d -- flag outcome ) dup lf-menv-proj-class? ['] gs-class? ok-apply2 ;
\ Any other definition: none without metavariables; one that may be an
\ auxiliary parent projection (getAuxParentProjectionInfo?, not in the
\ data: Lean's mkCoercionToCopiedParent, Elab/Structure.lean:1410, names
\ it S.toP with hints abbrev; a text declaration's are not known)
\ unsupported; a known hint other than abbrev rules it out (Int8.toBitVec).
: gs-aux? ( d -- flag )
  dup ws-to-name? 0= if drop false exit then
  dup lf-menv-hint drop lf-hint-abbrev = swap lf-menv-hint-known? 0= or ;
: gs-fn? ( d flag -- flag outcome ) if gs-proj-fn else gs-aux? gs-refuse-if then ;
: gs-defn ( e d -- flag outcome )
  swap lf-meta-mvar-free? if drop gs-on exit then
  dup lf-menv-proj-fn? ['] gs-fn? ok-apply2 ;
\ A theorem (an opaque constant if unsafe) named S.toP may be the
\ auxiliary parent projection to a Prop (Elab/Structure.lean:1420):
\ unsupported; any other kind (a constructor, an axiom) has none.
: gs-thm ( e d -- false outcome )
  swap lf-meta-mvar-free? if drop gs-on else ws-to-name? gs-refuse-if then ;
: gs-prop? ( kind -- flag ) dup lf-kind-theorem = swap lf-kind-opaque = or ;
: gs-plain ( e d kind -- flag outcome )
  dup lf-kind-definition = if drop gs-defn exit then
  gs-prop? if gs-thm else 2drop gs-on then ;
: gs-quot ( e d -- flag outcome ) nip gs-quot-at gs-whnf-at ;
: gs-kind ( e d -- flag outcome )
  dup wc-recursor? if nip gs-rec exit then
  dup lf-menv-kind dup lf-kind-quotient = if drop gs-quot else gs-plain then ;
\ The head's declaration (find?): none for an unknown constant.
: gs-known ( e d true | e false -- found outcome ) ['] gs-kind gs-if ;
: gs-const ( e head -- found outcome ) lf-meta-const-known ['] gs-known ok-apply2 ;
: gs-head ( e head -- found outcome )
  dup lf-term-tag@ dup lf-tag-mvar = if 2drop gs-inst exit then
  dup lf-tag-constant = if drop gs-const exit then
  lf-tag-projection = if nip lf-proj-struct gs-whnf else 2drop gs-on then ;
: gs-app ( e -- found outcome ) dup wc-args lf-meta-spine ['] gs-head ok-apply2 ;
: gs-look ( e -- found outcome )
  dup lf-term-tag@ dup lf-tag-mvar = if drop gs-inst exit then
  dup lf-tag-app = if drop gs-app exit then
  lf-tag-projection = if lf-proj-struct gs-whnf else drop gs-on then ;
\ An annotation (mdata) is looked through; a term that reaches no
\ metavariable has none stuck (lf-whnf-stuck). Each term looked at spends
\ one of meta-config.fs's budget (none left: exhausted).
: gs-reach ( e none? -- found outcome ) 0= ['] gs-look gs-if ;
: gs-term ( e -- found outcome )
  lf-meta-spend? 0= if drop outcome-exhausted no-result exit then
  dup lf-term-root? 0= if drop outcome-invalid no-result exit then
  lf-annot-strip dup ws-reaches-none? ['] gs-reach ok-apply2 ;
\ A waiting term, or the marker -1: unsupported.
: gs-step ( x -- found outcome )
  dup -1 = if drop outcome-unsupported no-result exit then gs-term ;
\ The walk ends at a metavariable or a failure (outcome.fs's ok-found?,
\ which makes a failure's answer false), or when no term waits.
: gs-more? ( -- x true | false )
  ws-todo slab-count if ws-todo slab-pop true else false then ;
: gs-walk ( found outcome -- found outcome )
  begin ok-found? 0= while gs-more? 0= if gs-on exit then gs-step repeat ;
\ The metavariable found, on top of the waiting terms.
: gs-answer ( found outcome -- mvar true outcome | false outcome )
  over if nip ws-todo slab-pop swap true swap then ;
\ lf-meta-stuck-mvar ( e -- mvar true outcome | false outcome ): Lean's
\ getStuckMVar? at the configured transparency: the metavariable that
\ blocks e's reduction, or none; a whnf's failure passes on; each step
\ spends one of meta-config.fs's budget (none left: exhausted).
: lf-meta-stuck-mvar ( e -- mvar true outcome | false outcome )
  ws-todo slab-clear gs-term gs-walk gs-answer ;

base !   \ the BASE this file was loaded with
