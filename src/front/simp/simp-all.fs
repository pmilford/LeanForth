\ simp_all's goal operation (plan row 9.4.8z19, simp family slice 4; slice
\ SL4 of docs/design/TACTIC_SIMP.md): Lean 4.35.0's SimpAll.main and
\ simpAll (src/lean/Lean/Meta/Tactic/Simp/SimpAll.lean:39-157), over
\ simp/main.fs's lf-simp and lf-goal-simp-target.
\ - lf-goal-simp-all ( goal -- goal' | 0 ): in goal's context
\   (checkNotAssigned first), with +contextual (main.fs's
\   lf-with-simp-contextual: simp_all's ConfigCtx), on simp's set as the
\   tactic made it:
\   initEntries (39-54): every proposition hypothesis whose .fvar h is not
\   erased a rule of origin .fvar h (preprocess.fs's lf-simp-add-prop-hyps),
\   and each such hypothesis nothing depends on (meta-tactic/goal.fs's
\   lf-goal-nondep-prop-hyps, in context order) an entry: its free
\   variable, origin .fvar h, its type instantiated (origType and type)
\   and its proof, the free variable.
\   loop (59-123), until a round changes nothing: each entry in order,
\   its type simplified with the rule of its own origin erased for that
\   step (lf-simp-without: id .fvar h, or the .other of its last change)
\   and the result applied to its proof (goal.fs's lf-apply-simp-result:
\   False closes the goal so far, the run's answer 0); a type that changed
\   (==) erases .fvar h for good (not the entry's .other: an older .other
\   rule stays, Lean's :100), adds @id T' proof' (mkExpectedTypeHint) as a
\   rule of a new .other origin (theorems.fs's lf-simp-other-origin) and
\   becomes the entry's type, proof and origin. Then the target, simplified
\   by lf-goal-simp-target in the goal so far: True closes it (0); a new
\   goal is one more change.
\   main (125-147): the entries in order: one whose type is True (isTrue)
\   is cleared, not asserted; from the first whose type is not its
\   origType (==) on, each (changed or not, so the order is kept: #2334)
\   is asserted under its name with its type and proof and cleared; the
\   asserts at once (meta-tactic/assert.fs's lf-goal-assert-hyps), then the
\   clears, the last first, each kept when something depends on it
\   (lf-goal-try-clear-many). The goal reached is goal itself: Lean's
\   error 509 "simp_all made no progress" (simpAll, 155-156:
\   failIfUnchanged, simp_all's default).
\   Not supported (thrown, as main.fs refuses): what +contextual adds a
\   rule for (a binder that is a proof, an arrow of two propositions),
\   and a run past sal-rounds-max rounds (Lean's loop is stopped only by
\   maxHeartbeats).
\ - lf-goal-simp-all-rounds ( goal n -- goal' | 0 ): the same with at
\   most n rounds (tests of the bound).
\ Lean call list: getPropHyps, addTheorem -> lf-simp-add-prop-hyps;
\ getNondepPropHyps -> lf-goal-nondep-prop-hyps; instantiateMVars ->
\ lf-instantiate!; eraseTheorem (per step) -> lf-simp-without; simpStep
\ -> lf-simp, lf-apply-simp-result; eraseTheorem (kept) ->
\ lf-simp-erase-core; mkFreshId -> lf-simp-other-origin;
\ mkExpectedTypeHint -> lf-mk-expected-type-hint; addTheorem ->
\ lf-simp-add-term; simpTarget -> lf-goal-simp-target; isTrue ->
\ lf-simp-true?; assertHypotheses -> lf-goal-assert-hyps; tryClearMany ->
\ lf-goal-try-clear-many.
\ Throws as meta-must.fs's words do. Untrusted: the kernel checks the
\ finished term. State: sal-frames (a frame per call open,
\ lf-with-record) and the entries sal-entries (cut back when the call
\ ends, lf-with-cut), in the checker context (ADR 0009).
\ Loads in decimal whatever BASE is, then restores it.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ../../lib/lib.fs
require ../../lib/slab.fs
require ../../lib/runs.fs
require ../../lib/context.fs
require ../../author/errors.fs
require ../tactic-run.fs
require ../meta-tactic/assert.fs
require ./theorems.fs
require ./preprocess.fs
require ./goal.fs

509 lfa-lean s" simp_all made no progress" lfa-code: lfa-e-simp-all-progress

begin-structure /sae   \ an entry (SimpAll.Entry)
  field: sae-fvar    \ the hypothesis (fvarId)
  field: sae-id      \ the origin of its rule (id)
  field: sae-orig    \ origType
  field: sae-type    \ type
  field: sae-proof   \ proof
end-structure
/sae context-slab: sal-entries
begin-structure /sal
  field: sal-orig      \ the goal given
  field: sal-goal      \ the goal so far (mvarId)
  field: sal-mod       \ modified: a round changed something
  field: sal-base      \ the call's first entry in sal-entries
  field: sal-asserts   \ toAssert: a run of (local type value) triples
  field: sal-clears    \ toClear: a run of free variables
  field: sal-rounds    \ the rounds this call may still take
end-structure
/sal context-slab: sal-frames
: sal ( -- frame ) sal-frames slab-last ;
: sal-goal@ ( -- goal ) sal sal-goal @ ;
: sal-n ( -- n ) sal sal-base @ sal-entries slab-since ;
: sae ( i -- addr ) sal sal-base @ + sal-entries slab-at ;

\ ---- initEntries: the rules, then an entry per hypothesis nothing
\ depends on whose .fvar h is not erased.
: sae-types! ( T addr -- ) 2dup sae-orig ! sae-type ! ;
: sae-fill ( fvar o addr -- )
  tuck sae-id ! 2dup sae-fvar ! 2dup sae-proof ! swap lf-fvar-type lf-instantiate!
  swap sae-types! ;
: sae-claim ( -- addr ) 1 sal-entries slab-claim lf-must sal-entries slab-at ;
: sal-entry+ ( fvar -- outcome )
  dup lf-simp-fvar-erased? if drop outcome-ok exit then
  dup lf-simp-fvar-origin sae-claim sae-fill outcome-ok ;
: sal-init ( -- )
  lf-simp-add-prop-hyps
  sal sal-orig @ lf-goal-nondep-prop-hyps ?dup if ['] sal-entry+ run-each lf-must then ;

\ ---- An entry's step (64-107): its type simplified without its own
\ rule, applied to its proof; a change kept as a rule of a new origin.
: sal-simp ( T -- T' h ) lf-simp-max-steps lf-simp ;
: sal-simped ( i -- T' h ) sae dup sae-type @ swap sae-id @ ['] sal-simp lf-simp-without ;
: sal-applied ( i T' h -- val' T' true | false )
  2>r sal-goal@ over sae sae-proof @ rot sae sae-type @ 2r> lf-apply-simp-result ;
: sal-readd ( val' T' -- val' T' o )
  lf-simp-other-origin >r 2dup lf-mk-expected-type-hint false r@ lf-simp-add-term r> ;
: sae-put ( val' T' o addr -- ) tuck sae-id ! tuck sae-type ! sae-proof ! ;
: sal-new ( val' T' i -- )
  dup sae sae-fvar @ lf-simp-fvar-origin lf-simp-erase-core
  >r sal-readd r> sae sae-put true sal sal-mod ! ;
: sal-same? ( T' i -- flag ) sae sae-type @ lf-eqv! ;
: sal-entry ( i -- closed? )
  dup dup sal-simped sal-applied 0= if drop true exit then
  rot 2dup sal-same? if drop 2drop false else sal-new false then ;

\ ---- The target (108-119), then a round and the loop (120-123).
: sal-target ( -- closed? )
  sal-goal@ lf-simp-max-steps lf-goal-simp-target ?dup 0= if true exit then
  dup sal-goal@ = if drop false exit then sal sal-goal ! true sal sal-mod ! false ;
: sal-round ( -- closed? )
  false sal sal-mod ! sal-n ['] sal-entry any? if true exit then sal-target ;
\ Lean's loop has no bound of its own: it repeats while a round changes
\ something, and only maxHeartbeats stops a run that never settles, which
\ LeanForth does not reproduce (meta-config.fs's budget counts Meta's
\ steps, not rounds). Past the call's rounds (sal-rounds-max unless a
\ caller gives fewer) a run is not supported (99), never a guess.
1000 constant sal-rounds-max
: sal-spend ( -- ) -1 sal sal-rounds +! sal sal-rounds @ 0> 0= if lf-unported then ;
: sal-loop ( -- closed? )
  begin sal-round if true exit then sal sal-mod @ while sal-spend repeat false ;

\ ---- main's end (130-147): True cleared, the rest from the first change
\ on asserted again and cleared.
: sal-clear+ ( fvar -- ) sal sal-clears lf-run+! ;
: sal-assert+ ( x -- ) sal sal-asserts lf-run+! ;
: sal-kept ( addr -- )
  dup sae-fvar @ dup sal-clear+ lf-mctx-view swap lf-view-local-of sal-assert+
  dup sae-type @ sal-assert+ sae-proof @ sal-assert+ ;
: sae-changed? ( addr -- flag ) dup sae-type @ swap sae-orig @ lf-eqv! 0= ;
: sal-final ( mod k -- mod' outcome )
  sae dup sae-type @ lf-simp-true? if sae-fvar @ sal-clear+ outcome-ok exit then
  swap over sae-changed? or if sal-kept true else drop false then outcome-ok ;
: sal-finish ( -- goal' )
  false sal-n ['] sal-final ok-each lf-must drop
  sal-goal@ sal sal-asserts @ lf-goal-assert-hyps
  sal sal-clears @ lf-goal-try-clear-many ;
: sal-progress ( goal' -- goal' )
  dup sal sal-orig @ = if lfa-e-simp-all-progress lf-tac-stop then ;

\ ---- The call: its frame, its entries cut back, the goal's context.
: sal-body ( -- goal' | 0 ) sal-init sal-loop if 0 exit then sal-finish sal-progress ;
: sal-contextual ( -- goal' | 0 ) ['] sal-body lf-with-simp-contextual ;
: sal-fill ( goal n -- )
  sal sal-rounds ! lf-goal-not-assigned dup sal sal-orig ! sal sal-goal !
  sal-entries slab-count sal sal-base ! ;
: sal-run ( goal n -- goal' | 0 )
  sal-fill sal sal-orig @ ['] sal-contextual lf-with-goal ;
: sal-scoped ( goal n -- goal' | 0 ) sal-entries ['] sal-run lf-with-cut ;
: lf-goal-simp-all-rounds ( goal n -- goal' | 0 )
  sal-frames ['] sal-scoped lf-with-record ;
: lf-goal-simp-all ( goal -- goal' | 0 ) sal-rounds-max lf-goal-simp-all-rounds ;

base !   \ the BASE this file was loaded with
