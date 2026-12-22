\ A session stage (ADR 0012 E1 and ADR 0016 C3 as amended 2026-12-19;
\ plan 8.2.1g; kernel/env-session.fs). stage-session ( base stage --
\ outcome ) makes an empty session stage over a sealed base stage: its
\ tier is an open tier over the base's (compact-tier.fs's tier-extend),
\ which the term and name views read beside the base (core/terms.fs's
\ lf-term-session, core/names.fs's lf-name-session), so equal names,
\ levels and expressions are one number across the two, as in Lean's
\ environment of an imported part and a local one; the stage is sealed,
\ at rest, and never sealed for good: ok, invalid when the base is not
\ sealed or is itself a session, or full (stage-free then frees what was
\ made). stage-step ( xt stage -- outcome ) stages one step, the lines a
\ producer hands over (as stage-produce: xt ( -- outcome ) gives each to
\ stage-line), above the records of the earlier steps, which stay, and
\ with the earlier steps' declarations kept: the step's constants
\ resolve among the session's declarations, then the base's (a name
\ the base has resolves at the check, payload 0), and a recursor a type
\ of the session generates; any other is unknown, and the step is
\ refused. ok, the stage at rest again with the step's records and
\ declarations; any other outcome, or a THROW (passed on), gives the
\ step back: the tier to the mark the step took, the declarations, lines
\ and name array as before it. stage-unstep ( stage -- outcome ) gives
\ the last step back after it was staged (a later layer refused it):
\ ok, or invalid for no session, a stage not at rest, or a tier mark no
\ longer valid (a step since). Neither marks mdata reach (the
\ presentation's aid; the kernel never reads it). stage-step-first
\ ( stage -- d e ) gives the last step's first declaration and first
\ expression number; stage-steps counts the steps opened, given back or
\ not, so that one step is told from the next (feed-session.fs).
\ State: none of its own; every field is in the stage (stage-records.fs).

require ../lib/lib.fs
require ../lib/slab.fs
require ../core/compact.fs
require ./stage.fs

: stage-session? ( stage -- flag ) stage-base @ 0<> ;
: session-start ( stage -- outcome )
  dup stage-base @ stage-tier over stage-tier tier-extend dup ok? 0= if nip exit then
  drop slabs-start ;
: session-ok? ( base -- flag ) dup stage-sealed? swap stage-session? 0= and ;
: stage-session ( base stage -- outcome )
  over session-ok? 0= if 2drop outcome-invalid exit then
  dup /stage erase tuck stage-base ! dup session-start ['] tier-marked ok-with
  ['] export-start ok-with staging-sealed stage-state! ;
: stage-step-first ( stage -- d e ) dup stage-step-decls @ swap stage-step-exprs @ ;
\ The step's counts, kept to give it back.
: step-counts! ( stage -- )
  dup stage-decls over stage-step-decls ! dup stage-lines slab-count over
  stage-step-lines !
  dup stage-by-name slab-count over stage-step-names !
  dup input-exprs swap stage-step-exprs ! ;
: step-open ( stage -- outcome )
  dup stage-session? over stage-sealed? and 0= if drop outcome-invalid exit then
  dup step-counts! 1 over stage-steps +!
  dup maps-again ['] tier-marked ok-with staging-empty stage-state! ;
\ Giving the step back: the name chains, newest declaration first, then
\ the slabs cut to the step's counts and the tier rolled back.
: unchain ( d stage -- )
  2dup staged-prev@ -rot tuck staged-name@ ?dup
  if swap stage-by-name fields! else 2drop then ;
: unchain-at ( stage d -- stage ) over unchain ;
: unchained ( stage -- )
  dup stage-decls over stage-step-decls @ ['] unchain-at each-down drop ;
: step-cut ( stage -- )
  dup stage-step-decls @ over stage-decl-records slab-cut
  dup stage-step-lines @ over stage-lines slab-cut
  dup stage-step-names @ swap stage-by-name slab-cut ;
: step-back ( stage -- outcome )
  dup stage-start over stage-tier tier-mark-valid? 0= if drop outcome-invalid exit then
  dup unchained dup step-cut dup stage-start over stage-tier tier-rollback
  staging-sealed stage-state! ;
\ Sealing a step: the array covers every name, the step's constants
\ resolve; the tier stays open.
: step-seal ( stage -- outcome )
  dup names-covered dup ok? 0= if nip exit then drop
  dup ['] record-resolve 2 pick dup input-exprs swap stage-step-exprs @ exprs-walk-in
  dup ok? if staging-sealed stage-state! else nip then ;
: step-staged ( xt stage -- outcome )
  dup >r ['] stage-produce catch ?dup if nip nip r> step-back drop throw then
  dup ok? if drop r@ step-seal then
  dup ok? 0= if r@ step-back drop then r> drop ;
: stage-step ( xt stage -- outcome )
  dup step-open ok-then? 0= if nip exit then step-staged ;
: stage-unstep ( stage -- outcome )
  dup stage-session? over stage-sealed? and 0= if drop outcome-invalid exit then
  step-back ;
