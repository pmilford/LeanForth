\ A session's feed (ADR 0012 E1 and ADR 0016 C3 as amended 2026-12-19;
\ plan 8.2.1g; kernel/env-session.fs). lf-feed-session ( stage session
\ feed -- outcome ) is lf-feed of the base stage with a session stage over
\ it (import/stage-session.fs's stage-session): the names are made in the
\ session's tier and the term view reads it too (core/names.fs's
\ lf-name-session, core/terms.fs's lf-term-session), and the input's end
\ marks it (core/input.fs's session mark); on ok the feed keeps its maps
\ -- the levels' map and the expressions' bits and copies -- for the
\ steps, until feed-free. lf-feed-step ( feed -- outcome ) feeds the
\ declarations the session stage gained since the last step (its
\ stage-step), above the input's marks, as lf-feed fed the base's: the
\ input opened (core/input-session.fs's lf-input-open), the maps grown, the new
\ levels, the level session renewed (symbolic-session.fs: a new universe
\ parameter changed the level context, and a copy above an mdata record is
\ made from handles that session vouches for), the new expressions read
\ in place (the live end raised first, terms.fs's lf-term-live!), the new
\ declarations added and the step ended
\ (lf-input-step): ok; any failure (lf-feed's outcomes, or invalid for
\ a feed with no session or a step open) gives the step back -- the term
\ view's entries and live end, the copies, the bits, the level context,
\ the session stage's step (stage-unstep) and the input (lf-input-unstep)
\ as before it; feed-at then gives where it stopped. lf-feed-unstep
\ ( feed -- outcome ) gives back the last step, in the stage too, after
\ it ended, while no other came after it (env-session.fs, when a later
\ layer refused the step): ok; invalid, nothing changed, when there is
\ none; or the first refusal of stage-unstep and lf-input-unstep.
\ State: none of its own; every field is in the feed (feed.fs).

require ../lib/lib.fs
require ../lib/bits.fs
require ../lib/slab.fs
require ../core/input-session.fs
require ../core/level-scope.fs
require ../core/symbolic-session.fs
require ../core/terms.fs
require ./feed.fs
require ./stage-session.fs

\ The step's levels and expressions are those from the done counts on;
\ each step word takes ( feed k ), k counted from there.
: feed-new-levels ( feed -- feed n ) dup feed-levels# over feed-levels-done @ - ;
: feed-level-step ( feed k -- feed outcome )
  over feed-levels-done @ + 2dup swap feed-tier feed-level-param
  ok-then? if over feed-level then ;
: feed-levels-step ( feed -- outcome ) feed-new-levels ['] feed-level-step ok-each nip ;
\ (full when the step passes the session's room, feed.fs's feed-session-room:
\ the expressions there would be, and the most there may be)
: feed-roomless ( exprs -- outcome )
  lf-term-input-records c" feed-session feed-live" lf-diag-session-room lf-diag-note
  outcome-full ;
: feed-live ( feed -- outcome )
  feed-exprs# dup lf-term-input-records >
  if feed-roomless else 2* lf-term-live! then ;
: feed-exprs-step ( feed -- outcome )
  dup feed-exprs-done @ over feed-from ! dup feed-live ok-then? 0= if exit then
  feed-exprs-all ;
: feed-decl-step ( feed k -- feed outcome ) over feed-decls-done @ + feed-decl-at ;
: feed-decls-step ( feed -- outcome )
  dup feed-sstage @ stage-decls over feed-decls-done @ - ['] feed-decl-step ok-each nip ;
: feed-renew ( feed -- outcome ) drop lf-ssession-renew flag>outcome ;
: feed-step-end ( feed -- outcome )
  feed-members @ if outcome-invalid else lf-input-step then ;
\ The step's marks, taken before the input opens.
: feed-step-marks ( feed -- outcome )
  dup feed-copies# @ over feed-copies-before ! lf-lscope-context-count @ over
  feed-lscope-before !
  dup feed-sstage @ stage-steps @ over feed-step-nth !
  dup feed-exprs-done @ over feed-exprs-before ! feed-view-mark lf-term-view-mark ;
: feed-step-ok? ( feed -- flag )
  dup feed-sstage @ dup if stage-sealed? then swap feed-source @ 0= and
  lf-term-session? and ;
: feed-step-open ( feed -- outcome )
  dup feed-step-ok? 0= if drop outcome-invalid exit then
  dup feed-sstage @ over feed-stage ! feed-step-marks dup ok? 0= if exit then
  drop lf-input-open ;
\ Giving a step back: the term view first (its entries read the session's
\ records), then the bits of the step's expressions, the copies, the level
\ context, the session stage's step (stage-unstep, which rolls the tier
\ back to the mark the step took, above the input's), and the input last
\ (lf-input-unstep, to the input's old marks).
\ (No bit was set beyond the bits' array: a step refused while it grew has
\ more expressions than the array has bits.)
: feed-bits-end ( feed -- e )
  dup feed-exprs# swap feed-dirty slab-capacity cell-bits * min ;
: feed-bits-back ( feed -- )
  dup feed-bits-end over feed-exprs-before @ ?do
    i over feed-dirty slab-base bit-off
  loop drop ;
: feed-lscope-back ( feed -- )
  feed-lscope-before @ lf-lscope-context-count ! lf-lscope-advance lf-ssession-renew
  drop ;
: feed-unstaged ( feed -- outcome )
  feed-sstage @ ?dup if stage-unstep else outcome-invalid then ;
\ (A block refused half way left members still to come: none now.)
: feed-step-back ( feed -- outcome )
  0 over feed-members !
  dup feed-view-mark lf-term-view-back >r dup feed-bits-back
  dup feed-copies-before @ over feed-copies# ! dup feed-lscope-back
  feed-unstaged lf-input-unstep outcome-and r> outcome-and ;
: feed-step-read ( feed -- feed outcome )
  dup feed-capacities ['] feed-mapped ok-with ['] feed-levels-step ok-with
  ['] feed-renew ok-with ['] feed-exprs-step ok-with ;
: feed-stepped ( feed -- outcome )
  feed-step-read ['] feed-room ok-with ['] feed-decls-step ok-with
  ['] feed-step-end ok-with nip ;
: lf-feed-step ( feed -- outcome )
  dup feed-step-open dup ok? 0= if swap feed-unstaged drop exit then drop
  dup ['] feed-stepped catch ?dup if >r drop dup feed-step-back drop r> throw then
  dup ok? if drop feed-done outcome-ok else swap feed-step-back drop then ;
: feed-undone ( feed -- )
  dup feed-levels# over feed-levels-done ! dup feed-exprs# over feed-exprs-done !
  dup feed-sstage @ stage-step-first drop swap feed-decls-done ! ;
\ There is a fed step to give back, and it is the stage's last (no later
\ one was staged, given back or not: by its number, as a step may add no
\ expression).
: feed-undoable? ( feed -- flag )
  dup feed-step-nth @ swap feed-sstage @ stage-steps @ = lf-input-unstep-ok? and ;
: lf-feed-unstep ( feed -- outcome )
  dup feed-step-ok? 0= if drop outcome-invalid exit then
  dup feed-undoable? 0= if drop outcome-invalid exit then
  dup feed-step-back dup ok? if drop feed-undone outcome-ok else nip then ;

\ The base feed of a session: the session stage must be over the stage.
: lf-feed-session ( stage session feed -- outcome )
  over stage-base @ 3 pick <> if drop 2drop outcome-invalid exit then
  >r swap r> 0 0 feed-set tuck feed-sstage ! feed-go ;
