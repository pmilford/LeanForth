\ A long session of random steps (kernel/env-session.fs): one session takes
\ 600 steps drawn from a fixed sequence, each alone in the base's set, most
\ of them judged, some with a step of fuel or a heap that refuses their
\ k-th request; every step left alone gives the facts it gives in a
\ session of its own -- outcome, lookups, dependencies, axioms and, when
\ accepted, fuel -- whatever came before, and a refused one leaves the
\ session as it was. So no check, and no step taken back, leaves
\ anything a later check reads. (The kernel review of 2026-12-21 found the
\ members of a block refused half way this way.) Test-only.
include ../support/heap-watch.fs
require ../../src/load/checker.fs
include ../support/tester.fs
include ../support/session-steps.fs
decimal
600 constant steps
\ (No step here names a constant only another branch declares: invalid
\ before that branch's step, rejected after it, never accepted.)
create kinds
  s" one" 2, s" c1" 2, s" c2" 2, s" wrong" 2, s" swap" 2, s" dep-eq" 2, s" P" 2,
  s" rich" 2, s" lits" 2, s" S" 2, s" E0" 2, s" E1" 2, s" mixed" 2, s" e-rec" 2,
  s" mdata-app" 2, s" false" 2, s" unknown" 2,
here kinds - 2 cells / constant kinds#
: kind-name ( kind -- c-addr u ) 2* cells kinds + 2@ ;

variable base-set
: fresh ( -- )
  lf-env ?dup if lf-env-free drop then kss-close base-read session outcome-and
  abort" session-random: no session" 0 0 0 kss-set drop base-set ! ;

\ The facts of a step's first slot.
5 constant facts#
create own kinds# facts# * cells allot   \ of each kind, in a session of its own
: own-facts ( kind -- addr ) facts# * cells own + ;
: slot-facts ( d -- looks deps axioms )
  lf-env lf-env-slot dup lf-slot-looked @ over lf-slot-count @ rot lf-slot-axioms @ ;
: fuel-left ( outcome -- n ) ok? if lf-minfer-fuel @ else 0 then ;
create now facts# cells allot
: facts! ( first n outcome -- )
  now facts# cells erase dup now ! dup fuel-left now 4 cells + ! drop
  if slot-facts now 3 cells + ! now 2 cells + ! now cell+ ! else drop then ;
: step ( kind -- ) kind-name base-set @ add facts! ;
: learnt ( -- ) kinds# 0 do fresh i step now i own-facts facts# cells move loop ;
: as-alone? ( kind -- flag ) own-facts facts# cells now over compare 0= ;

\ A fixed sequence of numbers (Knuth's MMIX constants).
variable lot  20261221 lot !
: draw ( n -- 0..n-1 )
  lot @ 6364136223846793005 * 1442695040888963407 + dup lot ! 33 rshift swap mod ;

variable bads  0 bads !   variable refused  0 refused !
: bad+ ( kind c-addr u -- ) type ."  after " lf-input-count . ." slots: " kind-name type cr 1 bads +! ;
: totals ( -- count fp ) lf-input-count lf-input-fingerprint ;
: starved ( kind -- )   \ the heap refuses its k-th request, k below 4
  totals 2>r 3 draw 1+ heap-refusals ! dup step 0 heap-refusals !
  lf-input-count 2r@ drop = if 1 refused +!
    dup own-facts @ outcome-invalid <> now @ outcome-full <> and if dup s" not full" bad+ then
    totals 2r@ d= 0= if dup s" changed" bad+ then
  then drop 2r> 2drop ;
: hurried ( kind -- ) 40 draw 1+ lf-check-budget step 20000000 lf-check-budget ;
: judged ( kind -- ) dup step dup as-alone? if drop else s" differs" bad+ then ;
: random-step ( -- )
  kinds# draw 8 draw case 0 of starved endof 1 of hurried endof >r judged r> endcase ;
learnt fresh
: run ( -- ) steps 0 do random-step kss-ready? 0= if leave then loop ;
run
steps . .( steps, ) refused @ . .( refused, ) lf-input-count . .( slots) cr
T{ bads @ kss-ready? lf-input-intact? refused @ 5 > -> 0 true true true }T
kss-close two-stage stage-free
bads @ [if] 1 (bye) [then]
.( session-random: all passed) cr
bye
