\ Tests that the main context may move under the input's views and a
\ session (slice 6a1): lib/context.fs lets a declaration move it, so no
\ context record may keep an address inside the context. Found when
\ tests/front/instances.fs loaded a module with members after its input:
\ the name view kept its scratch tier's address, which then named the
\ freed old context, and the next store to grow took that block and
\ zeroed it; the view also took the tier for a session's. Here:
\ - a plain input: no address into the context; after a move the names
\   are still made and found, and no session is seen;
\ - an open session, ready, a set in use and a step added: no address
\   into the context either; after a move the input is not intact, every
\   add and set is invalid, nothing changed, and the session closes and
\   opens again and accepts the same step.
\ Test-only.
require ../../src/load/checker.fs
include ../support/tester.fs
include ../support/session-steps.fs
include ../support/context-move.fs
decimal
create plain-feed /feed allot  plain-feed /feed erase

\ ---- A plain input.
: two ( -- name ) 0 s" Two" lf-name-str drop ;
: fresh-name ( -- name flag ) two s" fresh" lf-name-str ;
T{ base-read two-stage plain-feed lf-feed -> outcome-ok outcome-ok }T
T{ self-addresses lf-name-sessioned? lf-name-tier lf-name-scratch = -> 0 false true }T
two constant two0   T{ fresh-name -> fresh-name }T   fresh-name drop constant fresh0
context-moved
T{ self-addresses lf-name-sessioned? lf-name-tier lf-name-scratch = -> 0 false true }T
T{ two fresh-name -> two0 fresh0 true }T
T{ lf-input-intact? -> false }T
lf-name-detach plain-feed feed-free

\ ---- A session.
T{ base-read session -> outcome-ok outcome-ok }T
T{ self-addresses lf-name-sessioned? -> 0 true }T
0 0 0 kss-set drop constant base-set
T{ s" c1" base-set add self-addresses -> 6 1 outcome-ok 0 }T
\ The session's own block holds one address in the context: the owner in
\ the feed's mark of the view's leaves, only compared, as the input's
\ marks' owners are, so a moved context fails closed.
: leaves-owner ( -- addr ) kss kss-feed feed-view-mark lf-tvmark-leaves ;
: context-cells ( addr u -- n )   \ cells that name a place in the context
  0 -rot bounds ?do i @ context-inside? - 1 cells +loop ;
T{ kss /kss context-cells leaves-owner /slab-mark context-cells -> 1 1 }T
context-moved
T{ self-addresses lf-input-intact? kss-open? kss-ready? -> 0 false true false }T
T{ s" c1" base-set add lf-input-count -> -1 0 outcome-invalid 7 }T
T{ 0 0 0 kss-set -> 0 outcome-invalid }T
base-set kss-set-free
kss-close
T{ kss-open? kss-base# lf-name-viewed? -> false 0 false }T
T{ base-read session -> outcome-ok outcome-ok }T
T{ s" c1" every add -> 6 1 outcome-ok }T
kss-close two-stage stage-free
.( context-move: all passed) cr
bye
