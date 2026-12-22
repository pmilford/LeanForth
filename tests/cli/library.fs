\ Unit tests of check --olean ... --session's words (src/cli/library.fs over
\ src/bridge/library-session.fs): on the module file of one definition
\ (tests/bridge/fixtures/PlainModule.olean) the table, the totals and the refusals; on
\ pinned Lean's Init.Prelude (LF_LEAN_LIB, its lib/lean) what the caller's hook gets, a stop,
\ and that a session broken by a check that threw ends the run and accepts nothing more.
\ tests/cli/test_olean.py runs the command itself, on made modules too. Gforth 1.0
\ (>string-execute).
include ../support/tester.fs
include ../support/checks.fs
require ../support/capture.fs
require ../../src/load/olean.fs
include ../support/args.fs
decimal

2variable printed
: run$ ( c-addr u -- code ) line{ words+ args! ['] cli-line >string-execute printed 2! ;
: out? ( c-addr u -- flag ) printed 2@ 2swap search nip nip ;
T{ s" check --olean PlainModule --lean-path tests/bridge/fixtures --session" run$ -> 0 }T
T{ s\" \n         1         1 " out?
   s" 1 constants of 1 modules accepted in one session, 0 refused; 0 NOT PROVED" out?
   -> true true }T
T{ s" check --olean No.Such --lean-path tests/bridge/fixtures --session" run$
   s" error: module files: object file" out? s" 0 constants of 0 modules" out? -> 4 true true }T
T{ s" check --olean A..B --lean-path tests/bridge/fixtures --session" run$
   s" ill-formed import" out? -> 4 true }T

\ The numbers of a line.
T{ 0 ls-tenths s" 0.0" compare  123 ls-tenths s" 12.3" compare -> 0 0 }T
variable last-seen
T{ 5 last-seen !  12 last-seen ls-since last-seen @ -> 7 12 }T

bridge-open
lf-bridge-private order+
T{ ls-begun s" a" dotted 0 ls ls-resident ! dup ls-grown ls ls-jump-name @ over = swap dec
   ls ls-jump @ 0> 0 ls ls-jump-name ! -> true true }T
: prelude ( -- c-addr u path-addr path-u ) s" Init.Prelude" s" LF_LEAN_LIB" getenv ;
variable told  variable refused#
: note ( name flag -- ) if 1 told +! else 1 refused# +! then drop ;
: run-with ( each -- outcome ) 0 told ! 0 refused# ! >r prelude r> lib-run ;
: stop-at-ten ( name flag -- ) note told @ 10 = if lib-stop then ;
T{ ' stop-at-ten run-with told @ refused# @ lib-broken? -> outcome-ok 10 0 false }T
T{ lib-free kss-open? mp-modules -> false 0 }T
\ Every slot is a library slot.
: library-slots? ( -- flag )
  true lf-input-count 0 ?do i ks-library? and loop ;
T{ ' stop-at-ten run-with library-slots? lib-free -> outcome-ok true }T
\ A check that threw: the next constant that needs the kernel is told as refused, and the
\ run ends.
variable at-break
: break-at-ten ( name flag -- )
  note told @ 10 = refused# @ 0= and if true kss kss-broken ! cl-done at-break ! then ;
T{ ' break-at-ten run-with ok? lib-broken? refused# @ cl-done at-break @ - lib-free
   -> false true 1 0 }T
\ A run after a broken one starts afresh.
T{ ' stop-at-ten run-with told @ lib-broken? lib-free -> outcome-ok 10 false }T
order-
bridge-close
bye
