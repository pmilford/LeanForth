\ Unit tests of check --olean ... --session's words (src/cli/library.fs over
\ src/bridge/library-session.fs): on small module files (tests/bridge/fixtures: PlainModule
\ has one definition; Small*, made by tests/cli/olean-modules.lean, have axioms, theorems,
\ wrong ones and twins) the table, the totals, the refusals and the misuses, what the
\ caller's hook gets, a stop, and that a session broken by a check that threw ends the run
\ and accepts nothing more. tests/cli/test_olean.py runs the command itself, on
\ Init.Prelude too. Gforth 1.0 (>string-execute).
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
: small ( c-addr u -- code )   \ the module c-addr u of the fixtures in one session
  line{ s" check --session --lean-path tests/bridge/fixtures --olean" words+ arg+
  args! ['] cli-line >string-execute printed 2! ;
\ Five constants on an axiom outside the allowlist. SmallBoth: the twin of SmallTwo's
\ theorem stands for both, two wrong theorems are refused, what comes after is checked.
T{ s" SmallTwo" small s" 5 constants of 1 modules accepted in one session, 0 refused; 5 NOT" out?
   -> 0 true }T
T{ s" SmallBoth" small s" refused: bad: rejected (" out? s\" (it rests on bad)\n" out?
   s" 6 constants of 2 modules accepted in one session, 2 refused; 6 NOT PROVED" out?
   s" ; 1 theorems in two modules" out? -> 1 true true true true }T
\ Two constants of one name; an unsafe one used; a cycle.
T{ s" SmallClash" small s" error: module files: two constants named 'n', in SmallTwo and SmallClash"
   out? -> 2 true }T
T{ s" SmallUnsafe" small s" refused: user: the constant 'trick' is unsafe or partial" out?
   -> 4 true }T
T{ s" SmallCycle" small s" import cycle through SmallCycle" out? -> 4 true }T
\ --constants: no more than so many, and what is no number of them.
T{ s" check --olean SmallTwo --lean-path tests/bridge/fixtures --session --constants 3" run$
   s" 3 constants of 1 modules accepted" out? -> 0 true }T
: misused? ( c-addr u c-addr' u' -- code flag ) 2>r run$ 2r> out? ;
T{ s" check --olean A --lean-path x --session --constants 0" s" not a number of constants" misused?
   s" check --olean A --lean-path x --session --constants two" s" not a number of constants" misused?
   s" check --olean A --lean-path x --session --constants" s" --constants" misused?
   -> 4 true 4 true 4 true }T
T{ s" check --olean A --lean-path x --constants 5" s" --constants goes with --session" misused?
   s" check --session x.ndjson" s" --session goes with --olean" misused?
   s" check --olean A --lean-path x --session --json" s" --session goes without --json" misused?
   -> 4 true 4 true 4 true }T

\ The numbers of a line; a line that is due, and when the next is.
T{ 0 ls-tenths s" 0.0" compare  123 ls-tenths s" 12.3" compare -> 0 0 }T
variable last-seen
T{ 5 last-seen !  12 last-seen ls-since last-seen @ -> 7 12 }T
\ Memory that the host does not tell is 0.
T{ 5 true ls-or0 false ls-or0 -> 5 0 }T

bridge-open
lf-bridge-private order+
\ A refusal without a culprit names no other constant.
T{ lib-free s" a" dotted dup ' ls-over. >string-execute nip swap dec -> 0 }T
T{ ls-begun s" a" dotted 0 ls ls-resident ! dup ls-grown ls ls-jump-name @ over = swap dec
   ls ls-jump @ 0> 0 ls ls-jump-name ! -> true true }T
T{ ls-begun 0 ls ls-next ! ' ls-due >string-execute nip 0> ls ls-next @ -> true ls-every }T
: small-two ( -- c-addr u path-addr path-u ) s" SmallTwo" s" tests/bridge/fixtures" ;
variable told  variable refused#
: note ( name flag -- ) if 1 told +! else 1 refused# +! then drop ;
: run-with ( each -- outcome ) 0 told ! 0 refused# ! >r small-two r> lib-run ;
: stop-at-three ( name flag -- ) note told @ 3 = if lib-stop then ;
T{ ' stop-at-three run-with told @ refused# @ lib-broken? -> outcome-ok 3 0 false }T
T{ lib-free kss-open? mp-modules -> false 0 }T
\ Every slot of the session is a library slot.
: library-slots? ( -- flag )
  true lf-input-count kss-base# ?do i ks-library? and loop ;
T{ ' stop-at-three run-with library-slots? lib-free -> outcome-ok true }T
\ A check that threw: the next constant that needs the kernel is told as refused, and the
\ run ends.
variable at-break
: break-at-three ( name flag -- )
  note told @ 3 = refused# @ 0= and if true kss kss-broken ! cl-done at-break ! then ;
T{ ' break-at-three run-with ok? lib-broken? refused# @ cl-done at-break @ - lib-free
   -> false true 1 0 }T
\ The command says so, with the code of a fault.
: broken-run ( -- ) ls-begun ['] break-at-three run-with ls-ended lib-free ;
T{ 0 cli-worst ! ' broken-run >string-execute printed 2! cli-worst @
   s" error: a check failed inside; the session ended" out? -> exit-fault true }T
\ A run after a broken one starts afresh.
T{ ' stop-at-three run-with told @ lib-broken? lib-free -> outcome-ok 3 false }T
order-
bridge-close
bye
