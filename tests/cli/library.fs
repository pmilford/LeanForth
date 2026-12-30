\ Unit tests of check --olean ... --session's words (src/cli/library.fs over
\ src/bridge/library-session.fs): on small module files (tests/bridge/fixtures: PlainModule
\ has one definition; Small*, made by tests/cli/olean-modules.lean, have axioms, theorems,
\ wrong ones and twins) the table, the totals, the refusals and the misuses, what the
\ caller's hook gets, a stop, and that a session broken by a check that threw ends the run
\ and accepts nothing more. tests/cli/test_olean.py runs the command itself, on
\ Init.Prelude too. Gforth 1.0 (>string-execute).
include ../support/tester.fs
include ../support/heap-watch.fs
include ../support/checks.fs
require ../support/capture.fs
require ../../src/load/olean.fs
include ../support/args.fs
require ../support/store-faults.fs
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
\ A theorem of two modules: the second proof is checked by itself, whatever it is.
: n+ ( c-addr u n -- c-addr' u' ) 0 <# #s #> s+ ;
: seconds? ( n1 n2 n3 -- flag )   \ so many with another proof, accepted, refused
  {: met right wrong :}  s" " met n+ s"  with another proof there: " s+ right n+
  s"  accepted, " s+ wrong n+ s"  refused" s+ out? ;
T{ s" SmallBoth" small 0 0 0 seconds? -> 1 true }T
T{ s" SmallSecond" small 1 1 0 seconds?
   s\" \ntwice (its proof in SmallSecond); NOT PROVED: depends on P, p2\n" out?
   s\" \ntwice; NOT PROVED: depends on P, p\n" out? s" refused: " out? -> 0 true true true false }T
T{ s" SmallWrong" small 1 0 1 seconds?
   s\" \nrefused: twice: its proof in the module SmallWrong is not accepted: rejected (" out?
   s\" \n7 constants of 2 modules accepted in one session, 0 refused; 7 NOT PROVED" out?
   -> 1 true true true }T
\ A proof that rests on its own name, at once, over two others, and by another second proof.
T{ s" SmallSelf" small 1 0 1 seconds?
   s\" \nrefused: twice: its proof in the module SmallSelf comes back to it\n" out? -> 1 true true }T
T{ s" SmallBack" small 1 0 1 seconds?
   s\" \nrefused: twice: its proof in the module SmallBack comes back to it\n" out? -> 1 true true }T
T{ s" SmallRound" small 2 0 2 seconds? s" refused: t1: its proof in the module SmallRound comes back" out?
   s" refused: t2: its proof in the module SmallRound comes back" out? -> 1 true true true }T
\ A ring of three: each way back is asked anew, whatever the one before went through.
T{ s" SmallRing" small 3 0 3 seconds? s" refused: twice: its proof in the module SmallRing comes back" out?
   s" refused: h1: its proof in the module SmallRing comes back" out?
   s" refused: h2: its proof in the module SmallRing comes back" out? -> 1 true true true true }T
\ By theorems that both modules have word for word: they mean this module's `twice` here. In
\ one step, and over two new ones and two of those. No axioms are told of the refused proof.
T{ s" SmallLoop" small 1 0 1 seconds? s" ; 3 theorems in two modules" out?
   s\" \nrefused: twice: its proof in the module SmallLoop comes back to it\n" out?
   s" twice (its proof in" out? -> 1 true true true false }T
T{ s" SmallLong" small 1 0 1 seconds?
   s\" \nrefused: twice: its proof in the module SmallLong comes back to it\n" out?
   s" twice (its proof in" out? -> 1 true true false }T
\ ... and one over which they stand, that does not come back, is right.
T{ s" SmallThrough" small 1 1 0 seconds?
   s\" \ntwice (its proof in SmallThrough); NOT PROVED: depends on P, p2\n" out?
   s\" \nafter; NOT PROVED: depends on P, p\n" out? s" comes back" out? -> 0 true true true false }T
\ One over the other's, in the wrong order; a right one of a theorem whose first is refused.
T{ s" SmallRight" small 3 3 0 seconds?
   s\" \nt1 (its proof in SmallRight); NOT PROVED: depends on P, p2\n" out?
   s\" \nt3 (its proof in SmallRight); NOT PROVED: depends on P, p\n" out? s" comes back" out?
   -> 1 true true true false }T
\ One that needs a refused theorem.
T{ s" SmallOnBad" small 2 1 1 seconds? s" refused: t1: rejected (" out? s" (it rests on bad)" out?
   -> 1 true true true }T
\ A refused theorem word for word again stands for nothing: what rests on it is refused.
T{ s" SmallAgain" small 2 1 1 seconds? s" refused: t2: rejected (it rests on t3)" out? -> 1 true true }T
\ Stopped before the second proofs: said. Strict axioms ask theirs too.
T{ s" check --olean SmallSecond --lean-path tests/bridge/fixtures --session --constants 6" run$
   1 0 0 seconds?
   s\" not checked: 1 constants of the modules read and 1 second proofs\n" out? -> 0 true true }T
T{ s" check --olean SmallSecond --lean-path tests/bridge/fixtures --session --strict-axioms" run$ -> 6 }T
\ Stopped at the last constant: the second proofs alone are left, and that is said.
T{ s" check --olean SmallSecond --lean-path tests/bridge/fixtures --session --constants 7" run$
   s\" \nPARTIAL: stopped at --constants 7; not checked: 0 constants of the modules read and 1 second" out?
   -> 0 true }T
\ A constant that its type's block does not have was never given to the kernel: refused, as
\ without --session; so is what rests on it, though it is met first. What the kernel
\ accepted is counted, no more.
T{ s" SmallStray" small
   s" refused: strayCtor: the constant 'strayCtor' was not written" out?
   s" refused: strayRec: the constant 'strayRec' was not written" out?
   s" refused: noBlock: the constant 'noBlock' was not written" out?
   s" refused: noType: unknown constant 'Missing'" out?  s" refused: lost: " out?
   -> 4 true true true true true }T
T{ s" refused: useStray: the constant 'strayCtor' was not written (it rests on strayCtor)" out?
   s\" \n5 constants of 1 modules accepted in one session, 6 refused; 1 NOT PROVED" out?
   s" PARTIAL" out? -> true true false }T
\ A bad block that names another block's type as its own (lost, met between True and
\ True.intro) is refused; the constants the kernel had accepted stay so, and what rests on
\ them is checked. Cut there, the run counts all it did not check.
T{ s" SmallMid" small s" refused: lost: " out? s" refused: wrong: rejected" out?
   s" refused: True" out? s" refused: right" out?
   s\" \n8 constants of 1 modules accepted in one session, 2 refused; 2 NOT PROVED" out?
   s" PARTIAL" out? -> 4 true true false false true false }T
T{ s" check --olean SmallMid --lean-path tests/bridge/fixtures --session --constants 6" run$
   s\" \n6 constants of 1 modules accepted in one session, 1 refused; 1 NOT PROVED" out?
   s\" \nPARTIAL: stopped at --constants 6; not checked: 3 constants of the modules read\n" out?
   -> 4 true true }T
\ A type that the kernel accepts with a warning only is refused, with what rests on it; it is
\ not among the accepted, nor named as not proved.
T{ s" SmallWarn" small s" refused: W: the kernel accepts it with a warning only" out?
   s" refused: W.rec: " out? s" refused: useW: " out? s\" \nW; NOT PROVED" out?
   s\" \n3 constants of 1 modules accepted in one session, 4 refused; 3 NOT PROVED" out?
   -> 1 true true true false true }T
\ A proved constant has no line.
T{ s" PlainModule" small s\" \nlargest growth of memory at one constant: " out? drop
   printed 2@ s\" \n1 constants" search nip nip
   printed 2@ s" ; NOT PROVED" search nip nip
   s" SmallStray" small drop s\" \nTrue\n" out? s\" \nright\n" out? -> 0 true false false false }T
\ Each constant that is not proved is named, with its axioms, as check names it.
T{ s" SmallTwo" small s\" \nP; NOT PROVED: depends on P\n" out?
   s\" \ntwice; NOT PROVED: depends on P, p\n" out? -> 0 true true }T
\ Two constants of one name; an unsafe one used; a cycle.
T{ s" SmallClash" small s" error: module files: two constants named 'n', in SmallTwo and SmallClash"
   out? s\" \nPARTIAL: ended early; not checked: 0 constants of the modules read, and all that" out?
   -> 2 true true }T
\ A module whose index is refused after some of its constants were met: those are counted.
T{ s" SmallClashLate" small s\" \nPARTIAL: ended early; not checked: 2 constants of the modules read, and all that" out?
   -> 2 true }T
T{ s" SmallUnsafe" small s" refused: user: the constant 'trick' is unsafe or partial" out?
   s\" \nleft out: 1 unsafe or partial constants, not checked: 0 partial definitions, 0 unsafe" out?
   s" 1 unsafe axioms" out? s" PARTIAL" out? -> 4 true true true false }T
T{ s" SmallCycle" small s" import cycle through SmallCycle" out? -> 4 true }T
\ --constants: no more than so many, and what is no number of them.
T{ s" check --olean SmallTwo --lean-path tests/bridge/fixtures --session --constants 3" run$
   s" 3 constants of 1 modules accepted" out?
   s\" \nPARTIAL: stopped at --constants 3; not checked: 2 constants of the modules read\n" out?
   -> 0 true true }T
\ Stopped before the last module: more come after. Stopped where nothing was left: whole.
T{ s" check --olean SmallBoth --lean-path tests/bridge/fixtures --session --constants 2" run$
   s" not checked: 3 constants of the modules read, and all that come after them" out? -> 0 true }T
T{ s" check --olean SmallTwo --lean-path tests/bridge/fixtures --session --constants 5" run$
   s" PARTIAL" out? -> 0 false }T
: misused? ( c-addr u c-addr' u' -- code flag ) 2>r run$ 2r> out? ;
T{ s" check --olean A --lean-path x --session --constants 0" s" not a number of constants" misused?
   s" check --olean A --lean-path x --session --constants two" s" not a number of constants" misused?
   s" check --olean A --lean-path x --session --constants" s" --constants" misused?
   -> 4 true 4 true 4 true }T
T{ s" check --olean A --lean-path x --constants 5" s" --constants goes with --session" misused?
   s" check --session x.ndjson" s" --session goes with --olean" misused?
   s" check --olean A --lean-path x --session --json" s" --session goes without --json" misused?
   -> 4 true 4 true 4 true }T
T{ s" check --olean A --lean-path x --session --resources" s" --jobs, --resources and --fuel" misused?
   -> 4 true }T

\ The numbers of a line; a line that is due, and when the next is.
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
: note-run ( -- outcome ) ['] note run-with ;
: stop-at-three ( name flag -- ) note told @ 3 = if lib-stop then ;
T{ ' stop-at-three run-with told @ refused# @ lib-broken? -> outcome-ok 3 0 false }T
T{ lib-free kss-open? mp-modules -> false 0 }T
\ Every slot of the session is a library slot.
: library-slots? ( -- flag )
  true lf-input-count kss-base# ?do i ks-library? and loop ;
T{ ' stop-at-three run-with library-slots? lib-free -> outcome-ok true }T
\ Each constant once, by its name; what the kernel accepted, what was not checked.
T{ ' note run-with told @ refused# @ ks-accepted# lib-unchecked# lib-unread? lib-free
   -> outcome-ok 5 0 5 0 false }T
T{ ' stop-at-three run-with ks-accepted# lib-unchecked# lib-unread? lib-free
   -> outcome-ok 3 2 false }T
: both-with ( each -- outcome )
  0 told ! 0 refused# ! >r s" SmallBoth" s" tests/bridge/fixtures" r> lib-run ;
T{ ' note both-with told @ refused# @ lib-refused# ks-accepted# lib-unchecked# lib-free
   -> outcome-ok 6 2 2 6 0 }T
T{ s" SmallUnsafe" s" tests/bridge/fixtures" ' note lib-run lib-left left# lib-left left-partial @
   lib-unchecked# lib-free -> outcome-ok 1 0 0 }T
\ An unsafe constant is never told, neither as accepted nor as refused.
variable trick-told
: trick-watch ( name flag -- )
  drop s" trick" dotted tuck name-eq if true trick-told ! then dec ;
T{ false trick-told ! s" SmallUnsafe" s" tests/bridge/fixtures" ' trick-watch lib-run trick-told @
   lib-free -> outcome-ok false }T
\ A constant whose mark says it was met, though it was never given to the kernel (no module
\ does this): refused, not told as accepted. One whose mark says it was written (the
\ closure's own mark and count): told so, but the kernel's count lacks it, so the counts do
\ not add up, and the command gives no totals but that, with the code of a fault.
: on-n ( xt -- ) s" n" dotted tuck mp-found swap execute dec ;   \ xt ( cinfo -- )
: spoiling ( name flag xt -- ) >r note r> told @ 3 = if on-n else drop then ;
: met-n ( name flag -- ) ['] met! spoiling ;
: held-n ( name flag -- ) ['] written! spoiling ;
T{ ' met-n run-with told @ refused# @ ks-accepted# lib-unchecked# lib-free
   -> outcome-ok 4 1 4 0 }T
T{ ' held-n run-with told @ refused# @ ks-accepted# lib-unchecked# lib-balanced? lib-free
   -> outcome-ok 5 0 4 0 false }T
: held-run ( -- ) ls-begun ['] held-n run-with ls-ended lib-free ;
T{ 0 cli-worst ! ' held-run >string-execute printed 2! cli-worst @
   s\" \nerror: internal fault: the counts do not add up: 4 accepted, 0 refused, 0 left out, 0 not checked, of 5 constants met\n" out?
   s" constants of 1 modules accepted" out? s" PARTIAL" out? -> exit-fault true false false }T
\ Each request for memory refused in turn: a run that ends told as many accepted as the
\ kernel accepted, and accounts for all five; ok only when none was left unchecked. (The
\ runtime's own refusals throw, as Lean's do.) A session that does not open refuses no
\ constant.
variable unopened
: unopened? ( -- flag ) kss-open? 0= dup if 1 unopened +! then ;
: accounted? ( outcome -- flag )
  ok? 0= lib-unchecked# 0= or  told @ ks-accepted# = and
  told @ refused# @ + lib-unchecked# + 5 = and  lib-balanced? and
  unopened? if refused# @ 0= and then ;
0 unopened !
T{ ' note-run ' accounted? -4310 heap-throw-sweep swap 0> unopened @ 0> lib-free -> 0 true true }T
\ A name that no module has stands for no place.
T{ ' note run-with s" nowhere" dotted dup 0 0 placed-at? swap dec lib-free -> outcome-ok false }T
\ The clocks of a step: each part has time of its own after a run, and only then.
: clocked? ( part -- flag ) step-time 0> ;
T{ steps-on step-write clocked? step-set clocked? step-check clocked? -> false false false }T
: unwatched ( name flag -- ) 2drop ;
T{ steps-on ' unwatched both-with step-write clocked? step-set clocked? step-check clocked? lib-free
   -> outcome-ok true true true }T
\ A check that threw: the next constant that needs the kernel is told as refused, and the
\ run ends.
variable at-break
: break-at-three ( name flag -- )
  note told @ 3 = refused# @ 0= and if true kss kss-broken ! cl-done at-break ! then ;
T{ ' break-at-three run-with ok? lib-broken? refused# @ cl-done at-break @ - lib-free
   -> false true 1 0 }T
\ Stopped at a refused constant: one met with it (strayCtor) is still told as refused, not
\ counted as not checked. Broken inside a block: its constants the kernel accepted are not
\ counted as not checked either.
: fixture-run ( c-addr u each -- outcome )
  0 told ! 0 refused# ! >r s" tests/bridge/fixtures" r> lib-run ;
: stop-at-refused ( name flag -- ) dup 0= if lib-stop then note ;
T{ s" SmallStray" ' stop-at-refused fixture-run refused# @ ks-accepted# lib-unchecked# lib-balanced?
   lib-free -> outcome-ok 2 4 5 true }T
T{ s" SmallMid" ' break-at-three fixture-run ok? refused# @ ks-accepted# lib-unchecked# lib-balanced?
   lib-free -> false 1 5 4 true }T
\ Broken after a module's last constant: its second proofs are not checked, and not told.
: break-at-last ( name flag -- ) note told @ 7 = if true kss kss-broken ! then ;
T{ s" SmallSecond" ' break-at-last fixture-run drop lib-broken? seconds-met# seconds-judged#
   refused# @ lib-free seconds-met# -> true 1 0 0 0 }T
\ Broken at a refused second proof (the third refusal): the other one is not told.
: break-at-second ( name flag -- ) note refused# @ 3 = if true kss kss-broken ! then ;
T{ s" SmallOnBad" ' break-at-second fixture-run drop seconds-met# seconds-judged# seconds-refused#
   refused# @ lib-free -> 2 1 1 3 }T
\ Accepted slots whose axioms cannot be read (the input or the environment broken) are a
\ fault, before the view and in it: never "0 NOT PROVED".
: pool-flip ( -- ) lf-env lf-env-pool seal-flip ;
: with-small ( xt -- code n )   \ xt's THROW code, and how many constants it counted
  s" SmallTwo" ['] note fixture-run drop  0 cli-not-proved !
  catch cli-not-proved @ lf-env-clear lib-free ;
: axioms-broken ( -- ) term-seal-flip ['] ls-axioms catch term-seal-flip throw ;
: slot-broken ( -- )
  lf-env-view drop pool-flip ['] ls-slots-axioms catch pool-flip throw ;
T{ ' axioms-broken with-small  ' slot-broken with-small -> axioms-unread 0 axioms-unread 0 }T
\ The command says so, with the code of a fault.
: broken-run ( -- ) ls-begun ['] break-at-three run-with ls-ended lib-free ;
T{ 0 cli-worst ! ' broken-run >string-execute printed 2! cli-worst @
   s" error: a check failed inside; the session ended" out? -> exit-fault true }T
\ A check that did not look at a module file has no verdict, whatever its code was.
lf-rt-private order+
T{ 1 kn kn-believed +!  0 cli-worst ! ' ?all-walked 0 swap >string-execute printed 2!
   cli-worst @  kn kn-believed off
   s" error: internal fault: a module file was not looked at" out? -> exit-fault exit-fault true }T
T{ 7 ?all-walked -> 7 }T
order-
\ A run after a broken one starts afresh.
T{ ' stop-at-three run-with told @ lib-broken? lib-free -> outcome-ok 3 false }T
order-
bridge-close
bye
