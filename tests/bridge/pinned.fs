\ Unit tests of the bridge's rule that no other task runs while the kernel is at work (rt/tasks.fs's
\ unswitched around add-decl.fs's guarded, ask.fs's questioned and recheck.fs's recheck;
\ docs/development/BRIDGE.md, "No other task runs in a check"). A wait for a queued task, itself an
\ add, is planted at a call that the bridge makes to a Lean function inside a check. Asked of each
\ entry, first, that the task did not run (it is still queued, nothing of its declaration is known),
\ then that the alarm is set, also when the THROW was caught on its way; and of a task that a
\ promise freed in a check wakes, that it runs after it. The status that comes of the alarm is
\ tests/cli/elab.fs's. Lean's functions are doubles (module-double.fs).
include ../support/heap-watch.fs
include support.fs
require ../../src/bridge/recheck.fs
require ../../src/bridge/ask.fs
lf-rt-private order+ lf-bridge order+ lf-bridge-private order+
wordlist dup order+ set-current   \ the test's own names first
include module-double.fs
\ The local variables of a question: a List of LocalDecls, of which any name finds the first.
get-current lean-code set-current
: Lean.LocalContext.find? ( lctx id -- opt )
  dec dup scalar? if exit then dup hd dup inc option-some swap dec ;
set-current
bridge-bind

\ ---- The task, which adds `inner`, and the wait planted at a call of an import of the bridge.
variable base   variable queued   variable runs-before
variable planted   \ the import whose next call waits, or 0
variable passed    \ how many of its calls go by before that
: thm-of ( c-addr u -- decl ) A A all A 0 bv lam thm ;   \ : A -> A
: bad-of ( c-addr u -- decl ) A A 0 bv lam thm ;          \ the same value, of type A
: adds-inner ( w -- v ) drop base @ ref s" inner" thm-of add obj-tag box ;
: inner-task ( -- c ) ['] adds-inner 1 0 alloc-closure ;
: waits ( -- ) planted off  queued @ task-get drop ;
: called ( import -- )
  planted @ <> if exit then  passed @ if -1 passed +! else waits then ;
: planting ( xt import -- xt' )   \ xt after a look at whether to wait here
  >r >r :noname r> r> postpone literal postpone called compile, postpone ; ;
: watched ( import -- ) dup >body im-xt dup >r @ swap planting r> ! ;
' environment-find watched   ' environment-add watched   ' local-decl-find watched
' expr-mk-forall watched   ' module-index watched   ' to-kernel-env watched

\ ---- A run of xt with the wait at an import. The answers: what xt gave or its THROW, whether the
\ task is still queued and none ran, whether the alarm is set.
: fresh ( -- )
  recheck-free ks-close refusals-free  world{ true exported-pass
  0 box ax-A add took base !  false pin-broken !
  inner-task 0 box task-spawn queued !  task-runs @ runs-before ! ;
: untouched? ( -- flag ) 0 queue-at fifo-count 1 =  task-runs @ runs-before @ = and ;
: ran ( xt import -- code untouched? broken? )
  planted !  catch ?dup if >r clearstack r> then  untouched? pin-broken?
  planted off  passed off ;
: let-go ( -- ) queued @ task-get-own drop ;

init-task-manager
\ ---- An add: Lean's find? and its Environment's add. (As the code was before the rule, the
\ inner add ended this one with a fault, or it was refused under the inner one's name.)
: outer ( decl -- tag ) base @ ref swap add obj-tag ;
: good ( -- tag ) s" outer" thm-of outer ;   : bad ( -- tag ) s" wrong" bad-of outer ;
T{ fresh ' good 0 ran let-go -> 1 true false }T
T{ fresh ' good ' environment-find ran refusals let-go -> rt-internal-panic true true 0 }T
T{ fresh ' good ' environment-add ran let-go -> rt-internal-panic true true }T
T{ fresh ' bad ' environment-find ran refusals let-go -> rt-internal-panic true true 0 }T
\ The Environment of a refused add, freed with it, holds the last count of a promise whose sync
\ task adds: that runs afterwards, and the refusal keeps its name.
variable late   \ that sync task
: adds-late ( v w -- v' ) nip adds-inner ;
: promise-env ( -- env )   \ scan-env's Environment of tag 2: the promise, the constants
  io-promise-new dup io-promise-result-opt ['] adds-late 2 0 alloc-closure
  swap 0 box 1 io-map-task late !  base @ ref 2 ctor-2 ;
: refused-one ( -- n flag )   \ how many refusals, and whether the first is of `wrong`
  refusals dup if 0 refusal@ refusal-name @ s" wrong" nm name-eq 0<> else false then ;
\ (One whose exception, unlike those with terms, does not hold the Environment.)
: ill-of ( c-addr u -- decl ) A s" A" zero cst-u thm ;
T{ fresh promise-env s" wrong" ill-of add obj-tag  untouched? pin-broken? refused-one
   -> 0 true false 1 true }T
T{ late @ dup io-get-task-state swap task-get-own let-go refused-one -> 0 1 box 1 true }T
\ An exception with terms has the Environment, after the question for them too: the task runs
\ when the caller lets the exception go.
T{ fresh promise-env s" wrong" bad-of add  untouched? pin-broken? rot dec
   late @ io-get-task-state late @ task-get-own let-go -> true false 2 1 box }T

\ ---- A question: Lean's find? for a constant and for a local variable; and the reading back of
\ the answer, whose CATCH makes an answer of the THROW: the alarm alone tells of it.
: asked ( lctx e -- tag ) base @ ref -rot kernel-check obj-tag ;
: a-local ( -- lctx )
  s" h" nm s" h" nm 0 box -rot A 0 4 2 ctor-n 0 box list-cons ;
0 value lctx'   0 value term'
: asks ( -- tag ) lctx' ref term' ref asked ;
: question ( lctx e -- ) to term' to lctx' fresh  base @ file! ;
T{ 0 box A question ' asks 0 ran let-go -> 1 true false }T
T{ 0 box A question ' asks ' environment-find ran let-go -> rt-internal-panic true true }T
T{ a-local s" h" fv question ' asks ' local-decl-find ran let-go -> rt-internal-panic true true }T
T{ 0 box A 0 bv lam question ' asks ' expr-mk-forall ran let-go -> 0 true true }T

\ The Environment asked about is freed as the question ends, and with it a promise: the sync task
\ that it wakes is queued, as after an add.
: asks-promised ( -- tag ) promise-env 0 box A kernel-check obj-tag ;
T{ fresh  base @ file!  ' asks-promised 0 ran late @ io-get-task-state -> 1 true false 0 }T
T{ late @ task-get-own let-go -> 1 box }T

\ ---- What may wait is outside: toKernelEnv, whose task is another declaration's. A lock around it
\ too would refuse a right file.
T{ 0 box A question ' asks ' to-kernel-env ran let-go -> 1 false false }T
: elab-outer ( decl -- tag )
  base @ ref swap default-fuel box 0 box rot 0 box elab-add-decl obj-tag ;
: elab-good ( -- tag ) s" outer" thm-of elab-outer ;
T{ fresh ' elab-good ' to-kernel-env ran let-go -> 1 false false }T

\ ---- The second check: a module P whose theorem hidT the file sees as an axiom, and t of it.
\ The first check is over before the wait; the calls are find? and the one that only recheck.fs
\ makes, for a constant's module.
variable kenv'   0 file!
: with-P ( -- )
  recheck-free  world{  ax-A ci {: axiom-a :}  s" P" nm
  axiom-a ref  s" hidT" A 0 ax ci  2 md-part
  axiom-a  s" hidA" A 0 ax ci  s" hidT" A s" hidA" cst thm ci  3 md-part  module+ ;
: first-check ( -- )
  with-P  env @ ref s" t" A s" hidT" cst thm add took env !
  0 box env @ ref 0 box 0 box 0 box header' 2 6 0 ctor-n kenv' ! ;
: twice ( -- outcome ) kenv' @ dup recheck ;
: second ( import -- code untouched? broken? ) >r fresh first-check ['] twice r> ran ;
T{ 0 second let-go -> outcome-ok true false }T
\ It does not begin while a task still waits (one is made up here).
: with-waiter ( -- outcome ) 1 waiters ! twice ;
T{ fresh first-check ' with-waiter 0 ran 0 waiters ! let-go -> rt-internal-panic true true }T
T{ ' environment-find second let-go -> rt-internal-panic true true }T
T{ ' module-index second let-go -> rt-internal-panic true true }T
\ The last find? of all is one of units-checked, where the verdicts are made.
: finds# ( -- n )   \ how many find? a second check asks for
  fresh first-check  1000 passed !  ['] environment-find planted !
  twice drop  1000 passed @ -  planted off  let-go ;
T{ finds# 1- passed ! ' environment-find second let-go -> rt-internal-panic true true }T

fresh let-go recheck-free
finalize-task-manager
.( bridge/pinned: done) cr
bye
