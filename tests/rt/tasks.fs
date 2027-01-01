\ Unit tests of src/rt/tasks.fs (Lean's tasks on one thread), loaded with the runtime's
\ checks on (lf-rt-check: a freed object is poisoned, tag 255), in the classes of
\ docs/development/TEST_COVERAGE_REVIEW.md. Interfaces: the public and private words,
\ the header's example, stack effects (rs-checked). Without a task manager every task is
\ finished at once, as Lean's; with one: a spawned task queued by priority (FIFO within
\ one, the highest first), run when a waiter demands it (the task itself, or the one it
\ waits for); map and bind waiting, woken when their task finishes, a sync one run at
\ once by the thread that finishes it; bind's inner task waited for; waitAny's first
\ finished task in list order; the task states; cancel and its propagation; the shutdown
\ draining every queue; heartbeats per worker. Refusals: a wait no work can end (a
\ deadlock), a queue the heap cannot grow. Resources: a task let go
\ before it runs deleted and freed when its queue reaches it, never run; one that keeps
\ itself alive (IO.asTask) run and freed. State: two contexts with queues of their own.
\ Against pinned Lean: tests/il/fixtures/Tasks.lean (tests/il/run-fixtures.py).
include ../support/tester.fs
include ../support/checks.fs
include ../support/heap-watch.fs
: lf-rt-check ( -- ) ;
require ../../src/rt/tasks.fs
lf-rt order+ lf-rt-private order+

: refused ( i*x xt -- code ) catch >r depth 0 ?do drop loop r> ;
: leaf ( -- o ) 0 0 0 alloc-ctor ;
: dead? ( o -- flag ) ptr-tag tag-reserved = ;
: c1 ( xt -- c ) 1 0 alloc-closure ;
: c2 ( xt -- c ) 2 0 alloc-closure ;
: add1 ( x -- y ) unbox 1+ box ;
: add1-io ( x w -- y ) drop add1 ;
: to-task ( x -- t ) add1 task-pure ;
: to-task-io ( x w -- t ) drop to-task ;
: list2 ( t1 t2 -- list ) 0 box list-cons list-cons ;
\ The tasks run, in order: each logs its number.
create log 64 cells allot   variable log#
: log-clear ( -- ) 0 log# ! ;
: logged ( n -- ) log# @ cells log + ! 1 log# +! ;
: log@ ( -- n1 .. nk ) log# @ 0 ?do i cells log + @ loop ;
: marked ( bid w -- bid ) drop dup unbox logged ;
: mark ( id -- c ) box ['] marked 2 fixed-1 ;   \ a closure that logs id, answers it boxed
: spawned ( id prio -- t ) >r mark r> box task-spawn ;
: queued# ( level -- n ) queue-at fifo-count ;
: waiting? ( t -- flag ) imp dup if imp-closure @ 0<> then ;
: public? ( addr u -- flag ) lf-rt search-wordlist dup if nip then 0<> ;
0 value ta   0 value tb   0 value other
variable effect

\ ---- The interface: Lean's words public, the scheduler's private (ADR 0010).
T{ s" task-spawn" public? s" task-map" public? s" task-bind" public? s" io-wait-any" public?
   -> true true true true }T
T{ s" init-task-manager" public? s" finalize-task-manager" public? s" task-resolve" public?
   -> true true true }T
T{ s" demand" public? s" alloc-task" public? s" drain" public? s" task-spawn-core" public?
   -> false false false false }T
T{ task-manager @ current-task @ 0 queued# 9 queued# -> tm-none 0 0 0 }T
T{ 0 box prio-level 8 box prio-level 9 box prio-level 100 box prio-level -> 0 8 9 9 }T
T{ $ffffffff box prio-level $100000003 box prio-level $fffffffe box prio-level
   -> sync-prio 3 9 }T   \ cast to unsigned, as Lean passes it (review tr-p3b L1)
T{ leaf dup prio-level swap dec 1 box 1 map-prio 1 box 0 map-prio -> 9 sync-prio 1 }T

\ ---- No task manager (the initialisers' time): every task finished at once.
T{ 3 box task-pure dup ptr-tag over io-get-task-state rot task-get -> tag-task 2 3 box }T
T{ ' add1 c1 0 box task-spawn dup imp swap task-get -> 0 1 box }T   \ run on box 0, as Unit
T{ ' add1 c1 4 box task-pure 0 box 0 task-map task-get -> 5 box }T
T{ 4 box task-pure ' to-task c1 0 box 0 task-bind task-get -> 5 box }T
T{ ' add1 c1 0 box io-as-task task-get -> 1 box }T   \ run on the world, box 0
T{ ' add1-io c2 6 box task-pure 0 box 0 io-map-task task-get -> 7 box }T
T{ 6 box task-pure ' to-task-io c2 0 box 0 io-bind-task task-get -> 7 box }T
T{ leaf dup task-pure io-wait = 8 box task-pure 0 box list-cons io-wait-any -> true 8 box }T
T{ 1 box task-pure dup io-cancel swap task-get io-check-canceled -> 0 box 1 box 0 }T
T{ leaf dup task-pure io-wait drop rc@ -> 1 }T   \ the value outlives its task
T{ finalize-task-manager task-manager @ -> tm-none }T   \ none to finalize

init-task-manager
\ ---- Spawn queues the task; a wait runs it.
T{ log-clear 1 0 spawned to ta ta waiting? 0 queued# log# @ ta rc@ -> true 1 0 1 }T
T{ ta task-get-own 0 queued# log@ -> 1 box 0 1 }T
\ Priorities: the highest level first (dedicated, 9 and above, the highest), FIFO in one.
: five ( -- t1 .. t5 ) 1 0 spawned 2 0 spawned 3 5 spawned 4 9 spawned 5 100 spawned ;
: decs ( x1 .. xn n -- ) 0 ?do dec loop ;
: five-run ( -- n9 n5 n0 ) five 9 queued# 5 queued# 0 queued# 2>r >r drain 5 decs r> 2r> ;
T{ log-clear five-run log@ -> 2 1 2 4 5 3 1 2 }T
\ A waiter runs the task it waits for first, not the queue's head.
T{ log-clear 1 0 spawned to ta 2 0 spawned to tb tb task-get-own log@ 0 queued#
   -> 2 box 2 1 }T
T{ ta task-get-own log@ 0 queued# -> 1 box 2 1 0 }T

\ A task begins with the mark of the one that made it, and what it sets is its own and that
\ of those it makes, not its maker's.
: marks ( w -- x ) drop task-mark @ logged  0 box ;
: marks-own ( w -- x )
  drop task-mark @ logged  7 task-mark !  ['] marks c1 0 box task-spawn ;
T{ 5 task-mark !  log-clear  ' marks-own c1 0 box task-spawn to ta  6 task-mark !
   ' marks c1 0 box task-spawn to tb  drain  task-mark @  log@  0 task-mark !
   ta task-get-own dec  tb task-get-own -> 6 5 6 7 0 box }T

\ ---- map: waiting for its task, woken (queued) when it finishes.
T{ 7 0 spawned to ta ' add1 c1 ta dup inc 0 box 0 task-map to tb
   tb waiting? tb imp imp-dep @ ta = ta imp imp-head-dep @ tb = -> true true true }T
T{ tb task-get-own ta finished? 0 queued# -> 8 box true 0 }T
T{ ta task-get-own -> 7 box }T
\ sync: run by the one that finishes the task, at once.
T{ 7 0 spawned to ta ' add1 c1 ta dup inc 0 box 1 task-map to tb
   tb imp imp-prio @ ta task-get-own tb finished? tb task-get-own -> sync-prio 7 box true 8 box }T
\ Of a finished task: sync at once, else queued.
T{ ' add1 c1 4 box task-pure 0 box 1 task-map dup imp swap task-get-own -> 0 5 box }T
T{ ' add1 c1 4 box task-pure 0 box 0 task-map dup waiting? 0 queued# rot task-get-own
   0 queued# -> true 1 5 box 0 }T
\ Tasks waiting for one task: woken newest first, as Lean's list of dependents.
: logged-value ( x -- x ) dup unbox logged ;
T{ log-clear 0 0 spawned to ta  ' logged-value c1 ta dup inc 0 box 1 task-map
   ' add1 c1 ta dup inc 0 box 1 task-map  ' logged-value c1 swap 0 box 1 task-map
   ta task-get-own drop task-get-own swap task-get-own log@ -> 1 box 0 box 0 1 0 }T

\ ---- bind: the inner task waited for.
: add1-of ( v w -- y ) drop add1 ;
: add1-later ( v -- t ) ['] add1-of 2 fixed-1 0 box task-spawn ;
T{ 1 0 spawned ' add1-later c1 0 box 0 task-bind task-get-own 0 queued# -> 2 box 0 }T
T{ 4 box task-pure ' to-task c1 0 box 0 task-bind task-get-own -> 5 box }T
: binds ( t n -- t' ) 0 ?do ['] add1-later c1 0 box 0 task-bind loop ;
T{ 0 0 spawned 5 binds task-get-own 0 queued# -> 5 box 0 }T
T{ 4 box task-pure ' to-task-io c2 0 box 0 io-bind-task task-get-own -> 5 box }T
: later-io ( v w -- t ) drop add1-later ;
T{ 1 0 spawned ' later-io c2 0 box 0 io-bind-task task-get-own 0 queued# -> 2 box 0 }T
\ bind sync of a finished task: at once.
T{ 4 box task-pure ' to-task c1 0 box 1 task-bind dup imp swap task-get-own -> 0 5 box }T

\ ---- Tasks let go before they run.
: set-effect ( w -- v ) drop 1 effect +! 3 box ;
\ Spawned: deleted and canceled, its closure freed, never run; freed when its queue
\ reaches it.
T{ 0 effect ! ' set-effect c1 0 box task-spawn to ta ta imp imp-closure @ to tb ta dec
   ta imp imp-deleted @ ta imp imp-canceled @ ta imp imp-closure @ tb dead?
   -> true true 0 true }T
T{ drain effect @ ta dead? 0 queued# -> 0 true 0 }T
\ IO.asTask keeps itself alive: run, its value let go, freed.
T{ 0 effect ! ' set-effect c1 0 box io-as-task to ta ta rc@ ta dec ta rc@ -> 2 1 }T
T{ drain effect @ ta dead? -> 1 true }T
\ A dependent let go is freed when its task finishes, never run.
: add1-count ( x -- y ) 1 effect +! add1 ;
T{ 0 effect ! 1 0 spawned to ta ' add1-count c1 ta dup inc 0 box 0 task-map to tb
   tb dec tb imp imp-deleted @ -> true }T
T{ ta task-get-own effect @ tb dead? 0 queued# -> 1 box 0 true 0 }T
\ The dependent held the last count of its task: both deleted, it freed with the task's
\ deactivation, the task when its queue reaches it.
T{ 1 0 spawned to ta ' add1 c1 ta 0 box 0 task-map to tb tb dec
   ta imp imp-deleted @ tb dead? -> true true }T
T{ drain ta dead? 0 queued# -> true 0 }T
\ A task that lets go of itself while it runs: its value let go, the task freed.
: self-drop ( w -- v ) drop ta dec leaf dup to tb ;
T{ ' self-drop c1 0 box task-spawn to ta drain ta dead? tb dead? -> true true }T
\ A bind let go while it runs, its inner task not finished: freed, the inner task too.
: drop-outer ( v -- t ) drop ta dec 9 0 spawned ;
T{ 1 0 spawned ' drop-outer c1 0 box 0 task-bind to ta drain ta dead? 0 queued# -> true 0 }T

\ ---- waitAny: the first finished task in list order; else work for the list's tasks,
\ the first that can be demanded first.
T{ promised-task to ta ta dup inc 5 box task-pure list2 dup io-wait-any swap dec -> 5 box }T
T{ log-clear 1 0 spawned 2 0 spawned list2 dup io-wait-any swap dec drain log@ -> 1 box 1 }T
T{ log-clear ta dup inc 3 0 spawned list2 dup io-wait-any swap dec log@ -> 3 box 3 }T
T{ ta dup inc 0 box list-cons ' io-wait-any refused -> rt-deadlock }T  \ no work: deadlock
T{ 9 box ta task-resolve 8 box ta task-resolve ta task-get-own -> 9 box }T  \ the first kept

\ ---- Standard streams: a task run inside a wait has its own, as Lean's worker threads
\ (io.cpp: per thread); the waiter's come back, also after a THROW, and what the task got
\ or set is let go. The hook's stream here is a new object.
: new-stream ( h -- stream ) drop leaf ;
lf-rt-hooks >order ' new-stream is stream-of-handle previous
0 value redirected   0 value met   0 value left-set
: out-in-task ( w -- x ) drop get-stdout to met 0 box ;
: set-in-task ( w -- x )
  drop leaf dup to left-set dup inc get-set-stdout dec 0 box ;
: throws-in-task ( w -- ) drop get-stderr dec -7 throw ;
: in-waiter ( xt -- code )   \ the streams set by the waiter, and a task of xt waited for
  leaf to redirected redirected dup inc get-set-stdout dec
  c1 0 box task-spawn ['] task-get catch nip ;
: waiter-out? ( -- flag ) get-stdout dup dec redirected = ;
T{ ' out-in-task in-waiter drop met redirected = waiter-out? met rc@ -> false true 1 }T
T{ ' set-in-task in-waiter drop waiter-out? left-set rc@ -> true 1 }T
T{ ' throws-in-task in-waiter waiter-out? -> -7 true }T

\ ---- IO.getTaskState: 0 waiting, 1 running or a promise's, 2 finished (a step only after
\ look-patience looks at unfinished tasks with no task run since).
T{ promised-task to ta ta io-get-task-state ' add1 c1 ta dup inc 0 box 0 task-map
   dup io-get-task-state swap dec -> 1 0 }T
T{ 2 box ta task-resolve ta io-get-task-state ta dec -> 2 }T
: own-state ( w -- v ) drop ta io-get-task-state box ;
T{ ' own-state c1 0 box task-spawn to ta ta io-get-task-state ta task-get-own -> 0 1 box }T
\ Review tr-p3c M1: a look only reads until look-patience (16) looks at unfinished tasks, of
\ any task, with no task run since; the 16th runs one step; a task run starts the count.
: looks ( t n -- ) 0 ?do dup io-get-task-state drop loop drop ;
: count-again ( -- ) 9 0 spawned task-get-own drop log-clear ;   \ a task run: from 0
T{ count-again 1 0 spawned to ta ta 15 looks log# @ ta io-get-task-state log@ -> 0 2 1 }T
T{ ta dec count-again 1 0 spawned to ta 2 0 spawned to tb ta 8 looks tb 7 looks log# @
   tb io-get-task-state log@ -> 0 2 2 }T   \ looks at two tasks count together
T{ count-again ta 15 looks count-again ta io-get-task-state log# @ -> 0 0 }T   \ count again
T{ ta task-get-own tb dec -> 1 box }T
\ The review's alternating poll: a loop that looks at two tasks in turn until both have
\ finished ends (tr-p3b's second-look rule never stepped it).
: both-done? ( -- flag ) ta io-get-task-state 2 = tb io-get-task-state 2 = and ;
: poll-both ( -- rounds ) 0 begin dup 100 < while both-done? if exit then 1+ repeat ;
T{ count-again 1 0 spawned to ta 2 0 spawned to tb poll-both 100 < ta task-get-own
   tb task-get-own -> true 1 box 2 box }T
\ The task looked at waits for a promise the looker resolves after two looks (the review's
\ probe; tr-p3b's stateThenResolve with one): the looks must not run it, which would wait
\ for ever.
: wait-promise ( w -- v ) drop tb task-get add1 ;
T{ count-again promised-task to tb ' wait-promise c1 0 box task-spawn to ta
   ta io-get-task-state ta io-get-task-state 4 box tb task-resolve ta task-get-own tb dec
   -> 0 0 5 box }T

\ IO.getTID in a task: one id for every task, not main's (review tr-p3c L1; Lean's pool
\ worker is another thread than main).
: tid-of ( w -- v ) drop io-get-tid box ;
T{ ' tid-of c1 0 box task-spawn task-get-own unbox io-get-tid - -> 1 }T
T{ ' tid-of c1 0 box task-spawn task-get-own ' tid-of c1 0 box task-spawn task-get-own = -> true }T

\ ---- IO.cancel and IO.checkCanceled: the running task's flag, inherited by its dependents.
: canceled-of ( w -- v ) drop io-check-canceled box ;
: canceled-io ( v w -- v' ) 2drop io-check-canceled box ;
T{ io-check-canceled -> 0 }T   \ outside a task
T{ ' canceled-of c1 0 box task-spawn dup io-cancel swap task-get-own -> 0 box 1 box }T
T{ ' canceled-of c1 0 box task-spawn task-get-own -> 0 box }T
T{ 3 box task-pure dup io-cancel swap task-get-own -> 0 box 3 box }T   \ finished: nothing
T{ promised-task to ta ' canceled-io c2 ta dup inc 0 box 0 io-map-task ta io-cancel drop
   1 box ta task-resolve task-get-own ta dec -> 1 box }T

\ ---- A wait inside a sync task: Lean's panic message, then the wait.
variable sync-seen
: sync-probe ( v -- v ) in-sync? sync-seen ! ;
T{ 0 sync-seen ! 1 0 spawned ' sync-probe c1 swap 0 box 1 task-map task-get-own
   sync-seen @ in-sync? -> 1 box true false }T
: get-inside ( v -- v' ) drop 5 0 spawned task-get-own ;
T{ false set-panic-messages 1 0 spawned ' get-inside c1 swap 0 box 1 task-map task-get-own
   true set-panic-messages -> 5 box }T

\ ---- A sync task looks at one after it in the list of a finished task, not woken yet: no
\ task to run toward it (IO.hasFinished in Lean, over and over, ran one).
: demand-inside ( v -- v' ) drop ta demand 0= 1 and box ;
T{ promised-task to tb  tb dup inc  ' add1 c1 swap 0 box 0 task-map to ta
   tb dup inc  ' demand-inside c1 swap 0 box 1 task-map to other
   4 box tb task-resolve  other task-get-own ta task-get-own  tb dec -> 1 box 5 box }T

\ ---- Heartbeats: a task run by a waiter counts from 0, the waiter's count kept.
variable seen-beats
: beats-of ( w -- v ) drop heartbeats@ seen-beats ! 0 box ;
T{ ' beats-of c1 0 box task-spawn 1000 heartbeats! task-get-own heartbeats@ seen-beats @
   -> 0 box 1000 0 }T
\ A `sync` task that runs where the one before it is finished goes on with that count, and
\ what it uses itself (500 here) stays in it: to set it back, or to take that off again,
\ would give a declaration more than its maxHeartbeats.
: 500-used ( -- ) 500 0 do 0 0 16 alloc-small free-object loop ;
: beats-met ( v -- v' ) heartbeats@ seen-beats !  500-used ;
: near? ( n m -- flag ) dup 100 + within ;
T{ promised-task to ta  ta inc  ' beats-met c1 ta 0 box true task-map to tb
   1000 heartbeats!  5 box ta task-resolve  heartbeats@ 1500 near?  seen-beats @ 1000 near?
   tb task-get-own  ta dec -> true true 5 box }T

\ ---- Tasks spawning tasks; stack effects.
: spawn-inside ( w -- v ) drop 4 0 spawned task-get-own add1 ;
T{ log-clear ' spawn-inside c1 0 box task-spawn task-get-own log@ -> 5 box 4 }T
T{ ' add1 c1 0 box ' task-spawn rs-checked ' task-get-own rs-checked -> 1 box }T
T{ 3 box task-pure 0 box list-cons dup ' io-wait-any rs-checked swap dec -> 3 box }T

\ ---- Two contexts: each its own queues and manager.
T{ log-clear 1 0 spawned to ta context-new throw to other other context-use
   0 queued# task-manager @ -> 0 tm-none }T
T{ init-task-manager 2 0 spawned to tb 0 queued# -> 1 }T
\ The kinds' del table is the process's: refused once a context exists (review tr-p3b L4).
T{ ' del-task tag-task ' kind-del! refused -> -2 }T
T{ context-main context-use 0 queued# ta task-get-own log@ -> 1 1 box 1 }T
T{ other context-use 0 queued# tb task-get-own log@ 0 queued# -> 1 2 box 1 2 0 }T
T{ finalize-task-manager context-main context-use other context-free task-manager @
   -> 0 tm-running }T

\ ---- Refusals: a queue the heap cannot grow; a task that waits for itself.
T{ ' add1 c1 7 false alloc-task 1 heap-refusals ! ' queued+ refused -> rt-internal-panic }T
T{ 0 heap-refusals ! 7 queued# -> 0 }T
: wait-self ( w -- v ) drop ta task-get ;
T{ ' wait-self c1 0 box task-spawn to ta ta ' task-get refused -> rt-deadlock }T
\ The THROW out of ta's run left the scheduler as it was (review tr-p3b L5): no task current,
\ the waiter's heartbeat count back.
T{ current-task @ -> 0 }T
: throws ( w -- v ) drop 123 throw ;
T{ ' throws c1 0 box task-spawn to ta 77 heartbeats! ta ' task-get refused current-task @
   heartbeats@ -> 123 0 77 }T
: throws-inside ( w -- v ) drop ['] throws c1 0 box task-spawn task-get-own ;
T{ ' throws-inside c1 0 box task-spawn to tb 5 heartbeats! tb ' task-get refused current-task @
   heartbeats@ -> 123 0 5 }T

\ ---- A wait inside a task runs what has been woken before what was spawned: ta waits for a
\ promise that a task mapped from the finished other keeps, and tb, spawned before that one is
\ woken, waits for ta. In the order they were queued tb would run above ta: a deadlock.
0 value tp
: waits-promise ( w -- v ) drop tp task-get add1 ;
: waits-ta ( w -- v ) drop ta task-get add1 ;
: keeps ( x w -- v ) drop drop 6 box tp task-resolve 0 box ;
T{ promised-task to tp  ' add1 c1 0 box task-spawn to other
   ' keeps c2 other 0 box 0 io-map-task dec
   ' waits-promise c1 0 box task-spawn to ta  ' waits-ta c1 0 box task-spawn to tb
   ta ' task-get refused drop ta finished? -> true }T
T{ ta task-get tb task-get 0 queued# -> 7 box 8 box 0 }T
\ A chain that maps a finished task again until a spawned one stops it: the spawned one has
\ its turn after passed-most choices, also when each task of the chain waits for a task of its
\ own.
variable halt   variable turns   variable waits
defer chained ( x w -- v )
: chain ( -- ) ['] chained 2 0 alloc-closure 0 box task-pure 0 box 0 io-map-task dec ;
: one-turn ( x w -- v ) 2drop 1 turns +!  waits @ if ['] add1 c1 0 box task-spawn task-get-own drop then
  halt @ turns @ 5000 > or 0= if chain then 0 box ;
' one-turn is chained
: stops ( w -- v ) drop true halt ! 6 box tp task-resolve 0 box ;
: chain-waits ( w -- v ) drop chain  ['] stops c1 0 box io-as-task dec  tp task-get ;
: turns-of ( flag passed -- n v )   \ flag: each task of the chain waits for one of its own
  drain passed !  waits !  false halt !  0 turns !  promised-task to tp
  ['] chain-waits c1 0 box task-spawn task-get-own  turns @ swap ;
\ (With areas each wait in the chain also ends by a waiter that goes on, which counts.)
passed-most areas? [if] 3 [else] 2 [then] / constant with-waits
T{ false 0 turns-of true 0 turns-of -> passed-most 1- 6 box with-waits 6 box }T
\ The same when each task of the chain waits for what only the spawned one keeps: a wait goes
\ on from the count of the one it is inside of (here near the bound: a wait costs stack).
: nested ( x w -- v ) 2drop 1 turns +!
  halt @ turns @ 30 > or 0= if chain tp task-get drop then 0 box ;
' nested is chained
T{ false passed-most 8 - turns-of -> 7 6 box }T
\ ---- unswitched: no other task runs while its xt does. Each case asks first that none ran (the
\ count of them, the task still in its queue), then for the alarm.
drain
variable runs-before
: calm ( -- ) false pin-broken !  task-runs @ runs-before ! ;
: none-ran? ( -- flag ) task-runs @ runs-before @ = ;
: in-pin ( xt -- code none-ran? broken? pinned? )
  calm ['] unswitched refused  none-ran? pin-broken? pinned @ ;
: pinned? ( -- flag ) pinned @ ;
T{ 3 ' 1+ unswitched  ' pinned? unswitched pinned @ pin-broken? -> 4 true false false }T
: five ( -- ) 5 throw ;
T{ ' five in-pin -> 5 true false false }T
: one-inside ( -- pinned? ) ['] noop unswitched pinned @ ;   \ one in another
T{ ' one-inside unswitched pinned @ -> true false }T
: five-inside ( -- code pinned? ) ['] five ['] unswitched catch nip pinned @ ;
T{ ' five-inside unswitched pinned @ -> 5 true false }T
\ A wait for a task not finished, for any of several, for all; one for a finished task.
: gets ( -- v ) ta task-get ;
: gets-any ( -- v ) ta 0 box list-cons io-wait-any ;
: gets-done ( -- ) 3 box task-pure task-get-own unbox throw ;
T{ log-clear 1 0 spawned to ta  ' gets in-pin 0 queued# ta waiting?
   -> rt-internal-panic true true false 1 true }T
T{ ' gets-any in-pin 0 queued# -> rt-internal-panic true true false 1 }T
T{ ' drain in-pin 0 queued# -> rt-internal-panic true true false 1 }T
T{ ' gets-done in-pin -> 3 true false false }T
\ The alarm stays when the THROW is caught on its way, in this context only.
: caught-wait ( -- code ) ['] gets catch ;
T{ calm ' caught-wait unswitched none-ran? pin-broken? -> rt-internal-panic true true }T
T{ context-new throw to other other context-use pin-broken? context-main context-use pin-broken?
   other context-free -> false true 0 }T
\ Looks only read, however many; the first one after it counts them.
: looks-on ( n -- ) 0 ?do ta io-get-task-state if 1 throw then loop ;
: looks-40 ( -- ) 40 looks-on ;
T{ ' looks-40 in-pin 0 queued# -> 0 true false false 1 }T
T{ ta io-get-task-state log@ ta task-get-own -> 2 1 1 box }T
\ A sync task that a finished promise wakes is queued at the highest level, and runs at the next
\ wait; without unswitched it runs at once. (A freed promise: tests/rt/sync.fs.)
: sync-on ( t id -- t' ) mark swap 0 box 1 task-map ;
: resolves ( -- ) 0 box tp task-resolve ;
: promised ( -- ) log-clear  promised-task dup inc dup to tp  7 sync-on to tb ;
T{ promised resolves log@ tb io-get-task-state -> 7 2 }T
T{ promised 8 8 spawned to ta  ' resolves in-pin log# @ 9 queued# tb waiting?
   -> 0 true false false 0 1 true }T
T{ ta task-get-own log@ -> 8 box 8 }T
T{ tb task-get-own 9 queued# log@ -> 7 box 0 8 7 }T
T{ promised ' resolves in-pin  8 8 spawned to ta drain log@ -> 0 true false false 7 8 }T
\ The count sees a task that ran past the three: run behind their back, or made current.
: runs-ta ( -- ) ta dup unqueue run-worker ;
T{ 1 0 spawned to ta  ' runs-ta in-pin ta finished? -> rt-internal-panic false true false true }T
: becomes-ta ( -- ) ta current-task ! ;
T{ ' becomes-ta in-pin 0 current-task ! -> rt-internal-panic true true false }T
: runs-ta-throws ( -- ) runs-ta 5 throw ;
T{ 1 0 spawned to ta  ' runs-ta-throws in-pin -> rt-internal-panic false true false }T
false pin-broken !

\ No task is counted as woken once the queues are empty, nor with the shutdown's.
T{ drain woken-queued @ waiters @ -> 0 0 }T
\ A level below the highest is looked through too; none is looked for when none is queued.
: low-woken ( w -- v ) drop
  3 mark 7 box task-pure 3 box 0 task-map to other  4 9 spawned to tb
  dequeue-woken other =  dequeue-woken 0=  and 1 and box ;
T{ ' low-woken c1 0 box task-spawn task-get-own  other queued+ drain -> 1 box }T
\ Outside a task the order stays first in, first out; none woken: the oldest.
T{ log-clear 1 0 spawned drop 2 0 spawned drop 3 mark 7 box task-pure 0 box 0 task-map drop
   0 0 work run-worker 0 0 work run-worker 0 0 work run-worker log@ 0 0 work -> 1 2 3 0 }T

\ ---- The shutdown runs every task still queued, those it queues too, with canceled
\ set; then there is no manager.
: spawn-more ( w -- v ) drop 2 mark 0 box io-as-task dec 0 box ;
T{ log-clear ' spawn-more c1 0 box io-as-task dec ' canceled-of c1 0 box task-spawn to ta
   finalize-task-manager log@ ta task-get-own task-manager @ -> 2 1 box tm-none }T
T{ ' add1 c1 0 box task-spawn dup imp swap task-get-own -> 0 1 box }T   \ at once again

\ ---- The header's example.
T{ init-task-manager count-again ' add1 1 0 alloc-closure 0 box task-spawn dup io-get-task-state
   over 15 looks over io-get-task-state rot task-get-own unbox finalize-task-manager -> 0 2 1 }T
cr .( src/rt/tasks.fs: all tests passed) cr
bye
