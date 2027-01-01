\ Lean 4.35.0's tasks on one thread (part P3b of the translation route;
\ docs/development/RUNTIME.md, "Tasks on one thread"): the task manager of
\ src/runtime/object.cpp 722-1303 (lean_task_spawn_core .. lean_io_wait_any_core) and
\ io.cpp's IO forms (1545-1600), under their rule names (lean_task_map_core is
\ task-map-core). Untrusted.
\
\ Before init-task-manager (Lean's main calls lean_init_task_manager once the modules
\ are initialised) there is no task manager: spawn, map and bind run at once and give
\ a finished task, as Lean's do. With it, the rules of Lean's manager, run by one thread:
\ - Task.spawn and IO.asTask queue a task (FIFO within its priority, the highest of
\   0 .. 8 and dedicated, 9 and above, first), and the spawner goes on, as Lean's does
\   while a worker starts;
\ - map and bind make a task that waits for t (a continuation in t's list, the newest
\   first, as lean_task_imp's m_head_dep); when t finishes it is queued, or with sync
\   run at once by the thread that finished t (LEAN_SYNC_PRIO); map and bind with sync
\   of a finished task run at once;
\ - Task.get, IO.wait and IO.waitAny put the waiter aside on the stacks it is on, and a
\   loop on stacks of its own (lib/area.fs) goes on: with the newest waiter whose wait is
\   over, else it runs a task: first the one the newest waiter waits for (or the one that
\   waits for, followed), else the queue's next (inside a task, first one whose
\   dependency has finished), each as a pool worker runs it (its heartbeat count from 0,
\   on standard streams of its own, io.cpp's being per thread; the waiter's kept). After
\   passed-most choices that pass over the queue's first, the oldest waiter and that
\   first have a turn. With nothing left to run and no wait over, a deadlock: a message
\   and the THROW rt-deadlock; more than waiters-most waits at once, or no memory for one
\   more, rt-many-waits. A Forth without areas (0.7.3) runs the tasks on the waiter's own
\   stack, where a task that waits for what only a waiter below it would do is a deadlock;
\ - IO.getTaskState (IO.hasFinished, Promise.isResolved) only reads, as Lean's does, but
\   after look-patience looks at unfinished tasks, of any task, with no task run since, a
\   look puts the looker aside until something went on: Lean's workers run between looks,
\   so a loop polling tasks ends;
\ - IO.sleep outside unswitched puts the sleeper aside until its time is up, so that a
\   loop that sleeps until another task has done something ends; with nothing to run
\   until the first sleeper's time, the process sleeps;
\ - a task whose last count goes before it finished is deleted and canceled (its
\   closure let go, never run, unless it keeps itself alive: IO.asTask, mapTask and
\   bindTask do), and freed when its queue, its dependency or its run reaches it;
\ - IO.cancel sets a task's flag, which its dependents inherit when it finishes;
\   IO.checkCanceled reads the running task's flag, true too while the manager shuts
\   down; finalize-task-manager (lean_finalize_task_manager, after main) runs every
\   task still queued, then there is no manager again.
\ While xt of unswitched ( i*x xt -- j*x ) runs, no other task does (the kernel's checks,
\ whose records are one per context: docs/development/BRIDGE.md, "No other task runs in a
\ check"): a wait for a task not finished is an internal panic, no waiter goes on, a look
\ only reads, and a sync task that a finished or freed promise wakes is queued instead.
\ unswitched also compares the tasks run and the switches made before and after, which
\ does not rest on those. Either alarm sets pin-broken?, which nothing clears, for a THROW
\ can be caught on its way.
\ A THROW out of a task's closure (a runtime word not written yet, an internal panic) ends
\ the run in Lean's terms: the task stays running for ever, its closure gone; the task
\ that was current, the waiter's heartbeat count and its streams are restored, so a caller
\ that catches it goes on in a consistent scheduler. The THROW goes to the newest waiter.
\ A multi-threaded Lean may legitimately differ where a result depends on timing (the
\ order of two tasks' effects, a state read while a task runs, an order only a Lean with
\ as many workers as tasks queued would give). Thunks being computed, references taken out
\ (io.fs) and locks (sync.fs) that a waiting task has are waited for with suspend too.
\
\ State: the queues (lib/fifo.fs, one per priority), the task being run and the
\ manager's state are fields of the current context's record (heap.fs), so two
\ contexts schedule independently; each queue's block is made by context-setup and
\ freed by context-teardown. A task not finished holds an imp record (lean_task_imp),
\ a small object of its own, never counted. Requires object.fs, closure.fs, ctor.fs,
\ array.fs, io.fs and fifo.fs. Example: a task queued, run at the 16th look at it.
\   : add1 ( x -- y ) unbox 1+ box ;   init-task-manager
\   ' add1 1 0 alloc-closure 0 box task-spawn dup io-get-task-state .
\   15 0 do dup io-get-task-state drop loop  dup io-get-task-state .
\   task-get-own unbox .  finalize-task-manager   \ prints: 0 2 1
\ (the first look reads it queued; the 16th's step ran it: finished; Unit's box 0 plus 1
\ is 1).

base @ decimal
require ./object.fs
require ./closure.fs
require ./ctor.fs
require ./array.fs
require ./io.fs
require ../lib/area.fs
require ../lib/fifo.fs
require ../lib/bounds.fs
require ../lib/u32.fs

rt-open
lf-rt-private set-current
begin-structure /imp   \ lean_task_imp: what a task not finished needs
  field: imp-header      \ a small object's header (the imp is never counted)
  field: imp-closure     \ the closure run on box 0; 0 while it runs, and for a promise
  field: imp-head-dep    \ the newest task waiting for this one, linked by imp-next-dep
  field: imp-next-dep    \ the next task of the waiting list this one is in
  field: imp-dep         \ the task this one waits for, or 0 (LeanForth's, for demand)
  field: imp-prio        \ the level 0 .. 9, or sync-prio
  field: imp-canceled
  field: imp-keep-alive  \ the task holds a count of itself until it has run
  field: imp-deleted     \ its last count went before it finished
  field: imp-woken       \ true: queued because the task it waited for had finished
  field: imp-mark        \ its maker's task-mark, of when it was made, until it sets one
end-structure
1 cells context-record: main-mark   \ of what runs in no task
-1 constant sync-prio   \ LEAN_SYNC_PRIO: run by the thread that finishes the dependency
9 constant dedicated    \ Task.Priority.dedicated, and any level above LEAN_MAX_PRIO (8)
0 constant tm-none  1 constant tm-running  2 constant tm-shutting-down
1 26 lshift constant queue-limit
: imp ( t -- imp ) task-m-imp @ ;
: finished? ( t -- flag ) task-m-value @ 0<> ;
: manager? ( -- flag ) task-manager @ tm-none <> ;
\ A priority, Lean's boxed Nat, as a level: lean_unbox(prio) as the unsigned Lean passes
\ (review tr-p3b L1), so 2^32-1 is LEAN_SYNC_PRIO (run at once by the spawner) and 2^32+k
\ is k; 0 .. 8, else dedicated.
: prio-level ( prio -- level ) dup scalar? 0= if drop dedicated exit then
  unbox u32-mask and dup u32-mask = if drop sync-prio exit then dedicated min ;
: map-prio ( prio sync -- level ) if drop sync-prio else prio-level then ;

\ ---- The queues: one FIFO per level (lib/fifo.fs), the context's own.
: queue-at ( level -- fifo ) /fifo * task-queues + ;
: queues-init ( -- ) #task-levels 0 do queue-limit i queue-at fifo-init drop loop ;
' queues-init context-setup
: queues-free ( -- ) #task-levels 0 do i queue-at fifo-free loop ;
' queues-free context-teardown
\ (A sync task is queued only while unswitched runs, at the highest level.)
: queue-of ( t -- fifo ) imp imp-prio @ dup sync-prio = if drop dedicated then queue-at ;
: woken? ( t -- flag ) imp imp-woken @ ;
: queued+ ( t -- ) dup dup queue-of fifo-push ok? 0= if out-of-memory then
  woken? if 1 woken-queued +! then ;
\ t, taken out of its queue, counts as woken no more.
: unlisted ( t -- ) dup woken? if -1 woken-queued +! then 0 swap imp imp-woken ! ;
\ The task queued first at the highest level, taken out; 0 when none is queued.
: dequeue ( -- t | 0 ) 0 #task-levels 1- do
  i queue-at dup fifo-count if fifo-pop dup unlisted unloop exit then drop -1 +loop 0 ;
: unqueue ( t -- ) dup dup queue-of fifo-remove drop unlisted ;   \ t is queued

\ ---- Tasks and their imp (lean's alloc_task, alloc_task_imp, free_task)
: blank-imp ( -- imp ) tag-task 0 /imp alloc-small dup cell+ /imp cell - erase ;
lf-rt set-current
\ A cell for who wants to know later what a task was made for: a task begins with the one
\ of the task that made it. Nothing here reads it.
: task-mark ( -- a-addr )
  current-task @ dup if imp then ?dup if imp-mark else main-mark then ;
lf-rt-private set-current
: new-imp ( c level keep -- imp ) blank-imp tuck imp-keep-alive ! tuck imp-prio !
  tuck imp-closure !  task-mark @ over imp-mark ! ;
: task-of-imp ( imp -- t ) tag-task 0 /task alloc-small tuck task-m-imp !
  0 over task-m-value ! ;
\ A task of closure c not run yet; one that keeps itself alive holds a count of itself.
: alloc-task ( c level keep -- t ) dup >r new-imp task-of-imp r> if dup inc-ref then ;
: free-task ( t -- ) dup imp ?dup if free-small then free-small ;
: deleted? ( t -- flag ) imp imp-deleted @ ;
\ A finished task's value, counted up, and the task let go (lean_task_get_own's end).
: value-own ( t -- v ) dup task-m-value @ dup inc swap dec ;

defer run-task ( t -- )
\ t queued, or run at once for sync (lean's enqueue_core), but not while unswitched runs.
: enqueue ( t -- )
  dup imp imp-prio @ sync-prio = pinned @ 0= and if run-task exit then queued+ ;
\ t queued as one whose dependency has finished.
: woken ( t -- ) true over imp imp-woken ! enqueue ;
\ t2 to run once t1 has finished (lean's add_dep): queued now when t1 has.
: add-dep ( t1 t2 -- ) over finished? if nip woken exit then
  2dup imp imp-dep ! over imp imp-head-dep @ over imp imp-next-dep !
  swap imp imp-head-dep ! ;
\ The list of the tasks waiting for imp's task, taken from it, and xt ( x t -- x ) run
\ on each of its tasks, the next one read first (xt may free t).
: deps-taken ( imp -- it|0 ) dup imp-head-dep @ 0 rot imp-head-dep ! ;
: deps-each ( x it xt -- x ) swap begin ?dup while
  dup imp imp-next-dep @ >r swap dup >r execute r> r> repeat drop ;
\ A task waiting for one that finished: canceled with it, then queued, or freed when
\ deleted (lean's handle_finished, one task of the list).
: inherit ( canceled t -- canceled t ) over if true over imp imp-canceled ! then ;
: unlinked ( t -- t ) dup imp 0 over imp-next-dep ! 0 swap imp-dep ! ;
: wake ( canceled t -- canceled ) inherit unlinked dup deleted? if free-task exit then
  woken ;
: handle-finished ( imp -- ) dup imp-canceled @ swap deps-taken ['] wake deps-each drop ;
\ t finished with v (lean's resolve_core): its waiters woken, its imp given back.
: resolve-core ( v t -- ) tuck task-m-value ! dup imp 0 rot task-m-imp !
  dup handle-finished free-small ;

\ ---- Running a task (lean's run_task)
\ t's closure, taken, run on box 0 with t the current task; the task that was current is
\ current again after it, also after a THROW out of the closure (lib/bounds.fs's finally;
\ review tr-p3b L5). The heartbeat count goes on, also in a `sync` task run inside the one
\ that ends: what Lean's run_task sets to 0 is another count, that of its kernel's C++
\ (runtime/interrupt.cpp); IO.getNumHeartbeats reads runtime/alloc.cpp's.
: as-current ( t was -- v )
  drop dup current-task !  imp imp-closure cell-take apply-unit ;
: current-again ( was -- ) current-task ! ;
: run-closure ( t -- v ) current-task @ ['] as-current ['] current-again finally ;
\ The count a task keeps of itself let go once it has run to a value.
: kept-alive ( v t -- v t ) over if dup imp imp-keep-alive @ if dup dec-ref then then ;
\ A bind whose inner task has not finished: it waits for that task (its new closure's).
: bound-again ( t -- ) dup imp imp-closure @ 0 closure-get swap add-dep ;
: finish ( v t -- ) dup deleted? if free-task ?dup if dec then exit then
  over if resolve-core exit then nip bound-again ;
: (run-task) ( t -- ) dup deleted? if free-task exit then 1 task-runs +!
  dup run-closure swap kept-alive finish ;
' (run-task) is run-task
\ t run as one of Lean's pool workers runs it: on its own heartbeat count and its own
\ standard streams, the waiter's given back after it (a THROW too).
: run-from ( t beats -- ) drop  0 heartbeats!  run-task ;
: on-own-beats ( t -- ) heartbeats@ ['] run-from ['] heartbeats! finally ;
: streams-go ( -- )   \ those the task got or set, let go
  3 0 do streams i cells + cell-take ?dup if dec then loop ;
: run-worker ( t -- )
  streams cell-triple@ {: in out err :}  0 0 0 streams cell-triple!
  ['] on-own-beats catch  streams-go in out err streams cell-triple!  throw ;

\ ---- Work that no other task may cut into
lf-rt set-current
\ Whether a task ran, or was to run, inside unswitched, ever in this context.
: pin-broken? ( -- flag ) pin-broken @ ;
lf-rt-private set-current
: pin-breaks ( c-addr u -- ) true pin-broken ! internal-panic ;
\ Before any task leaves its queue to be run.
: ?unpinned ( -- ) pinned @ if
  s" a task was waited for while the kernel was at work" pin-breaks then ;
\ The tasks run and the switches made so far, which only grow.
: run-count ( -- n ) task-runs @ switches @ + ;
\ They, and the running task, are still these.
: ?none-ran ( run-count task -- ) current-task @ = swap run-count = and 0= if
  s" a task ran while the kernel was at work" pin-breaks then ;
: pinned-run ( i*x xt -- j*x ) true pinned cell-with ;
lf-rt set-current
\ xt run with no other task in between (header); a THROW of its own is passed on.
: unswitched ( i*x xt -- j*x )
  run-count current-task @ 2>r ['] pinned-run catch 2r> ?none-ran throw ;
\ Before the second check of a `module` file, whose verdicts are the file's: every task
\ has gone on to its end (finalize-task-manager), so one that waits is a fault.
: ?none-waits ( -- ) waiters @ if s" a task still waits for its turn" pin-breaks then ;
lf-rt-private set-current

\ ---- Freeing (kind-del!: object.fs's del of a task)
\ The tasks waiting for a deactivated one, all deleted (each held it), freed.
: free-dep ( x t -- x ) free-task ;
: free-deps ( imp -- ) 0 swap deps-taken ['] free-dep deps-each drop ;
\ lean's deactivate_task_core: a task not finished whose last count went, deleted and
\ canceled, its closure let go; the task stays until its queue, dependency or run frees
\ it.
: deactivate ( todo t -- todo' ) imp true over imp-deleted ! true over imp-canceled !
  dup free-deps imp-closure cell-take dec-child? ;
: del-task ( todo t -- todo' ) dup finished? if del-other exit then deactivate ;
' del-task tag-task kind-del!

\ ---- Waiting
\ The task to run first for work toward t, not finished: t when queued, else the one it
\ waits for, followed; 0 when the chain ends at a task only other work can finish (one
\ running, or a promise's) or at a finished one, whose waiters are being woken (a sync one
\ runs while those after it in the list still name the finished task).
: demand ( t -- t' | 0 ) begin dup imp dup imp-closure @ 0= if 2drop 0 exit then
  imp-dep @ ?dup while nip dup finished? if drop 0 exit then repeat ;
\ The first woken task at the highest level that has one, taken out; 0 for none, without a
\ look at the queues when none is queued.
: dequeue-woken ( -- t | 0 ) woken-queued @ 0<> #task-levels and 0 ?do
  #task-levels 1- i - queue-at ['] woken? fifo-first ?dup if dup unqueue unloop exit then
  loop 0 ;
\ A wait inside a task takes a woken one first: what the waiter needs is more likely in it
\ than in a task just spawned. On one stack that also kept a spawned one from waiting for
\ the waiter below it (three theorems by `decide +kernel` in one file, 2026-12-22). A
\ woken one of a lower level goes before a spawned one of a higher, as with a worker for
\ each.
\ Outside a task, first in first out.
\ Each choice that passes over the queue's first counts: a task demanded, a woken one, a
\ waiter that goes on. After passed-most of them the first has its turn, and the count
\ begins again: a chain of tasks that map a finished one until a spawned task stops them,
\ or two that wake each other for ever, would else keep it waiting. Each task of such a
\ chain may itself wait, so passed-most lies well under waiters-most (tests/rt/waits.fs);
\ and with half of the waits in use no woken one goes first any more, as several chains
\ need several turns of the queue's first. Both numbers are judgments. An area takes
\ 10 memory mappings, of the 65,530 that Linux gives a process by default; a run
\ of Mathlib's WithSeminorms.lean has at most 181, its areas included (2026-12-23).
4000 constant waiters-most
256 constant passed-most
: head-due? ( -- flag ) passed @ passed-most < 0= ;
: passes ( t -- t ) 1 passed +! ;
: woken-first? ( waiter|0 -- flag ) 0<> waiters @ waiters-most 2/ < and ;
\ The next task to run for work toward a demand, for the waiting task waiter (0: none),
\ out of its queue; 0 for none.
: work ( t|0 waiter|0 -- t'|0 )
  head-due? if 2drop 0 0 then
  swap ?dup if nip dup unqueue passes exit then
  woken-first? if dequeue-woken ?dup if passes exit then then  0 passed ! dequeue ;
: task-deadlock ( -- ) s" deadlock: no task left to run can end the wait"
  deadlocked ;
\ Lean's panic for a wait inside a sync task (task_manager::wait_for), which then waits.
: in-sync? ( -- flag ) current-task @ dup if imp imp-prio @ sync-prio = then ;
: sync-get ( -- ) 0 s" `Task.get` called from a `(sync := true)` task" panic-text drop
  ?exit-on-panic ;
: ?sync-get ( -- ) in-sync? if sync-get then ;
\ Whether t, or one of a list, has finished; the task to run first for that.
: done ( t -- t | 0 ) dup finished? 0= if drop 0 then ;
: any-done ( tasks -- t | 0 ) ['] done list-first ;
: any-demand ( tasks -- t | 0 ) ['] demand list-first ;
: no-demand ( x -- 0 ) drop 0 ;
: any-queued? ( -- flag )
  false #task-levels 0 do i queue-at fifo-count 0<> or loop ;
\ A sleep (IO.sleep) waits for a time of lib/process.fs's clock, in microseconds.
: time-up? ( us -- flag ) steady-us u> 0= ;

\ suspend ( x test demand -- ) waits until test ( x -- flag ) holds, working toward the
\ task that demand ( x -- t | 0 ) names.
areas? [if]
\ The waiter keeps the stacks it is on. A loop on stacks of its own (lib/area.fs) goes on:
\ it asks the waiters, the newest first, whether their wait is over, and goes back to the
\ first such; else it runs a task, chosen for the newest waiter. A task that waits there
\ suspends in its turn, so there are as many areas as tasks wait. Each record is on the
\ locals stack of the word that stopped, and in a list, the newest first.
begin-structure /seat     \ a word that stopped
  field: seat-next          \ the one that stopped before it
  field: seat-area          \ where it stopped
end-structure
begin-structure /wait     \ a waiter, and what is its own of the context's record
  /seat +field wait-seat
  field: wait-x             \ what it waits for; suspend stores these three as one
  field: wait-test          \ ( x -- flag ): the wait is over
  field: wait-demand        \ ( x -- t | 0 ): the task to run first for it
  field: wait-task          \ the task it is in, or 0
  field: wait-beats         \ its heartbeat count
  3 cells +field wait-streams
end-structure
\ As large as the main program's under bin/leanforth, addresses until they are used: a
\ check in a task must not run out of stack where one in the main program does not.
64 20 lshift constant data-room   128 20 lshift constant return-room
1 20 lshift constant float-room   64 20 lshift constant locals-room

\ The one word that switches (tests/lib/test_area.py).
: go-to ( area -- ) 1 switches +! area-go ;
: seat+ ( seat list -- ) 2dup @ swap ! ! ;   \ seat first in list
: seat- ( list -- seat ) dup @ dup @ rot ! ;   \ the first of list, taken out

\ xt ( x -- x' ) asked of what w waits for.
: of-x ( w xt -- x' ) swap wait-x @ swap execute ;
: over? ( w -- flag ) dup wait-test @ of-x ;
\ (Past the bound a wait can be over and passed over: it demands nothing, as demand takes
\ no finished task.)
: demanded ( w -- t | 0 ) dup over? if drop 0 exit then  dup wait-demand @ of-x ;
\ Whether w waits for x and could go on.
: could-take? ( x w -- flag ) tuck wait-x @ = if over? else drop false then ;
\ Of the waits for the cell or lock that list's waiter waits for, the oldest that is over:
\ else two that want it by turns would keep it from a third.
: its-oldest ( list -- list' ) dup @ wait-x @ {: x :}
  dup begin @ dup @ while x over @ could-take? if nip dup then repeat drop ;
\ The list cell that names the newest waiter whose wait is over, or the oldest such; or 0.
: newest-over ( -- list | 0 )
  waiting begin dup @ while dup @ over? if
    dup @ wait-demand @ ['] no-demand = if its-oldest then exit then @ repeat drop 0 ;
: oldest-over ( -- list | 0 )
  0 waiting begin dup @ while dup @ over? if nip dup then @ repeat drop ;
\ The queue's first and the oldest waiter have a turn when they are due (passed-most).
: next-over ( -- list | 0 )
  passed @ passed-most < if newest-over exit then
  passed @ passed-most = if oldest-over else 0 then ;
1000000 constant handovers-most
: ?only-waking ( -- ) 1 handovers +!  handovers @ handovers-most = if
  s\" LeanForth: tasks only wake each other, and none begins\n" err-type then ;
\ This loop stops, and the waiter that list names goes on. (When the loop is used again,
\ current-task can be the task of a waiter gone on long ago, even a freed one: a loop asks
\ wait-task of the newest waiter, never current-task.)
: goes-on ( loop list -- )
  seat- swap idle-loops seat+  -1 waiters +!  seat-area @ go-to ;
\ One task run for the newest waiter; false when there is none to run.
: step-for ( w -- flag ) dup demanded swap wait-task @ work dup if
  0 handovers !  run-worker true then ;
\ A task that looks (below) is put aside until something went on since: its own switch to
\ the loop is one, a second is another waiter's, or a task ran.
: went-on? ( look -- flag ) cell+ @ 1+ run-count < ;
\ The newest such one, which goes on also when nothing did and nothing can.
: newest-looker ( -- list | 0 )
  waiting begin dup @ while
    dup @ wait-test @ ['] went-on? = if exit then @ repeat drop 0 ;
\ The time of the sleeper that is due first, all bits set for none.
: sooner ( us w -- us' ) dup wait-test @ ['] time-up? = if wait-x @ umin else drop then ;
: next-due ( -- us ) -1 waiting begin @ ?dup while tuck sooner swap repeat ;
: nothing-runs ( -- ) next-due dup -1 = if task-deadlock then sleep-until ;
: loop-turn ( loop -- )
  next-over ?dup if passes ?only-waking goes-on exit then
  waiting @ step-for if drop exit then  newest-over if drop exit then
  newest-looker ?dup if goes-on exit then  drop nothing-runs ;
: turns-on ( loop -- ) begin dup loop-turn again ;
\ A THROW out of a task goes to the newest waiter, as to the word that called it.
: waits-loop ( -- ) {: | loop[ /seat ] :}  area-self loop[ seat-area !
  begin loop[ ['] turns-on catch nip wait-ior !  loop[ waiting goes-on again ;

: ?wait-refused ( flag -- ) if no-wait-room then ;   \ not 0: no area can be had
\ The area of a loop that is stopped, or of a new one.
: loop-area ( -- area ) idle-loops @ if idle-loops seat- seat-area @ exit then
  ['] waits-loop data-room return-room float-room locals-room area-new ?wait-refused ;
\ What the waiter keeps of its task; run-worker gives the loop's tasks their own.
: own-kept ( w -- ) current-task @ over wait-task !  heartbeats@ over wait-beats !
  streams swap wait-streams 3 cells move ;
: own-back ( w -- ) dup wait-task @ current-task !  dup wait-beats @ heartbeats!
  wait-streams streams 3 cells move ;
: ?interpreted ( -- ) state @ if
  s" a task was waited for while Forth compiles" pin-breaks then ;
: ?wait-room ( -- ) waiters @ waiters-most < 0= ?wait-refused ;
: put-aside ( w -- )
  area-self over seat-area !  dup own-kept  waiting seat+  1 waiters +! ;
: ?thrown ( -- ) wait-ior cell-take ?dup if throw then ;
: suspend ( x test demand -- )
  ?unpinned ?interpreted ?wait-room  loop-area {: area | w[ /wait ] :}
  w[ wait-x cell-triple!  w[ put-aside  area area-lend  area go-to  w[ own-back  ?thrown ;
[else]
\ Without areas the task that is run runs on the waiter's stack, above it.
\ One task run the one demanded or the queue's next: false for none.
: ran? ( t|0 -- flag ) current-task @ work dup if run-worker true then ;
: nothing-runs ( x test -- ) ['] time-up? = if sleep-until else drop task-deadlock then ;
: suspend ( x test demand -- ) {: x test demand :}
  begin x test execute 0= while
    ?unpinned x demand execute ran? 0= if x test nothing-runs then
  repeat ;
[then]
\ The same for what no task can be named for.
: wait-until ( x test -- ) ['] no-demand suspend ;
\ A look at t (IO.getTaskState): Lean's only reads, and its workers run between looks.
\ Here the looker is put aside for one step, only after look-patience looks at unfinished
\ tasks, over all tasks, with no task run since (review tr-p3c M1): a loop polling one
\ task or several ends, and a program that looks a few times before making what the task
\ waits for is read as Lean reads it. Any patience is a legal schedule; 16 is a judgment.
\ While unswitched runs, or Forth compiles, or with no room for one more wait, a look only
\ reads, as when nothing else is there to go on.
16 constant look-patience
: looks-restart ( -- ) 0 idle-looks ! task-runs @ looked-runs ! ;
: idle-looks+ ( -- n ) task-runs @ looked-runs @ <> if looks-restart then
  1 idle-looks +! idle-looks @ ;
: may-switch? ( -- flag ) pinned @ state @ or 0=  waiters @ waiters-most < and ;
: others? ( -- flag ) any-queued? waiters @ 0<> or ;
: only-reads? ( -- flag )
  idle-looks+ look-patience <  may-switch? 0= or  others? 0= or ;
areas? [if]
: looked ( look -- t | 0 ) @ demand ;
: put-by ( t -- ) {: | look[ 2 cells ] :}
  run-count swap look[ 2!  look[ ['] went-on? ['] looked suspend ;
[else]
: put-by ( t -- ) demand ran? drop ;   \ one step on the looker's stack
[then]
: poll ( t -- ) only-reads? if drop else put-by then ;
: sleeps ( ms -- ) may-switch? others? and
  if 1000 * steady-us + ['] time-up? wait-until else sleep-ms then ;
' sleeps is sleep-wait
: wait-for ( t -- )
  dup finished? if drop exit then  ?sync-get ['] finished? ['] demand suspend ;
\ A thunk that a waiting task computes, or a reference it has taken, is waited for like a
\ task.
: filled? ( addr -- flag ) @ 0<> ;
: fill-awaited ( addr -- ) ['] filled? wait-until ;
' fill-awaited is fill-wait
areas? [if]
\ Who gives a cell or a lock back may want it again at once, and no other task runs in
\ between: he steps aside as one more who waits for it, and has his turn after those who
\ waited before him (its-oldest). He does not wait until all of them are done: one may
\ wait for what he does next. The walk is short: WithSeminorms.lean puts 8 million
\ references back, with 4 waiters at most (2026-12-23).
: taker? ( addr -- flag )
  waiting begin @ dup while 2dup could-take? if 2drop true exit then repeat nip ;
: in-turn ( addr -- true ) drop true ;
: steps-aside ( addr -- )
  dup taker? may-switch? and if ['] in-turn wait-until else drop then ;
' steps-aside is cell-given
[then]
: any-done? ( tasks -- flag ) any-done 0<> ;
: until-any ( tasks -- t )
  dup any-done? 0= if dup ['] any-done? ['] any-demand suspend then any-done ;
\ Every task still queued run, the last that runs queueing more included (a pool's drain),
\ and every other waiter gone on to its end.
: drained? ( x -- flag ) drop any-queued? waiters @ 1 > or 0= ;
: drain ( -- )
  others? if 0 ['] drained? wait-until then ;

lf-rt set-current
\ Every task that waits to run is run to its end.
: tasks-done ( -- ) drain ;
\ No task runs and none waits to run: what a copy of the process needs.
: tasks-idle? ( -- flag )
  current-task @ 0=  #task-levels 0 do i queue-at fifo-count 0= and loop ;

\ ---- Lean's task words (lean.h 1547-1584, object.cpp 1184-1303, io.cpp 1545-1600)
\ lean_init_task_manager and lean_finalize_task_manager (the second runs every task
\ still queued, the manager shutting down, then leaves none).
: init-task-manager ( -- ) tm-running task-manager ! ;
: finalize-task-manager ( -- ) manager? if tm-shutting-down task-manager ! drain then
  tm-none task-manager ! ;
\ lean_task_pure: a finished task of a.
: task-pure ( a -- t )
  tag-task 0 /task alloc-small tuck task-m-value ! 0 over task-m-imp ! ;
\ lean_task_get (borrowed; the waiting rules above) and lean_task_get_own (t let go).
: task-get ( t -- v ) dup wait-for task-m-value @ ;
: task-get-own ( t -- v ) dup task-get dup inc swap dec ;
\ task_manager::resolve: t finished with v, or v let go when t already is (a promise's).
: task-resolve ( v t -- ) dup finished? if drop dec exit then resolve-core ;
lf-rt-private set-current
\ A promise's task (lean_promise_new): no closure, never queued, finished by task-resolve.
: promised-task ( -- t ) 0 0 false alloc-task ;
\ lean_task_spawn_core (prio a Nat, boxed): c run at once without a manager, else queued.
: task-spawn-core ( c prio keep -- t )
  manager? 0= if 2drop apply-unit task-pure exit then
  >r prio-level r> alloc-task dup enqueue ;
\ The closures of Lean's task_map_fn, task_bind_fn1 and task_bind_fn2 (on box 0).
: task-map-fn ( f t w -- v ) drop value-own swap apply-1 ;
: task-bind-fn2 ( t w -- v ) drop value-own ;
\ The running task goes on as the inner task u: it will wait for u (run-task's 0).
: continue-as ( u -- 0 ) ['] task-bind-fn2 2 fixed-1 current-task @ imp imp-closure ! 0 ;
: task-bind-fn1 ( x f w -- v | 0 ) drop swap value-own swap apply-1
  dup finished? if value-own exit then continue-as ;
\ Whether map or bind of t runs at once: no manager, or sync of a finished task.
: at-once? ( t level -- flag ) sync-prio = swap finished? and manager? 0= or ;
\ A task of closure c waiting for t.
: later ( t c level keep -- t' ) alloc-task tuck add-dep ;
: map-now ( f t -- t' ) task-get-own swap apply-1 task-pure ;
: map-later ( f t level keep -- t' ) 2>r tuck ['] task-map-fn 3 fixed-2 2r> later ;
: bind-now ( f x -- t ) task-get-own swap apply-1 ;
: bind-later ( f x level keep -- t ) 2>r tuck swap ['] task-bind-fn1 3 fixed-2 2r> later ;
\ lean_task_map_core and lean_task_bind_core: a task waiting for t (x), or run at once.
: task-map-core ( f t prio sync keep -- t' ) >r map-prio 2dup at-once?
  if drop r> drop map-now exit then r> map-later ;
: task-bind-core ( x f prio sync keep -- t ) >r map-prio rot swap 2dup at-once?
  if drop r> drop bind-now exit then r> bind-later ;
\ io.cpp's lean_io_as_task_fn and lean_io_bind_task_fn: an action run on the world.
: io-as-task-fn ( act w -- v ) drop io-mk-world swap apply-1 ;
: io-bind-task-fn ( f a -- v ) io-mk-world rot apply-2 ;
: io-task-fn ( f -- c ) ['] io-bind-task-fn 2 fixed-1 ;
lf-rt set-current
\ lean_task_spawn, lean_task_map and lean_task_bind (lean.h's, prio a Nat, sync a flag).
: task-spawn ( c prio -- t ) false task-spawn-core ;
: task-map ( f t prio sync -- t' ) false task-map-core ;
: task-bind ( x f prio sync -- t ) false task-bind-core ;
\ BaseIO.asTask, mapTask and bindTask: tasks that keep themselves alive until they run.
: io-as-task ( act prio -- t )
  swap ['] io-as-task-fn 2 fixed-1 swap true task-spawn-core ;
: io-map-task ( f t prio sync -- t' ) 2>r >r io-task-fn r> 2r> true task-map-core ;
: io-bind-task ( t f prio sync -- t' ) 2>r io-task-fn 2r> true task-bind-core ;
: io-wait ( t -- v ) task-get-own ;
\ lean_io_wait_any (borrows the List): the value of its first finished task, counted up.
: io-wait-any ( tasks -- v )
  until-any task-m-value @ dup inc ;
: io-cancel ( t -- box0 ) imp ?dup if true swap imp-canceled ! then 0 box ;
: io-check-canceled ( -- u8 ) current-task @ dup if
  imp imp-canceled @ task-manager @ tm-shutting-down = or then 1 and ;
\ lean_io_get_task_state: 0 waiting (queued, or waiting for another), 1 running or a
\ promise's, 2 finished; a task not finished polled first (a step after look-patience).
: io-get-task-state ( t -- u8 ) dup finished? 0= if dup poll then
  imp dup if imp-closure @ 0= 1 and exit then drop 2 ;
rt-close
base !
