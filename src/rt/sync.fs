\ Lean 4.35.0's mutexes, condition variables and promises for tasks on one thread
\ (part P3a of the translation route; docs/development/RUNTIME.md): runtime/mutex.cpp and
\ object.cpp's promises, under their rule names (lean_io_basemutex_new is
\ io-basemutex-new). Untrusted.
\
\ Mutexes are external objects, as Lean's (lean_alloc_external), whose data cell is the
\ lock's state: a base mutex 0 free or 1 held; a recursive one the count of locks, and
\ beside it the stack that has them; a shared one 0 free, -1 written,
\ n > 0 read n times. A task that wants a held lock waits until it is free (tasks.fs's
\ wait-until), as a thread of Lean's does; if no other task can go on, that is a deadlock.
\ Who lets a lock go steps aside for one who waits for it (tasks.fs's steps-aside).
\ A condition variable counts its notifications: a wait lets the mutex go, waits for the
\ next one and takes the mutex again. Notify-one ends every wait, as C++ lets a wait end
\ without a cause (Lean's callers ask their condition again). try-lock, try-write and
\ try-read answer 0 on a lock they cannot have, as Lean's do. Each is ( m -- box0 ), ( m
\ -- u8 ) for the tries, and ( -- m ) for new (BaseIO: no world, the value itself).
\
\ Promises (object.cpp 1305-1352): a promise (tag 244) holds a task of tasks.fs that has
\ no closure and is never queued (Lean's promised state); io-promise-resolve
\ ( v p -- box0 ) finishes it with some v once (a second v is let go, as Lean's resolve
\ does), which wakes the tasks waiting for it; io-promise-result-opt ( p -- t ) the
\ task, counted up; freeing a promise resolves its task with none if it never was
\ (del-promise, Lean's deactivate_promise). Waiting for the task runs the queued tasks
\ until one resolves it (tasks.fs). io-promise-new ( -- p ) is an internal panic with
\ Lean's message while there is no task manager (the initialisers run before
\ init-task-manager, as in Lean's main).
\ option-get-or-block ( opt -- v ) some's value (opt let go), or for none (a promise
\ dropped unresolved) Lean's panic message and an internal panic, where Lean's sleeps.
\
\ State: none of the runtime's own (each lock's state is in its object). Requires io.fs
\ and tasks.fs. Example:
\   io-basemutex-new dup io-basemutex-try-lock . dup io-basemutex-try-lock .
\   io-basemutex-unlock drop   \ prints: 1 0

base @ decimal
require ./io.fs
require ./tasks.fs

rt-open
lf-rt-private set-current
here ' drop , ' drop , constant sync-class   \ ( finalize-xt foreach-xt ): nothing to free
: sync-new ( state -- o ) sync-class swap alloc-external ;
: state ( o -- addr ) external-m-data ;
\ The state set to n when it is 0 (true), else left (false).
: take ( addr n -- flag ) over @ if 2drop false exit then swap ! true ;
: free? ( addr -- flag ) @ 0= ;
: take! ( addr n -- ) 2dup take if 2drop exit then
  over ['] free? wait-until  swap ! ;
\ One more reader, unless written.
: reader ( addr -- flag ) dup @ 0< if drop false exit then 1 swap +! true ;
: unwritten? ( addr -- flag ) @ 0< 0= ;
: reader! ( addr -- ) dup reader if drop exit then
  dup ['] unwritten? wait-until  1 swap +! ;
\ One lock or one reader less.
: one-less ( addr -- ) dup @ 1- 0 max swap ! ;
\ A recursive mutex: an external object with its owner after the data.
/external field: rec-owner constant /rec-mutex
\ Its owner is a stack, as one stands for one thread of Lean's: a sync task runs on the
\ stack of the one that finished what it waited for, and may take the lock again.
areas? [if] synonym thread-self area-self ( -- x )
[else] : thread-self ( -- x ) current-task @ ; [then]
: rec-new ( -- m ) tag-external 0 /rec-mutex alloc-small
  sync-class over external-m-class !  0 over state !  0 over rec-owner ! ;
: rec-mine? ( m -- flag )
  dup state @ 0= swap rec-owner @ thread-self = or ;
: rec-more ( m -- ) thread-self over rec-owner !  1 swap state +! ;
lf-rt set-current
: io-basemutex-new ( -- m ) 0 sync-new ;
: io-basemutex-lock ( m -- box0 ) state 1 take! 0 box ;
: io-basemutex-try-lock ( m -- u8 ) state 1 take 1 and ;
: io-basemutex-unlock ( m -- box0 ) state 0 over ! cell-given 0 box ;
: io-baserecmutex-new ( -- m ) rec-new ;
: io-baserecmutex-lock ( m -- box0 )
  dup rec-mine? 0= if dup state ['] free? wait-until then  rec-more 0 box ;
: io-baserecmutex-try-lock ( m -- u8 )
  dup rec-mine? if rec-more 1 else drop 0 then ;
: io-baserecmutex-unlock ( m -- box0 )
  state dup one-less dup @ if drop else cell-given then 0 box ;
synonym io-basesharedmutex-new io-basemutex-new ( -- m )
: io-basesharedmutex-write ( m -- box0 ) state -1 take! 0 box ;
: io-basesharedmutex-try-write ( m -- u8 ) state -1 take 1 and ;
synonym io-basesharedmutex-unlock-write io-basemutex-unlock ( m -- box0 )
: io-basesharedmutex-read ( m -- box0 ) state reader! 0 box ;
: io-basesharedmutex-try-read ( m -- u8 ) state reader 1 and ;
synonym io-basesharedmutex-unlock-read io-baserecmutex-unlock ( m -- box0 )
lf-rt-private set-current
\ Whether the count at an address is another than the one read before.
: notified? ( seen -- flag ) 2@ @ <> ;
lf-rt set-current
synonym io-condvar-new io-basemutex-new ( -- c )
areas? [if]
: io-condvar-wait ( c m -- box0 ) {: c m | seen[ 2 cells ] :}
  c state dup @ swap seen[ 2!  m io-basemutex-unlock drop
  seen[ ['] notified? wait-until  m io-basemutex-lock ;
[else]
: io-condvar-wait ( c m -- box0 )
  2drop s" deadlock: Condvar.wait on a Forth with one stack" deadlocked ;
[then]
: io-condvar-notify-one ( c -- box0 ) state 1 swap +! 0 box ;
synonym io-condvar-notify-all io-condvar-notify-one ( c -- box0 )

\ ---- promises
lf-rt-private set-current
\ lean_promise_new's internal panic, its message in pieces (object.cpp 1306-1311).
counted{ s" `IO.Promise.new` called before the task manager is running; this" counted+
  s"  typically happens when called (directly or transitively, e.g. via" counted+
  s"  `IO.CancelToken.new`) from an `initialize` block. Construct lazily on" counted+
  s"  first use instead." counted+ }counted constant no-manager-text
: no-manager ( -- ) no-manager-text cell-count internal-panic ;
\ Lean's panic (printed even with messages off) and its endless sleep, which one thread
\ never wakes from: an internal panic, unless exit-on-panic ends the run first.
: dropped ( -- ) s" PANIC: Promise.result!: promise has been dropped" err-type
  s\"  without ever being resolved\n" err-type ?exit-on-panic
  s" deadlock: a promise's value waited for forever" deadlocked ;
lf-rt set-current
: io-promise-new ( -- p ) manager? 0= if no-manager then
  promised-task tag-promise 0 /promise alloc-small tuck promise-m-result ! ;
: io-promise-resolve ( v p -- box0 ) swap option-some swap promise-m-result @ task-resolve
  0 box ;
: io-promise-result-opt ( p -- t ) promise-m-result @ dup inc ;
: option-get-or-block ( opt -- v )
  option-take ?dup 0= if dropped then ;
lf-rt-private set-current
\ deactivate_promise: its task resolved with none if it never was, then let go.
: del-promise ( todo p -- todo' ) 0 box over promise-m-result @ task-resolve
  dup >r promise-m-result @ dec-child r> free-small ;
' del-promise tag-promise kind-del!
rt-close
base !
