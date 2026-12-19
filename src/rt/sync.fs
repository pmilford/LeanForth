\ Lean 4.35.0's mutexes, condition variables and promises for a runtime of one thread
\ (part P3a of the translation route; docs/development/RUNTIME.md): runtime/mutex.cpp and
\ object.cpp's promises, under their rule names (lean_io_basemutex_new is
\ io-basemutex-new). Untrusted.
\
\ Mutexes are external objects, as Lean's (lean_alloc_external), whose data cell is the
\ lock's state: a base mutex 0 free or 1 held; a recursive one the count of locks (one
\ thread holds them all); a shared one 0 free, -1 written, n > 0 read n times. Lean's lock
\ of a held lock blocks until another thread lets it go; with one thread nothing ever
\ does, so it is an internal panic (deadlock), as is a condition variable's wait (no other
\ thread can notify it). try-lock, try-write and try-read answer 0 on a held lock, as
\ Lean's do; notify does nothing. Each is ( m -- box0 ), ( m -- u8 ) for the tries, and
\ ( -- m ) for new (BaseIO: no world, the value itself).
\
\ Promises (object.cpp 1305-1352): a promise (tag 244) holds a task not resolved yet (its
\ value 0); io-promise-resolve ( v p -- box0 ) gives the task some v once (a second v is
\ let go, as Lean's resolve does); io-promise-result-opt ( p -- t ) the task, counted up;
\ freeing a promise resolves its task with none if it never was (object.fs's
\ promise-fields, Lean's deactivate_promise); waiting for a task not resolved is an
\ internal panic (io.fs's task-get: Lean's would block). io-promise-new ( -- p ) is an
\ internal panic while the initialisers run, with Lean's message (no task manager yet).
\ option-get-or-block ( opt -- v ) some's value (opt let go), or for none (a promise
\ dropped unresolved) Lean's panic message and an internal panic, where Lean's sleeps.
\
\ State: none of the runtime's own (each lock's state is in its object). Requires io.fs
\ and externs.fs. Example:
\   io-basemutex-new dup io-basemutex-try-lock . dup io-basemutex-try-lock .
\   io-basemutex-unlock drop   \ prints: 1 0

base @ decimal
require ./io.fs
require ./externs.fs

rt-open
lf-rt-private set-current
here ' drop , ' drop , constant sync-class   \ ( finalize-xt foreach-xt ): nothing to free
: sync-new ( state -- o ) sync-class swap alloc-external ;
: state ( o -- addr ) external-m-data ;
: deadlock ( -- ) s" deadlock: a lock held by the one thread that runs" internal-panic ;
\ The state set to n when it is 0 (true), else left (false).
: take ( addr n -- flag ) over @ if 2drop false exit then swap ! true ;
: take! ( addr n -- ) take 0= if deadlock then ;
\ One more reader, unless written.
: reader ( addr -- flag ) dup @ 0< if drop false exit then 1 swap +! true ;
: done ( x -- box0 ) drop 0 box ;
lf-rt set-current
: io-basemutex-new ( -- m ) 0 sync-new ;
: io-basemutex-lock ( m -- box0 ) state 1 take! 0 box ;
: io-basemutex-try-lock ( m -- u8 ) state 1 take 1 and ;
: io-basemutex-unlock ( m -- box0 ) state 0 swap ! 0 box ;
synonym io-baserecmutex-new io-basemutex-new ( -- m )
: io-baserecmutex-lock ( m -- box0 ) state 1 swap +! 0 box ;
: io-baserecmutex-try-lock ( m -- u8 ) state 1 swap +! 1 ;
: io-baserecmutex-unlock ( m -- box0 ) state dup @ 1- 0 max swap ! 0 box ;
synonym io-basesharedmutex-new io-basemutex-new ( -- m )
: io-basesharedmutex-write ( m -- box0 ) state -1 take! 0 box ;
: io-basesharedmutex-try-write ( m -- u8 ) state -1 take 1 and ;
synonym io-basesharedmutex-unlock-write io-basemutex-unlock ( m -- box0 )
: io-basesharedmutex-read ( m -- box0 ) state reader 0= if deadlock then 0 box ;
: io-basesharedmutex-try-read ( m -- u8 ) state reader 1 and ;
synonym io-basesharedmutex-unlock-read io-baserecmutex-unlock ( m -- box0 )
synonym io-condvar-new io-basemutex-new ( -- c )
: io-condvar-wait ( c m -- box0 )
  2drop s" deadlock: Condvar.wait with no other thread to notify it" internal-panic ;
: io-condvar-notify-one ( c -- box0 ) done ;
: io-condvar-notify-all ( c -- box0 ) done ;

\ ---- promises
lf-rt-private set-current
begin-structure /promise field: promise-header field: promise-m-result end-structure
\ lean_promise_new's internal panic, its message in pieces (object.cpp 1306-1311).
: no-manager ( -- ) s" INTERNAL PANIC: `IO.Promise.new` called before" err-type
  s"  the task manager is running; this typically happens when called" err-type
  s"  (directly or transitively, e.g. via `IO.CancelToken.new`)" err-type
  s"  from an `initialize` block." err-type
  s\"  Construct lazily on first use instead.\n" err-type rt-internal-panic throw ;
: promised ( p -- addr ) promise-m-result @ task-m-value ;
\ Lean's panic (printed even with messages off) and its endless sleep, which one thread
\ never wakes from: an internal panic, unless exit-on-panic ends the run first.
: dropped ( -- ) s" PANIC: Promise.result!: promise has been dropped" err-type
  s\"  without ever being resolved\n" err-type ?exit-on-panic
  s" deadlock: a promise's value waited for forever" internal-panic ;
lf-rt set-current
: io-promise-new ( -- p ) io-initializing if no-manager then
  0 task-pure tag-promise 0 /promise alloc-small tuck promise-m-result ! ;
: io-promise-resolve ( v p -- box0 )
  promised dup @ if drop dec 0 box exit then swap 1 ctor-1 swap ! 0 box ;
: io-promise-result-opt ( p -- t ) promise-m-result @ dup inc ;
: option-get-or-block ( opt -- v )
  dup scalar? if drop dropped then dup 0 ctor-get dup inc swap dec ;
rt-close
base !
