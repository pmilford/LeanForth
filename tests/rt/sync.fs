\ Unit tests of src/rt/sync.fs (mutexes, condition variables and promises on one thread),
\ loaded with the runtime's checks on (lf-rt-check: a freed object is poisoned, tag 255):
\ each lock's state after each operation, its stack effect (rs-checked), a lock that one
\ thread would wait for forever refused as an internal panic, borrowed arguments left
\ counted, and a promise's task resolved once, with none when the promise is freed
\ unresolved. Against pinned Lean: tests/il/fixtures/Sync.lean (tests/il/run-fixtures.py).
include ../support/tester.fs
include ../support/checks.fs
: lf-rt-check ( -- ) ;
require ../../src/rt/sync.fs
require ../../src/rt/externs.fs   \ io-mark-end-initialization
lf-rt order+ lf-rt-private order+

: refused ( i*x xt -- code ) catch >r depth 0 ?do drop loop r> ;
: leaf ( -- o ) 0 0 0 alloc-ctor ;
: dead? ( o -- flag ) ptr-tag tag-reserved = ;
: state@ ( m -- n ) state @ ;

\ ---- base mutexes: new, try-lock, lock, unlock
T{ io-basemutex-new dup ptr-tag swap state@ -> tag-external 0 }T
T{ io-basemutex-new dup ' io-basemutex-try-lock rs-checked over state@ rot
   ' io-basemutex-try-lock rs-checked -> 1 1 0 }T
T{ io-basemutex-new dup io-basemutex-lock swap state@ -> 0 box 1 }T
T{ io-basemutex-new dup io-basemutex-lock drop ' io-basemutex-lock refused
   -> rt-deadlock }T
T{ io-basemutex-new dup io-basemutex-lock drop dup io-basemutex-unlock swap
   io-basemutex-try-lock -> 0 box 1 }T
T{ io-basemutex-new dup io-basemutex-unlock swap state@ -> 0 box 0 }T  \ unlocked twice: free
T{ io-basemutex-new dup rc@ swap dup io-basemutex-try-lock drop rc@ -> 1 1 }T  \ borrowed
T{ io-basemutex-new dup dec dead? -> true }T

\ ---- recursive mutexes: the one thread holds every lock
T{ io-baserecmutex-new dup io-baserecmutex-lock over io-baserecmutex-lock rot state@
   -> 0 box 0 box 2 }T
T{ io-baserecmutex-new dup io-baserecmutex-lock drop dup io-baserecmutex-try-lock swap
   state@ -> 1 2 }T
T{ io-baserecmutex-new dup io-baserecmutex-lock drop dup io-baserecmutex-unlock drop
   dup io-baserecmutex-unlock swap state@ -> 0 box 0 }T  \ one unlock too many: still 0
T{ io-baserecmutex-new ' io-baserecmutex-try-lock rs-checked -> 1 }T

\ ---- shared mutexes: written (-1) or read n times
T{ io-basesharedmutex-new dup io-basesharedmutex-read drop dup io-basesharedmutex-read
   drop dup state@ swap io-basesharedmutex-try-write -> 2 0 }T
T{ io-basesharedmutex-new dup io-basesharedmutex-read drop
   ' io-basesharedmutex-write refused -> rt-deadlock }T
T{ io-basesharedmutex-new dup io-basesharedmutex-write drop dup state@ swap
   io-basesharedmutex-try-read -> -1 0 }T
T{ io-basesharedmutex-new dup io-basesharedmutex-write drop
   ' io-basesharedmutex-read refused -> rt-deadlock }T
T{ io-basesharedmutex-new dup io-basesharedmutex-try-write drop dup
   io-basesharedmutex-unlock-write drop dup io-basesharedmutex-try-read swap state@ -> 1 1 }T
T{ io-basesharedmutex-new dup io-basesharedmutex-try-read drop dup
   io-basesharedmutex-unlock-read drop dup io-basesharedmutex-unlock-read swap state@
   -> 0 box 0 }T
T{ io-basesharedmutex-new ' io-basesharedmutex-try-write rs-checked
   -> 1 }T

\ ---- condition variables: a wait that none can end (those that end: tests/rt/waits.fs)
T{ io-condvar-new dup io-condvar-notify-one over io-condvar-notify-all rot rc@
   -> 0 box 0 box 1 }T
T{ io-condvar-new io-basemutex-new ' io-condvar-wait refused -> rt-deadlock }T

\ ---- promises: refused while there is no task manager, as Lean's (the initialisers
\ run before init-task-manager)
T{ ' io-promise-new refused -> rt-internal-panic }T
\ its message, lean_promise_new's (object.cpp 1306-1311), built of pieces (review tr-p3a R1)
T{ no-manager-text cell-count s" `IO.Promise.new` called before the task manager is running; this typically happens when called (directly or transitively, e.g. via `IO.CancelToken.new`) from an `initialize` block. Construct lazily on first use instead." compare -> 0 }T
io-mark-end-initialization
T{ ' io-promise-new refused -> rt-internal-panic }T
init-task-manager
: task-of ( p -- t ) io-promise-result-opt ;
: resolved ( t -- v ) task-m-value @ ;
T{ io-promise-new dup ptr-tag swap task-of dup rc@ swap resolved -> tag-promise 2 0 }T
\ never resolved, nothing queued to resolve it: a deadlock
T{ io-promise-new task-of ' task-get refused -> rt-deadlock }T
\ A promise's task is promised (1) until it is resolved, then finished (2), as
\ lean_io_get_task_state answers (review tr-p3a H1).
T{ io-promise-new dup task-of io-get-task-state 5 box rot tuck io-promise-resolve drop
   task-of io-get-task-state -> 1 2 }T
T{ io-promise-new 5 box over io-promise-resolve swap task-of task-get dup obj-tag swap
   0 ctor-get -> 0 box 1 5 box }T
\ resolved twice: the first value kept, the second let go
T{ io-promise-new leaf over io-promise-resolve drop leaf tuck swap io-promise-resolve swap
   dead? -> 0 box true }T
T{ io-promise-new 3 box over ' io-promise-resolve rs-checked swap rc@ -> 0 box 1 }T
\ freed unresolved: none (box 0) for whoever holds its task, which stays live
T{ io-promise-new dup task-of swap dec dup resolved swap dup dead? swap dec -> 0 box false }T
T{ io-promise-new 4 box over io-promise-resolve drop dup task-of swap dec resolved obj-tag
   -> 1 }T  \ freed resolved: still some
T{ io-promise-new dup task-of swap dec dup dec dead? -> true }T  \ the last count
T{ io-promise-new dup task-of drop task-of rc@ -> 3 }T

\ ---- option-get-or-block: some's value, none a panic that never returns
T{ 6 box 1 ctor-1 option-get-or-block -> 6 box }T
\ some's value taken: the same object, the option freed, the value's count as before.
: taken ( -- same? freed? rc )
  leaf dup 1 ctor-1 dup >r option-get-or-block tuck = r> dead? rot rc@ ;
T{ taken -> true true 1 }T
T{ 0 box ' option-get-or-block refused -> rt-deadlock }T

\ A promise freed inside unswitched: its sync task is queued, and runs only afterwards.
variable ran-7
: seven ( v w -- v' ) 2drop 1 ran-7 +! 7 box ;
: dependent ( p -- t ) task-of ['] seven 2 0 alloc-closure swap 0 box 1 io-map-task ;
T{ io-promise-new dup dependent swap dec io-get-task-state ran-7 @ -> 2 1 }T
T{ io-promise-new dup dependent swap ' dec unswitched  ran-7 @ over io-get-task-state pin-broken?
   3 roll task-get-own ran-7 @ -> 1 0 false 7 box 2 }T

\ A reference has its new value before the old one is let go: a promise freed so runs its sync
\ task, which reads the reference.
0 value its-ref   variable read-8
: reads-ref ( v w -- v' ) 2drop its-ref st-ref-get unbox read-8 ! 0 box ;
: promise-in-ref ( -- t ) io-promise-new dup task-of ['] reads-ref 2 0 alloc-closure swap
  0 box 1 io-map-task  swap st-mk-ref to its-ref ;
T{ promise-in-ref its-ref 8 box st-ref-put swap io-get-task-state read-8 @ -> 0 box 2 8 }T

\ The header's example.
T{ io-basemutex-new dup io-basemutex-try-lock over io-basemutex-try-lock rot
   io-basemutex-unlock -> 1 0 0 box }T
cr .( src/rt/sync.fs: all tests passed) cr
bye
