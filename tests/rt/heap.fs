\ Unit tests of src/rt/heap.fs: the runtime's state is one record of the current context
\ (lib/context.fs), so a task that selects another context has a heap of its own, set up as
\ the main one was right after loading, and a context's blocks are freed with it; the
\ panic switches are the process's, as Lean's (the re-check of S1, L2).
include ../support/tester.fs
include ../support/checks.fs
require ../../src/load/rt.fs
lf-rt order+ lf-rt-private order+

\ Every field word gives an address inside the current context's record.
: in-heap? ( addr -- flag ) rt-heap dup /rt-heap + within ;
T{ classes in-heap? heartbeat in-heap? marking in-heap? arena in-heap? frame in-heap?
   streams in-heap? panic-messages in-heap? exit-on-panic in-heap? -> -1 -1 -1 -1 -1 -1 0 0 }T
T{ rt-heap lf-context @ dup context-bytes + within -> true }T
\ Compiled in place (opt:), a field word gives the address its call gives.
: compiled ( -- a1 .. a6 ) classes page-next heartbeat arena frame streams ;
: called ( -- a1 .. a6 )
  ['] classes ['] page-next ['] heartbeat ['] arena ['] frame ['] streams
  6 0 do 5 roll execute loop ;
T{ compiled called -> called called }T
\ Work in the main context, then a new one: its own counts, classes and arena; the
\ switches the main task set.
: two-pow ( e -- x ) 2 box swap box nat-pow ;
\ Lean's defaults: panics print their message and do not end the process.
T{ panic-messages @ exit-on-panic @ -> true false }T
0 0 16 alloc-small constant main-obj
false panic-messages !  heartbeats@ constant main-beats
context-new throw constant other
other context-use
T{ heartbeats@ panic-messages @ exit-on-panic @ streams @ -> 0 false false 0 }T
T{ 0 0 16 alloc-small dup free-object 0 0 16 alloc-small = heartbeats@ -> true 2 }T
T{ 70 two-pow dup nat>decimal s" 1180591620717411303424" compare swap dec -> 0 }T
T{ ' + 2 0 alloc-closure 3 swap apply-1 4 swap apply-1 -> 7 }T
T{ 0 1 0 alloc-ctor dup 0 7 box ctor-set dup mark-persistent rc@ -> 0 }T
true exit-on-panic !
context-main context-use
\ The main context's state is as it was, but the switch the other task set.
T{ heartbeats@ main-beats - panic-messages @ exit-on-panic @ -> 0 false true }T
false exit-on-panic !
T{ main-obj ptr-tag 0 0 16 alloc-small main-obj <> -> 0 true }T
T{ 64 two-pow nat>decimal s" 18446744073709551616" compare -> 0 }T
\ Freeing the other context runs the teardowns (the arena's memory, the marking stack).
T{ other context-free -> 0 }T
true panic-messages !
cr .( src/rt/heap.fs: all tests passed) cr
bye
