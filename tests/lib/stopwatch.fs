\ Unit tests of src/lib/stopwatch.fs: each moment charged to one part, the innermost; the parts
\ add up to the whole; recursion; a THROW; the caller's stack. Any wall clock runs on while
\ `ms` waits; processor time is used by a loop.
include ../support/tester.fs
require ../../src/lib/stopwatch.fs
lf-lib order+ lf-lib-private order+
decimal
3 constant parts
create sw parts /stopwatch allot
: fresh ( -- ) sw parts /stopwatch erase 0 sw sw-start ;
: wall ( part -- us ) sw sw-time nip ;
: cpu ( part -- us ) sw sw-time drop ;
: at-least? ( n min -- flag ) >= ;
\ A wait of 100 s on the watch's clock alone, so that no limit here is near what a busy
\ machine adds to it by itself (below 10 s).
: clock-set-on ( us -- ) negate s>d sw sw-steady steady-taken d+! ;
: waits ( -- ) 100000000 clock-set-on ;
: works ( -- ) cputime d+ drop begin cputime d+ drop over - 20000 > until drop ;

T{ 0 /stopwatch 7 cells = 3 /stopwatch 13 cells = -> true true }T
\ Only the part running is charged; nothing before sw-start.
fresh  ' waits 1 sw sw-in  sw sw-lap
T{ 1 wall 100000000 at-least? 0 wall 10000000 < 2 sw sw-time -> true true 0 0 }T
\ Waiting is no processor time; work is both.
fresh  :noname 300 ms ; 1 sw sw-in  sw sw-lap
T{ 1 wall 300000 at-least? 1 cpu 290000 < -> true true }T
fresh  ' works 2 sw sw-in  sw sw-lap
T{ 2 cpu 20000 at-least? 2 wall 0> 1 sw sw-time -> true true 0 0 }T
\ Nested: the inner part's time is not the outer's, which goes on after it.
: outer ( -- ) waits ['] waits 2 sw sw-in waits ;
fresh  ' outer 1 sw sw-in  sw sw-lap
T{ 1 wall 200000000 at-least? 2 wall 100000000 at-least? 0 wall 10000000 <
   1 wall 210000000 < 2 wall 110000000 < -> true true true true true }T
\ The parts add up to the whole.
create whole 2 cells allot
fresh sw sw-last cell+ @ whole !
' outer 1 sw sw-in  sw sw-lap
T{ 0 wall 1 wall + 2 wall +  sw sw-last cell+ @ whole @ - = -> true }T
\ A part inside itself; the part before it runs again after it.
: deep ( n -- ) recursive ?dup if 1- ['] deep 1 sw sw-in then ;
T{ fresh 5 ' deep 1 sw sw-in sw sw-part @ -> 0 }T
\ The wall clock set back by 1000 s: the time around the step is lost, no more, and none is
\ negative.
: set-back ( -- ) -1000000000 clock-set-on ;
fresh  :noname set-back waits sw sw-lap ; 1 sw sw-in  sw sw-lap
T{ 1 wall 10000000 < 1 wall 0< -> true false }T
' waits 2 sw sw-in  sw sw-lap
T{ 2 wall 100000000 at-least? 2 wall 110000000 < -> true true }T
\ xt finds the caller's stack and leaves its own; a THROW is passed on, the part left.
T{ fresh 3 4 ' + 1 sw sw-in -> 7 }T
: fails ( -- ) waits -77 throw ;
: caught ( -- code ) ['] fails 1 sw ['] sw-in catch >r 2drop drop r> ;
T{ fresh caught sw sw-part @ 1 wall 20000 at-least? -> -77 0 true }T
cr .( src/lib/stopwatch.fs: all tests passed) cr bye
