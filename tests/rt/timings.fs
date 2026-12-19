\ The runtime's timings table (docs/development/RUNTIME.md, "Tests and measurements"):
\ hand-written callers of src/rt, each run timed with Gforth's utime and printed in ms.
\ Not part of make test-rt; run it on both engines:
\   gforth tests/rt/timings.fs   gforth-fast tests/rt/timings.fs
require ../../src/load/rt.fs
lf-rt order+

variable t0
: start ( -- ) utime drop t0 ! ;
: ms. ( addr u -- ) utime drop t0 @ - 1000 / . ." ms  " type cr ;
: add2 ( a b -- c ) + ;
: id1 ( a b -- b ) nip ;
\ 1e6 apply-2 of an run-exact closure; 1e6 run-partial applications, each applied again.
: run-exact ( -- ) ['] add2 2 0 alloc-closure 1000000 0 do 1 2 2 pick dup inc apply-2 drop loop dec ;
: run-partial ( -- )
  ['] id1 2 0 alloc-closure 1000000 0 do 1 over dup inc apply-1 2 swap apply-1 drop loop dec ;
: run-pushes ( -- a ) mk-empty-array 1000000 0 do i box array-push loop ;
: run-chain ( -- l ) 0 box 1000000 0 do i box swap list-cons loop ;
\ 1e6 string-push onto one string (in place: exclusive), 1e5 strings hashed.
: run-appends ( -- s ) s" " mk-string 1000000 0 do [char] a string-push loop ;
: run-concat ( -- s ) s" ab" mk-string s" " mk-string 1000000 0 do over string-append loop nip ;
create keys 100000 cells allot
: run-make-keys ( -- ) 100000 0 do s" key-" mk-string i string-of-usize tuck string-append
  swap dec keys i cells + ! loop ;
: run-hash-keys ( -- u ) 0 100000 0 do keys i cells + @ string-hash xor loop ;
: run-free-keys ( -- ) 100000 0 do keys i cells + @ dec loop ;
\ 1e6 Float additions (the bit patterns through the float stack); 1e5 additions of two Nats
\ above 2^64 (the big-number arena), each result freed.
: run-floats ( -- ) 0e float-put 1000000 0 do 1.5e float-put float-add loop drop ;
: big ( -- x ) s" 36893488147419103232" cstr-to-nat ;
: run-bigs ( -- ) big big 100000 0 do 2dup nat-add dec loop dec dec ;

start run-exact s" 1e6 apply-2 of an exact closure" ms.
start run-partial s" 1e6 apply-1 making a partial closure, then apply-1 of it" ms.
start run-pushes s" 1e6 array-push from an empty array" ms.
start dec s" freeing that array" ms.
start run-chain s" making a chain of 1e6 constructors" ms.
start dec s" freeing it" ms.
start run-appends s" 1e6 string-push of a character onto one string" ms.
start dec s" freeing it" ms.
start run-concat s" 1e6 string-append of a two-byte string onto one string" ms.
start dec s" freeing it" ms.
start run-make-keys s" making 1e5 strings key-0 .. key-99999" ms.
start run-hash-keys drop s" string-hash of those 1e5 strings" ms.
start run-free-keys s" freeing them" ms.
start run-floats s" 1e6 float-add" ms.
start run-bigs s" 1e5 nat-add of two Nats above 2^64, each freed" ms.
bye
