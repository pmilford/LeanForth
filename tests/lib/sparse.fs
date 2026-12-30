\ Unit tests of src/lib/sparse.fs, sparse arrays of 32-bit numbers: the header's example;
\ an array never opened, opened, freed; indexes with no value, in a page with one, past the
\ end, below 0; the largest value; pages in any order; room asked twice, and room alone; the
\ heap refusing each of the three blocks that grow (full, every value kept); a copy of the
\ record; 20,000 random operations against a plain array.
\ Loaded under HEX: the module must not depend on BASE.
include ../support/tester.fs
include ../support/checks.fs
include ../support/heap-watch.fs
hex require ../../src/lib/sparse.fs base @ decimal constant base-after-load
T{ base-after-load -> 16 }T
T{ [defined] sparse-index [defined] sparse-zeros [defined] sparse-page -> false false false }T
create s /sparse allot   s /sparse erase
: put ( u i -- outcome ) dup s sparse-room dup ok? if >r s sparse! r> else nip nip then ;
: at ( i -- u ) s sparse@ ;
: pages ( -- n ) s sparse-pages-part nip 16 / ;

\ ---- Never opened, opened, freed.
T{ 0 at 5 at -1 at -> 0 0 0 }T
T{ s sparse-open 0 at 15 at 16 at pages -> outcome-ok 0 0 0 1 }T
T{ 7 100000 put 100000 at 99999 at 100001 at 5000000 at pages -> outcome-ok 7 0 0 0 2 }T
T{ s sparse-free live-blocks @ 100000 at 0 at -> 0 0 0 }T

\ ---- Pages in any order, the largest value, a value written over, one taken back.
T{ s sparse-open -> outcome-ok }T
T{ u32-mask 33 put 1 0 put 2 15 put 3 16 put 4 31 put
   -> outcome-ok outcome-ok outcome-ok outcome-ok outcome-ok }T
T{ 0 at 1 at 14 at 15 at 16 at 17 at 31 at 32 at 33 at 34 at 47 at 48 at
   -> 1 0 0 2 3 0 4 0 u32-mask 0 0 0 }T
T{ pages 9 33 put 33 at 0 33 put 33 at pages -> 4 outcome-ok 9 outcome-ok 0 4 }T
T{ -1 at max-n at max-n invert at -> 0 0 0 }T
\ Room alone changes no value, and a second time takes nothing.
T{ 40 s sparse-room pages 40 s sparse-room pages 40 at -> outcome-ok 4 outcome-ok 4 0 }T
T{ 64 s sparse-room pages 64 s sparse-room pages 64 at 16 at
   -> outcome-ok 5 outcome-ok 5 0 3 }T
\ A copy of the record reads the same array; its parts are the first one's.
create s2 /sparse allot   s s2 /sparse move
T{ 16 s2 sparse@ s2 sparse-pages-part s sparse-pages-part d= s2 sparse-index-part
   s sparse-index-part d= -> 3 true true }T
T{ s sparse-free live-blocks @ -> 0 }T

\ ---- The heap refuses: the array's making; the index's growth; the pages' growth.
: refusing ( xt -- i*x ) 1 heap-refusals ! execute 0 heap-refusals ! ;
T{ :noname s sparse-open ; refusing 3 at s sparse-free live-blocks @ -> outcome-full 0 0 }T
\ Refused, it takes no value: page 0 would be the first one given out, and be written.
T{ :noname s sparse-open ; refusing 35 s sparse-room 3 at 35 at live-blocks @
   -> outcome-full outcome-invalid 0 0 0 }T
T{ s sparse-open 6 3 put -> outcome-ok outcome-ok }T
T{ :noname 8 1000000 put ; refusing 3 at 1000000 at -> outcome-full 6 0 }T
\ Pages until the next one needs a larger block (its index has room already).
lf-lib-private order+
: pages-full? ( -- flag ) s sparse-pages dup slab-capacity swap slab-count - 16 < ;
order-
T{ 100000 s sparse-room -> outcome-ok }T
: next-page ( -- i ) pages 16 * ;
: filled ( -- ) begin pages-full? 0= while 1 next-page put drop repeat ;
filled
T{ :noname 8 next-page put ; refusing next-page at 3 at next-page 16 - at -> outcome-full 0 6 1 }T
T{ 8 next-page put next-page 16 - at -> outcome-ok 8 }T
T{ s sparse-free live-blocks @ -> 0 }T

\ ---- 20,000 random operations against a plain array.
3000 constant reach
create model reach cells allot   model reach cells erase
variable drawn  12345 drawn !
: any ( n -- u ) drawn @ 1103515245 * 12345 + u32-mask and dup drawn ! 8 rshift swap mod ;
: step ( -- outcome ) 1000 any reach any 2dup cells model + ! put ;
: agree? ( -- flag ) true reach 0 do i at i cells model + @ = and loop ;
: steps ( n -- flag ) true swap 0 do step ok? and i 1000 mod 0= if agree? and then loop ;
T{ s sparse-open 20000 steps agree? -> outcome-ok true true }T
T{ s sparse-free live-blocks @ -> 0 }T
.( src/lib/sparse.fs: all tests passed) cr bye
