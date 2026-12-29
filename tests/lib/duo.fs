\ Unit tests of src/lib/duo.fs, tables from a pair of cells to one cell: an entry found by
\ both cells of its key and by no other, whatever bits they differ in and wherever the
\ search for its slot starts; values written and read; sets of keys; growth, with every
\ entry kept, in the order they came; a heap that refuses each block in turn (nothing
\ changed, nothing leaked); the record all zero before use and after duo-free; and 4,000
\ random operations against a plain list; tables cut back, emptied, and with wider values.
include ../support/tester.fs
include ../support/checks.fs
include ../support/heap-watch.fs
hex require ../../src/lib/duo.fs base @ decimal constant base-after-load
T{ base-after-load -> 16 }T
T{ [defined] /duo [defined] duo-find [defined] duo@ [defined] duo-claim [defined] duo-met?
   [defined] duo-each [defined] duo-count [defined] duo-free [defined] duo-empty
   [defined] duo-cut [defined] duo-more! [defined] duo-small
   -> true true true true true true true true true true true true }T
T{ [defined] duo-seek [defined] duo-grow [defined] duo-entries -> false false false }T
lf-lib-private order+

create d /duo allot   d /duo erase
: blocks ( -- n ) live-blocks @ ;
: put ( x k1 k2 -- ) d duo-claim throw ! ;
: at ( k1 k2 -- x true | false ) d duo@ ;
: zeroes? ( -- flag ) true /duo 0 ?do d i + c@ 0= and loop ;

\ ---- The header's example.
T{ 49 7 3 put 7 3 at 3 7 at 3 7 d duo-met? d duo-count
   -> 49 true false false outcome-ok 2 }T
d duo-free

\ ---- An empty table holds nothing, finds nothing, and may be freed.
T{ zeroes? 0 0 d duo-find 0 0 at d duo-count blocks d duo-free blocks
   -> true 0 false 0 0 0 }T
T{ :noname 1+ ; d duo-each -> }T

\ ---- A new entry's value is 0, also where the memory held something; an old one is found
\ with what was written; a key of zeroes is a key.
T{ 0 0 d duo-find 0 0 d duo-claim swap @ 0 0 d duo-find @ d duo-count
   -> 0 outcome-ok 0 0 1 }T
T{ 5 0 0 put 0 0 at 6 0 0 put 0 0 at d duo-count -> 5 true 6 true 1 }T
T{ 0 0 d duo-claim drop 0 0 d duo-find = -> true }T
\ Both cells count, in their order; the high bits of either too.
: high ( -- u ) 1 cell-bits 1- lshift ;
T{ 1 1 2 put 2 2 1 put 3 1 high put 4 high 1 put 5 1 0 put
   1 2 at 2 1 at 1 high at high 1 at 1 0 at 1 1 at 2 2 at 0 1 at high high at
   -> 1 true 2 true 3 true 4 true 5 true false false false false }T
d duo-free
T{ zeroes? blocks -> true 0 }T

\ ---- A set: there before, or there from now on. The entry is one that duo-find finds.
T{ 4 5 d duo-met? 4 5 d duo-met? 5 4 d duo-met? d duo-count 4 5 d duo-find @
   -> false outcome-ok true outcome-ok false outcome-ok 2 0 }T
d duo-free

\ ---- Growth at 8, 16, .. entries: every entry kept, with its value, in the order they
\ came; at most half of the slots taken.
: filled ( n -- ) 0 ?do i 3 * i 16 * i 7 and put loop ;
: wrong ( n -- k ) 0 swap 0 ?do i 16 * i 7 and at if i 3 * <> else true then - loop ;
: slots ( -- n ) d duo-mask @ 1+ ;
: taken ( -- n ) 0 slots 0 ?do d duo-index @ i cells + @ 0<> - loop ;
: half? ( -- flag ) taken d duo-count = d duo-count 2* slots u> 0= and ;
T{ 8 filled slots 8 wrong half? 9 filled slots 9 wrong half? -> 16 0 true 32 0 true }T
T{ 16 filled slots 17 filled slots 17 wrong half? -> 32 64 0 true }T
T{ 5000 filled d duo-count 5000 wrong 5000 16 * 0 at half? -> 5000 0 false true }T
: in-order ( n a-addr -- n+1 | -1 ) @ over 3 * = if 1+ else drop -1 then ;
T{ 0 ' in-order d duo-each -> 5000 }T
T{ blocks d duo-free blocks zeroes? -> 2 0 true }T

\ ---- Collisions: keys of one home slot, the last slot, so that the search goes round.
: last-home? ( k -- flag ) 0 d duo-home 15 = ;
: next-last ( k -- k' ) begin 1+ dup last-home? until ;
T{ 0 0 0 put -> }T
0 next-last constant c1   c1 next-last constant c2   c2 next-last constant c3
T{ 1 c1 0 put 2 c2 0 put c3 0 at c3 0 d duo-find c1 0 at c2 0 at
   -> false 0 1 true 2 true }T
T{ 3 c3 0 put c3 0 at c2 0 at c1 0 at 0 0 at slots -> 3 true 2 true 1 true 0 true 16 }T
d duo-free

\ ---- Keys as walks have them, addresses 16 apart with a small depth, spread: a hit costs
\ few steps. (Slots between the home slot and the entry's, over all entries.)
: home-of ( k1 k2 -- i ) d duo-home ;
: slot-of ( k1 k2 -- i )
  d duo-find 2 cells - d duo-entries slab-base - 1+
  slots 0 ?do dup d duo-index @ i cells + @ = if drop i unloop exit then loop drop -1 ;
: steps ( k1 k2 -- n ) 2dup slot-of -rot home-of - d duo-mask @ and ;
: all-steps ( n -- sum ) 0 swap 0 ?do i 16 * i 7 and steps + loop ;
T{ 1000 filled 1000 all-steps 1000 < -> true }T
d duo-free
\ The same node at many depths, the depth in the high half of the cell.
: high-half ( i -- k ) cell-bits 2/ lshift ;
: deep-steps ( n -- sum ) 0 swap 0 ?do 4096 i high-half steps + loop ;
: deep-fill ( n -- ) 0 ?do i 4096 i high-half put loop ;
T{ 500 deep-fill 500 deep-steps 500 < d duo-count -> true 500 }T
d duo-free

\ ---- A heap that refuses: full, nothing changed (the same entries, no block more), and
\ the same call goes through afterwards. The first entry needs two blocks, growth two.
: refused ( k k1 k2 -- a-addr outcome ) rot heap-refusals ! d duo-claim ;
T{ 1 5 5 refused d duo-count 5 5 at -> 0 outcome-full 0 false }T
T{ 2 5 5 refused d duo-count 5 5 at -> 0 outcome-full 0 false }T
T{ d duo-free zeroes? blocks -> true 0 }T        \ what the refused call had made
T{ 2 heap-refusals ! 5 5 d duo-met? d duo-count -> false outcome-full 0 }T
T{ 5 5 d duo-met? 5 5 d duo-met? -> false outcome-ok true outcome-ok }T
d duo-free
T{ 16 filled 1 9 9 refused d duo-count 16 wrong 9 9 at slots -> 0 outcome-full 16 0 false 32 }T
T{ 2 9 9 refused d duo-count 16 wrong 9 9 at slots -> 0 outcome-full 16 0 false 32 }T
T{ 1 heap-refusals ! 9 9 d duo-met? 16 wrong -> false outcome-full 0 }T
T{ 7 9 9 put 9 9 at 16 wrong d duo-count slots blocks -> 7 true 0 17 64 2 }T
T{ d duo-free blocks zeroes? -> 0 true }T

\ ---- A cut leaves the oldest entries, each found with its value, and the others not; the
\ room they had is there again. A cut to as many as there are, or more, changes nothing.
T{ 100 filled 40 d duo-cut d duo-count 40 wrong half? 40 16 * 40 7 and at
   -> 40 0 true false }T
T{ 100 filled d duo-count 100 wrong slots half? -> 100 0 256 true }T
T{ 100 d duo-cut 101 d duo-cut d duo-count 100 wrong -> 100 0 }T
T{ 99 d duo-cut d duo-count 99 wrong 99 16 * 99 7 and at -> 99 0 false }T   \ one entry less
T{ 0 d duo-cut d duo-count 0 0 at 0 0 d duo-find 3 filled 3 wrong -> 0 false 0 0 }T
d duo-free
T{ 0 d duo-cut 5 d duo-cut blocks zeroes? -> 0 true }T   \ one that never held an entry

\ ---- Emptied: nothing is found, and the memory stays for the next entries; a table of
\ more than duo-small slots gives it back.
T{ 100 filled blocks d duo-empty d duo-count blocks 0 0 at taken slots
   -> 2 0 2 false 0 256 }T
T{ 100 filled 100 wrong blocks d duo-empty d duo-empty d duo-count -> 0 2 0 }T
d duo-free
T{ duo-small 2/ filled slots d duo-empty blocks -> duo-small 2 }T
T{ duo-small 2/ 1+ filled slots d duo-empty blocks zeroes? -> duo-small 2* 0 true }T
T{ d duo-empty blocks -> 0 }T
\ (Also one whose entries were cut away before.)
T{ duo-small filled 0 d duo-cut slots blocks d duo-empty blocks zeroes? -> duo-small 2* 2 0 true }T

\ ---- Wider values: all cells of a new one 0, each entry's apart, kept over growth, a cut
\ and an emptying; the number stays when the table is freed.
2 d duo-more!
: wide-put ( x k -- ) dup d duo-claim throw {: x a :} x a ! x 1+ a cell+ ! x 2 + a 2 cells + ! ;
: wide-at ( k -- x y z ) dup d duo-find {: a :} a @ a cell+ @ a 2 cells + @ ;
: wide-wrong ( n -- k ) 0 swap 0 ?do i wide-at i 10 * 2 + = swap i 10 * 1+ = and swap i 10 * = and 0= - loop ;
: wide-filled ( n -- ) 0 ?do i 10 * i wide-put loop ;
T{ 50 wide-filled 50 wide-wrong 20 d duo-cut 20 wide-wrong d duo-count -> 0 0 20 }T
T{ 20 20 d duo-claim throw dup @ swap cell+ dup @ swap cell+ @ -> 0 0 0 }T
T{ d duo-free d duo-more @ 30 wide-filled 30 wide-wrong -> 2 0 }T
\ A new width for a table that has entries, or that was emptied and keeps its memory: they
\ and it are gone, and no value runs into the next. The same width changes nothing.
T{ 2 d duo-more! 30 wide-wrong d duo-count -> 0 30 }T
T{ 0 d duo-more! d duo-count blocks -> 0 0 }T
T{ 5 7 0 put d duo-empty blocks 2 d duo-more! 40 wide-filled 40 wide-wrong -> 2 0 }T
d duo-free 0 d duo-more!
T{ zeroes? blocks -> true 0 }T

\ ---- A record that moved is the same table; two tables are two.
create d2 /duo allot
T{ 100 filled d d2 /duo move 48 3 d2 duo@ d2 duo-count -> 9 true 100 }T
d2 /duo erase
T{ 48 3 d2 duo@ 1 48 3 d2 duo-claim throw ! 48 3 d2 duo@ 48 3 at -> false 1 true 9 true }T
d duo-free d2 duo-free
T{ blocks -> 0 }T

\ ---- 4,000 random operations on keys of few values, against a list searched from its start.
create pairs 3 cells 4000 * allot   variable pairs-used
: nth-pair ( i -- a-addr ) 3 cells * pairs + ;
: in-list ( k1 k2 -- a-addr | 0 )
  pairs-used @ 0 ?do
    2dup i nth-pair cell+ @ = swap i nth-pair @ = and
    if 2drop i nth-pair 2 cells + unloop exit then
  loop 2drop 0 ;
: list-put ( x k1 k2 -- )
  2dup in-list ?dup 0= if
    pairs-used @ nth-pair 1 pairs-used +!  2dup cell+ ! 2 pick over ! 2 cells + then
  nip nip ! ;
variable rseed  12345 rseed !
: any-below ( n -- 0..n-1 ) rseed @ 1103515245 * 12345 + $7FFFFFFF and dup rseed ! 8 rshift swap mod ;
: same-at? ( k1 k2 -- flag )
  2dup in-list -rot d duo-find 2dup 0= swap 0= <> if 2drop false exit then
  dup if @ swap @ = else 2drop true then ;
: step ( i -- flag )
  40 any-below 16 * 30 any-below {: i k1 k2 :}
  3 any-below if i k1 k2 put i k1 k2 list-put else k1 k2 d duo-met? throw k1 k2 in-list 0<> =
    k1 k2 in-list 0= if 0 k1 k2 list-put then 0= if false exit then then
  40 any-below 16 * 30 any-below same-at? ;
: model ( n -- bad ) 0 swap 0 ?do i step 0= - loop ;
T{ 4000 model d duo-count pairs-used @ = -> 0 true }T
d duo-free
T{ blocks depth -> 0 1 }T
cr .( src/lib/duo.fs: all tests passed) cr bye
