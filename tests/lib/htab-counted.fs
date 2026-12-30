\ Unit tests of the statistics of src/lib/htab.fs, which only a program that defines
\ htab-counting before the load keeps, as here: finds, the occupied slots they compare and
\ the doublings, counted exactly; none by a frozen table, which several tasks may find in
\ at once; and with them how few slots a memo's finds compare when its keys (lib/memo.fs)
\ differ only in their high bits, or in their second cell. That a program without the word
\ counts nothing is asked in tests/lib/htab.fs.
include ../support/tester.fs
create htab-counting
require ../../src/lib/memo.fs
lf-lib-private order+

\ Entry n is the number n, and every entry's run starts at slot 0.
: same-start ( n htab -- h ) 2drop 0 ;
: the-number ( n key htab -- flag ) drop = ;
create hooks /htab-hooks allot  ' same-start ' the-number hooks htab-hooks!
create t /htab allot
: found? ( n -- flag ) 0 t htab-find nip ;
: add ( n -- ) t htab-ready drop  dup 0 t htab-find drop t htab-put ;
T{ 2 hooks t htab-init  t htab-stats -> outcome-ok 0 0 0 }T
\ The k-th add compares the k-1 slots before it; the fourth doubles the table, whose
\ entries are placed without a find.
T{ 0 add 1 add 2 add  t htab-stats -> 3 3 0 }T
T{ 3 add  t htab-stats -> 4 6 1 }T
T{ 0 found? 3 found? 9 found?  t htab-stats -> true true false 7 15 1 }T
\ Frozen: it finds, and counts nothing.
T{ t htab-freeze  3 found? 9 found?  t htab-stats -> true false 7 15 1 }T
t htab-free

\ 500 keys that differ only in their high bits (cells of more than 32 bits): their 500
\ finds compare a few slots each, not hundreds.
\ (By the key's address: that way's hash serves a key on the stack too, tests/lib/memo.fs,
\ and only its finds are counted.)
create m /memo allot   create k 2 cells allot
: put ( x k1 k2 memo -- ) >r k cell+ ! k ! k r> memo-put drop ! ;
: high ( i -- x ) 16 lshift 16 lshift ;
: spread ( n memo -- ) swap 0 ?do i i high 7 + 0 3 pick put loop drop ;
: finds-compared ( memo -- finds compared ) memo-table htab-stats drop ;
1 high 0<> [if]
T{ 1 1 m memo-init -> outcome-ok }T
T{ 500 m spread m memo-count m finds-compared 3000 < -> 500 500 true }T
m memo-free
\ And from bit 48 up alone.
: spread-high ( n memo -- ) swap 0 ?do i i high 16 lshift 0 3 pick put loop drop ;
T{ 1 1 m memo-init -> outcome-ok }T
T{ 500 m spread-high m memo-count m finds-compared 3000 < -> 500 500 true }T
m memo-free
[then]
\ The same of keys of two cells that differ only in the second: every cell of a key counts.
: spread-2 ( n memo -- ) swap 0 ?do i 5 i 3 pick put loop drop ;
T{ 2 1 m memo-init -> outcome-ok }T
T{ 500 m spread-2 m memo-count m finds-compared 3000 < -> 500 500 true }T
m memo-free
bye
