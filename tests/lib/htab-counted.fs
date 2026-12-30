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
[then]
\ The same of keys of two cells that differ only in the second: every cell of a key counts.
: spread-2 ( n memo -- ) swap 0 ?do i 5 i 3 pick put loop drop ;
T{ 2 1 m memo-init -> outcome-ok }T
T{ 500 m spread-2 m memo-count m finds-compared 3000 < -> 500 500 true }T
m memo-free

\ ---- Families of keys that a run or a file makes, at sizes where a table shows a hash that
\ brings many keys together (reviews of 30 December 2026: folded by 48 bits, 90,000 keys
\ i * 2^32 passed 12,232 slots for a search, folded by 32 45,000 keys i * 2^48 22,500).
\ Slots compared for each key put, as the table grows: at most 4 (it is 0.3 to 2.4);
\ asked after each 1,000 keys, so that a hash that fails here fails soon.
1 high 0<> [if]
defer key-i ( i -- k1 k2 )
variable by   \ a shift or a step
: shifted ( i -- k1 k2 ) by @ lshift 1 ;         \ as a literal of one limb is kept
: address ( i -- k1 k2 ) by @ * $7F3A high + 0 ;
: multiple ( i -- k1 k2 ) by @ * 1 ;             \ round numbers
: grid ( i -- k1 k2 ) 300 /mod ;                 \ pairs of small numbers
: neighbours ( i -- k1 k2 ) dup 1+ ;
: input-ids ( i -- k1 k2 ) invert 0 ;
: few? ( -- flag ) m finds-compared 4 rot * > 0= ;
: puts-few? ( n -- flag )
  true swap 0 ?do i i 1+ key-i m put
    i 1000 mod 999 = if few? 0= if drop false leave then then loop  few? and ;
: family ( n x xt -- flag )   \ as keys of one cell and of two
  is key-i by !  true 3 1 do i 1 m memo-init drop
    over puts-few? and m memo-free loop nip ;
T{ 90000 20 ' shifted family  90000 32 ' shifted family  90000 40 ' shifted family
   60000 48 ' shifted family  4000 52 ' shifted family -> true true true true true }T
T{ 90000 16 ' address family  90000 64 ' address family  90000 4096 ' address family
   -> true true true }T
T{ 90000 1 ' multiple family  90000 1000 ' multiple family
   90000 1000000000 ' multiple family -> true true true }T
T{ 90000 0 ' input-ids family  300 0 ' neighbours family  90000 0 ' neighbours family
   -> true true true }T
\ (Pairs only: as keys of one cell most of them are one key.)
T{ 2 1 m memo-init drop  ' grid is key-i  90000 puts-few? -> true }T
m memo-free
[then]
bye
