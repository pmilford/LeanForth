\ Unit tests of src/bridge/good-parts.fs (ADR 0039): rows put, found and gone through; a
\ table filled as from a file, and each way in which one is no table.
include support.fs
require ../../src/bridge/good-parts.fs
lf-bridge-private order+  wordlist dup order+ set-current
create t /good allot   t /good erase
\ Keys: those of three texts, and one whose first 16 bytes only are the first one's.
create keys 4 sha-digest-bytes * allot
: k-th ( k -- a-addr ) sha-digest-bytes * keys + ;
s" first" 0 k-th forth-sha256   s" second" 1 k-th forth-sha256   s" third" 2 k-th forth-sha256
0 k-th 3 k-th sha-digest-bytes move   0 k-th 20 + c@ 1 xor 3 k-th 20 + c!
create list 8 4 * allot
: list! ( x1 ... xn n -- a-addr n )
  dup {: n :}  begin dup while 1- tuck 4 * list + u32-le! repeat drop  list n ;
: numbers ( key -- x1 ... xn n )
  t good-row dup t row-numbers {: a n :} drop  n 0 ?do i 4 * a + u32-le@ loop n ;
: day-of-key ( key -- day | -1 ) t good-row dup if row-found else drop -1 then ;

T{ t good# 0 k-th t good-row t good-taken -> 0 0 true }T   \ nothing in it, never opened
t good-free
T{ 0 k-th 100 5 9 20 3 list! t good-put  1 k-th 101 0 0 t good-put  2 k-th 102 7 1 list! t good-put
   t good# -> 3 }T
T{ 0 k-th numbers  1 k-th numbers  2 k-th numbers -> 5 9 20 3 0 7 1 }T
T{ 0 k-th day-of-key 1 k-th day-of-key 2 k-th day-of-key -> 100 101 102 }T
\ A key that only begins like one that is there has no row.
T{ 3 k-th t good-row -> 0 }T
\ A row that is there gets the new day, and keeps its numbers and its place.
T{ 0 k-th 200 5 9 20 3 list! t good-put  t good# 0 k-th day-of-key 0 k-th numbers
   -> 3 200 5 9 20 3 }T
T{ ' row-found t good-each -> 200 101 102 }T

\ ---- As from a file: the two slabs filled, the index not there yet.
: reread ( -- flag )   \ the table's own rows
  t good-index memo-free  t good-taken ;
T{ reread  0 k-th numbers 2 k-th numbers 1 k-th day-of-key -> true 5 9 20 3 7 1 101 }T
\ One thing changed, tried, and changed back. (0 k-th's count is at 36, its numbers first.)
: count-of ( k -- a-addr ) t good-at good-count ;
: number-of ( i -- a-addr ) t good-cells slab-at ;
: with-u32 ( x a-addr -- flag )
  dup u32-le@ {: x a was :}  x a u32-le!  reread  was a u32-le! ;
T{ 4 0 count-of with-u32   \ then 20 and 7 are one row's, which do not ascend
   2 0 count-of with-u32  $ffffffff 0 count-of with-u32  0 2 count-of with-u32
   5 2 count-of with-u32 -> false false false false false }T
T{ 5 1 number-of with-u32  4 1 number-of with-u32  20 1 number-of with-u32
   9 2 number-of with-u32  3 0 number-of with-u32  8 0 number-of with-u32
   -> false false false false true true }T
T{ reread -> true }T
\ A key that is there twice: one row's numbers would be taken for the other's.
: twice ( -- flag )   \ the first row gets the third one's key
  0 k-th {: was :}  2 k-th 0 t good-at good-key sha-digest-bytes move  reread
  was 0 t good-at good-key sha-digest-bytes move ;
T{ twice reread -> false true }T
\ The last row's too, and a number more than the rows say.
T{ t good-cells slab-claim-one drop 21 swap u32-le!  reread -> false }T
t good-free
T{ t good# 0 k-th t good-row -> 0 0 }T
t good-open
T{ t good# reread 0 k-th t good-row -> 0 true 0 }T
t good-free
.( src/bridge/good-parts.fs: all tests passed) cr bye
