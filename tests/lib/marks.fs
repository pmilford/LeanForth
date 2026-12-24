\ Unit tests of src/lib/marks.fs: marks that go with each new pass, more numbers and fewer
\ in the next one, no room, the last pass, and the memory given back.
include ../support/tester.fs
require ../../src/lib/marks.fs
include ../support/copy-coverage.fs
lf-lib order+ lf-lib-private order+
decimal

create seen /marks allot   seen /marks erase
: mark ( i -- ) seen mark-on ;
: on? ( i -- flag ) seen mark-on? ;
: start ( n -- outcome ) seen marks-start ;
\ How many of the numbers below n are marked.
: on# ( n -- k ) 0 swap 0 ?do i on? if 1+ then loop ;
T{ 10 start 10 on# -> outcome-ok 0 }T
T{ 0 mark 7 mark 7 mark 0 on? 7 on? 9 on? 10 on# -> true true false 2 }T
\ A new pass has none of them; the same number marked again counts for it alone.
T{ 10 start 10 on# 7 mark 7 on? 0 on? -> outcome-ok 0 true false }T
\ More numbers: the old and the new ones are free, also where the block had room before.
T{ 11 start 11 on# 10 mark 10 on? -> outcome-ok 0 true }T
T{ 5000 start 5000 on# 4999 mark 5000 on# -> outcome-ok 0 1 }T
\ Fewer, then as many again: what an earlier pass marked beyond them is not marked.
T{ 3 start 3 on# 2 mark 5000 start 5000 on# -> outcome-ok 0 outcome-ok 0 }T
T{ 0 start 5000 start 5000 on# -> outcome-ok outcome-ok 0 }T
\ No room: nothing changes, and the next pass is as after any other.
T{ 6 start 5 mark max-n 2/ start 5 on? 4 on? -> outcome-ok outcome-full true false }T
T{ 5000 start 5000 on# -> outcome-ok 0 }T
\ After the last pass number there is no other: refused, each time, and nothing is marked.
T{ 5 mark max-n seen marks-pass ! 5 mark 5 on? 6 start 5000 on# 6 start
   -> true outcome-full 0 outcome-full }T
\ Given back, it begins anew.
T{ seen marks-free 4 start 4 on# 3 mark 4 on# -> outcome-ok 0 1 }T
seen marks-free
T{ seen marks-passes slab-live? seen marks-pass @ -> false 0 }T
cr .( src/lib/marks.fs: all tests passed) cr bye
