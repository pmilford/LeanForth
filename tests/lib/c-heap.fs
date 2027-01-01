\ Unit tests of src/lib/c-heap.fs: where the C library's blocks lie before and after, those
\ of a thread too; the steps by which the heap grows; another C library, on which nothing
\ changes; that no program that is started is told of it.
include ../support/tester.fs
require ../../src/lib/c-heap.fs
require ../../src/lib/task.fs
require ../../src/lib/copies.fs
lf-lib order+ lf-lib-private order+
decimal

process-copies? [defined] lib-sym and [if]
12 constant nr-brk
: heap-end ( -- a-addr ) 0 nr-brk call-1 ;
heap-end constant end-then
1000000 constant large
\ Whether a new block lies in the one heap, which ends at heap-end.
: in-heap? ( a-addr -- flag ) end-then 1 28 lshift - heap-end within ;
: block-in-heap? ( -- flag ) large allocate throw dup in-heap? swap free throw ;
variable there
: thread-block ( -- ) large allocate throw there ! ;
: thread-in-heap? ( -- flag )
  pool-start throw  context-new throw {: own :}
  own ['] thread-block job-submit throw job-wait throw
  pool-stop  own context-free throw  there @ dup in-heap? swap free throw ;
\ Another C library: it is not found by its name, or has no such word.
[defined] replace-word [if]
: no-glibc ( -- c-addr u ) s" libnone.so.6" ;
T{ s" mallopt" c-word 0<>  s" no_such_word" c-word -> true 0 }T
[then]
T{ block-in-heap? -> false }T
T{ c-heap-shared -> true }T
\ (Below 32 MB. Asked first: with room left in the heap a block of any size goes there.)
T{ 20000000 allocate throw dup in-heap? swap free throw -> true }T
T{ block-in-heap? thread-in-heap? -> true true }T
\ It grows by 256 MB, then by little more than is asked for.
: growth ( u -- u' )   \ of the heap, by a block that is kept
  heap-end swap allocate throw drop heap-end swap - ;
: next-growth ( u -- u' ) begin dup growth ?dup until nip ;
T{ large next-growth 1 28 lshift 1 28 lshift 2* within -> true }T
c-heap-small-steps
: filled ( -- ) begin large growth until ;   \ the rest of the last large step
filled
T{ large next-growth large 2* < -> true }T
T{ thread-in-heap? -> true }T
\ A large block that is given back stays the heap's: its end is where it was.
: end-after-free ( u -- a-addr ) allocate throw free throw heap-end ;
T{ 20000000 allocate throw heap-end swap free throw heap-end = -> true }T
T{ 20000000 end-after-free 20000000 end-after-free = -> true }T
\ A copy with a limit on its memory gets, in blocks of 1 MB, what the limit says and what
\ lies free in the heap when it is made, at most 64 MB; with the large steps 256 more.
create cs /copies allot
: takes-all ( n slab -- )
  nip 0 begin large allocate nip 0= while 1+ repeat  u>decimal rot slab-append throw ;
: blocks-taken ( bytes -- n )
  1 9 cs copies-init throw  0 0 cs copies-limits!  0 ['] takes-all cs copy-start throw
  cs copies-next dup copy-message 0= if s" 0" then digits>u drop swap copy-done  cs copies-free ;
T{ 50000000 blocks-taken 40 115 within -> true }T
\ Nothing of it is in the environment, which a started program has.
T{ s" GLIBC_TUNABLES" getenv nip -> 0 }T
[defined] replace-word [if]
' no-glibc ' glibc-name replace-word
T{ s" mallopt" c-word  c-heap-shared  c-heap-small-steps -> 0 false }T
[then]
[else]
T{ c-heap-shared  c-heap-small-steps -> false }T
[then]
cr .( src/lib/c-heap.fs: all tests passed) cr bye
