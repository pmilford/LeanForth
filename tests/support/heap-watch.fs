\ Test-only heap accounting: ALLOCATE and FREE that count the heap blocks
\ held, for showing that a module frees what it allocated. Include before
\ requiring the module under test, so that its words call these. They are
\ defined in their own word list, first in the search order, so the host's
\ words keep their names and no redefinition warning is printed.
\ RESIZE keeps a block's count; it is not counted.
\ The count holds when workers allocate at the same time (2026-12-31: a plain +! lost one in
\ about 500 loads of bridge/load-ahead.fs's test).
\ heap-refusals fails one allocation: set to k, the k-th ALLOCATE or
\ RESIZE from then on fails with a nonzero ior (-59, ALLOCATE's own;
\ RESIZE keeps the block), as a full heap would; 0 (the start, and after
\ that failure) fails none.
\ Watched blocks, for showing that a module never frees a block it only
\ reads (another context's): heap-watch-block adds one (0, no block, is
\ not added; at most heap-watch-most), heap-watched-frees counts the FREEs
\ given a watched block since, and heap-unwatch forgets the blocks and
\ the count.
\ A block given again: heap-keep ( addr u -- ) makes the next FREE of
\ addr, a block of u bytes, keep the block, still held, and the next
\ ALLOCATE of u bytes give it back (one of another size is the host's),
\ as an allocator that reuses the address would; a test that makes a
\ record where a freed one was cannot rely on the host's allocator, whose
\ reuse depends on the heap's layout (it did not reuse it under coverage
\ at some checkout paths, 2026-12-02).
\ A block used after it was let go: heap-spoil ( addr u -- ) makes the next FREE of addr, a
\ block of u bytes, overwrite its cells and keep it from the host, and heap-spoiled ( -- n )
\ says how many of them were written since (-1: it was not freed) and gives the block to
\ the host. A cell holds 7, to the runtime a scalar, or the header of an object with 7 users.
\ A refusal sweep for code that THROWs when the heap refuses:
\ heap-throw-sweep ( xt check code -- fulls bad ) runs xt ( -- x ) with the
\ k-th allocation refused, for k = 1, 2, ... until a run makes fewer than
\ k, and check ( x -- flag ) on each answer, with nothing refused: fulls
\ counts the runs that THROW code, bad those whose answer check calls
\ wrong or that THROW another code (a refusal must never become another
\ answer). Make the inputs before the sweep, so that only the code under
\ test allocates in a run.

variable live-blocks               \ blocks allocated and not yet freed
\ (As task+! of src/lib/task.fs: this file has to come before all that allocates.)
[defined] atomic+!@ [if]
: live-blocks+! ( n -- ) live-blocks atomic+!@ drop ;
[else]
: live-blocks+! ( n -- ) live-blocks +! ;
[then]
variable last-freed                \ the address most recently freed
variable heap-refusals             \ the allocation that fails: 1, 2, ...; 0 none
: heap-refused? ( -- flag )
  heap-refusals @ dup 0= if exit then 1- dup heap-refusals ! 0= ;
16 constant heap-watch-most
create heap-watched heap-watch-most cells allot
variable heap-watched#             \ blocks watched
variable heap-watched-frees        \ FREEs given a watched block
: heap-unwatch ( -- ) 0 heap-watched# ! 0 heap-watched-frees ! ;
heap-unwatch
: heap-watch-block ( addr -- )
  ?dup 0= if exit then
  heap-watched# @ heap-watch-most = abort" heap-watch: too many blocks"
  heap-watched heap-watched# @ cells + ! 1 heap-watched# +! ;
: heap-watched? ( addr -- flag )
  false heap-watched# @ 0 ?do over heap-watched i cells + @ = or loop nip ;
: heap-watch-free ( addr -- addr ) dup heap-watched? if 1 heap-watched-frees +! then ;
variable heap-kept                 \ the block the next FREE of it keeps; 0 none
variable heap-kept-size            \ its size, the only one ALLOCATE gives it for
variable heap-again                \ the kept block the next ALLOCATE gives; 0 none
0 heap-kept !  0 heap-kept-size !  0 heap-again !
: heap-keep ( addr u -- ) heap-kept-size ! heap-kept ! 0 heap-again ! ;
: heap-keeps? ( addr -- flag )
  dup heap-kept @ <> over 0= or if drop false exit then heap-again ! 0 heap-kept ! true ;
: heap-fits? ( u -- flag ) heap-kept-size @ = heap-again @ 0<> and ;
: heap-given ( u -- u addr true | u false )
  dup heap-fits? if heap-again @ 0 heap-again ! true else false then ;
7 constant heap-gone               \ what a spoilt cell holds
2variable heap-spoil-block         \ the block whose FREE spoils it; 0 0 none
variable heap-spoilt               \ true: it was freed
: heap-spoil ( addr u -- ) heap-spoil-block 2! false heap-spoilt ! ;
0 0 heap-spoil
: heap-spoil-cells ( -- end start ) heap-spoil-block 2@ 1 cells / cells over + swap ;
: heap-spoils? ( addr -- flag )
  heap-spoil-block 2@ drop <> heap-spoilt @ or if false exit then
  heap-spoil-cells ?do heap-gone i ! 1 cells +loop  true dup heap-spoilt ! ;
wordlist constant heap-watch
get-current heap-watch set-current
: allocate ( u -- addr ior )
  heap-refused? if drop 0 -59 exit then heap-given if nip 0 exit then
  allocate dup 0= if 1 live-blocks+! then ;
: free ( addr -- ior )
  heap-watch-free dup last-freed ! dup heap-keeps? over heap-spoils? or if drop 0 exit then
  free dup 0= if -1 live-blocks+! then ;
: resize ( addr u -- addr' ior ) heap-refused? if drop -59 exit then resize ;
set-current
get-order heap-watch swap 1+ set-order
: heap-spoiled ( -- n )
  heap-spoilt @ 0= if -1 exit then
  0 heap-spoil-cells ?do i @ heap-gone <> if 1+ then 1 cells +loop
  heap-spoil-block 2@ drop free throw  0 0 heap-spoil ;
variable sweep-full#  variable sweep-bad#  variable sweep-check
\ One run's CATCH results counted: a THROW of code full; a wrong answer or another THROW bad.
: sweep-counted ( x 0 code | thrown code -- )
  over if = if 1 sweep-full# +! else 1 sweep-bad# +! then exit then
  2drop sweep-check @ execute 0= if 1 sweep-bad# +! then ;
\ One run with the k-th allocation refused; true while the refusal was reached.
: sweep-refused ( xt code k -- more? )
  heap-refusals ! >r catch heap-refusals @ 0 heap-refusals ! r> swap >r sweep-counted r> 0= ;
: heap-throw-sweep ( xt check code -- fulls bad )
  swap sweep-check ! 0 sweep-full# ! 0 sweep-bad# !
  1 begin >r 2dup r@ sweep-refused r> swap while 1+ repeat drop 2drop sweep-full# @ sweep-bad# @ ;
