\ Bits of cells, bit sets and binary search. A general tool with no Lean
\ knowledge; untrusted. Written for the copies the 2026-11-13 library
\ audit found (action 9, plan 9.4.8d): the cell's width counted by hand
\ in five modules (two of them assuming 8-bit address units), log2 by
\ hand in three, bit sets in the feed, the axiom rows and the reach
\ tables, and three hand-written binary searches.
\
\ The method. cell-bits counts a cell's bits once, when the file loads,
\ by shifting max-n right until it is zero (never `1 cells 8 *`, which
\ assumes 8-bit address units). log2-ceiling shifts u-1 right until it
\ is zero: the smallest k with 2^k >= u. A bit set is a run of cells,
\ bit i in cell i / cell-bits at i mod cell-bits; bits>cells gives the
\ cells n bits take. lower-bound halves the range lo..hi (Knuth's
\ Algorithm B, TAOCP 6.2.1, in its "first not below" form): it asks the
\ caller's test of index k whether element k lies below the sought one,
\ about log2 (hi - lo) + 1 times, and gives the first k of lo..hi whose
\ element does not, hi when every one does.
\
\ Genericity. Bit indices from 0, unchecked (the caller keeps i below
\ the set's size); any cell width. lower-bound knows nothing of the
\ elements: the test xt ( i*x k -- i*x flag ) reads them, with the
\ values below k its own (as lib/outcome.fs's all? gives them), so a
\ search may carry the sought key and a record; the elements from lo to
\ hi-1 must be ordered so that the test is true for a prefix of them.
\ Cost: bit words constant time; lower-bound O(log (hi - lo)) tests, no
\ memory, no recursion.
\
\ Example:
\   1000 log2-ceiling .  cell-bits 32 >= .  \ 10 -1 (cells of 32 bits or more)
\   create seen 100 bits>cells cells allot  seen 100 bits>cells cells erase
\   5 seen bit-on  5 seen bit@ .  6 seen bit@ .  \ -1 0
\   create sorted 2 , 3 , 5 , 7 , 11 ,
\   : below? ( x k -- x flag ) cells sorted + @ over < ;
\   5 0 5 ' below? lower-bound nip .        \ 2: sorted[2] = 5
\   6 0 5 ' below? lower-bound nip .        \ 3: the first above 6
\   \ prints: 10 -1 -1 0 2 3
\
\ Interface: cell-bits log2-ceiling bits>cells mask-bit? bit@ bit-on bit-off
\ bits-join bits-agree lower-bound u-order.
\ State: none (cell-bits is a constant). Requires
\ portability.fs, macro.fs, texts.fs and module.fs; helpers private in
\ lf-lib-private (ADR
\ 0010). Loads in decimal whatever BASE is, then restores it.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ./portability.fs
require ./macro.fs
require ./module.fs

lf-lib-private module-open

: count-cell-bits ( -- n ) 0 max-n begin ?dup while 1 rshift swap 1+ swap repeat 1+ ;
lf-lib set-current
\ The bits of a cell.
count-cell-bits constant cell-bits
\ The smallest log2 with 2^log2 >= u, for u >= 1 (0 for u = 1).
: log2-ceiling ( u -- log2 ) 1- 0 swap begin ?dup while 1 rshift swap 1+ swap repeat ;
\ The cells that hold n bits, n >= 0.
: bits>cells ( n -- cells ) cell-bits 1- + cell-bits / ;
\ Bit i of one cell of flags, i below cell-bits.
: mask-bit? ( mask i -- flag ) rshift 1 and 0<> ;
lf-lib-private set-current
cell-bits log2-ceiling constant cell-shift   \ 6 for 64 bits
\ Bit i's cell and its mask in it, i >= 0.
macro: bit-cell ( i a-addr -- a-addr' mask )
  over cell-shift rshift cells + swap cell-bits 1- and 1 swap lshift ;macro
lf-lib set-current
\ Bit i of the set at a-addr: read, set, clear.
macro: bit@ ( i a-addr -- flag ) bit-cell swap @ and 0<> ;macro
macro: bit-on ( i a-addr -- ) bit-cell over @ or swap ! ;macro
: bit-off ( i a-addr -- ) bit-cell invert over @ and swap ! ;
lf-lib-private set-current
\ The lowest set bit of u, which is not 0.
: low-bit ( u -- k ) 0 swap begin dup 1 and 0= while 1 rshift swap 1+ swap repeat drop ;
\ Cell k of two sets: the bits in which they differ.
: cells-differ ( k a1 a2 -- u ) >r over cells + @ swap cells r> + @ xor ;
lf-lib set-current
\ Each bit of a set of n bits at a1 set in that at a2 too.
: bits-join ( a1 a2 n -- )
  bits>cells 0 ?do over @ over @ or over ! swap cell+ swap cell+ loop 2drop ;
\ How far two sets of n bits agree: the first bit in which they differ,
\ or n. A cell a step. Example: `now then 1000 bits-agree`.
: bits-agree ( a1 a2 n -- i )
  dup bits>cells 0 ?do i 2over cells-differ
    ?dup if low-bit i cell-bits * + min leave then
  loop nip nip ;
lf-lib-private set-current

\ One halving of lo..hi at mid: above mid when element mid is below.
\ hi - lo, for lo < hi, is taken unsigned: it fits a cell even when it
\ does not fit a signed one (lo near min-n, hi near max-n).
macro: lb-mid ( lo hi -- mid ) over - 1 rshift + ;macro
macro: lb-half ( lo hi mid below? -- lo' hi' ) if 1+ rot drop swap else nip then ;macro
lf-lib set-current
\ The first k in lo..hi-1 whose element is not below the sought one,
\ by the test xt ( i*x k -- i*x flag ), true when element k is below;
\ hi when every one is (and lo for an empty range, hi <= lo). The test
\ runs with xt, lo, hi and k on the return stack, the values below k its
\ own. Any signed lo and hi.
: lower-bound ( i*x lo hi xt -- i*x k )
  >r 2>r begin 2r@ < while
    2r@ lb-mid 2r> r@ -rot 2>r over >r execute r> 2r> 2swap swap lb-half 2>r
  repeat 2r> drop r> drop ;
\ -1, 0 or 1 as u1 is below, equal to or above u2 (unsigned): a
\ three-way order for sorts, searches and lexicographic scores.
: u-order ( u1 u2 -- n ) 2dup = if 2drop 0 exit then u< 2* 1+ ;

module-close
base !   \ the BASE this file was loaded with
