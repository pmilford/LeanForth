\ Lean's Array, ByteArray and FloatArray (lean.h of Lean 4.35.0, lines 1030-1400;
\ src/runtime/object.cpp 500-510, 2600-2760): group 6 of the runtime
\ (docs/development/RUNTIME.md). Untrusted.
\
\ An array object (tag 246) is its header, size, capacity and capacity cells of elements;
\ a ByteArray (tag 248, element size 1 in the header's other byte) the same with bytes.
\ Both are allocated by alloc-object: no heartbeat, as lean_alloc_array. The in-place
\ rule: an operation that changes an array changes it in place when it is exclusive (count
\ 1); a shared one is first copied (lean_ensure_exclusive_array: its elements counted up,
\ its own count down). array-push of an exclusive full array, or of a shared one, copies
\ to capacity (cap + 1) * 2 (lean_copy_expand_array; a shared one only when its capacity
\ is below 2 * size + 1), moving the elements of an exclusive one without counting. The u-
\ words take an unboxed index the caller has checked, the f- words a boxed one (Fin), the
\ plain ones a boxed Nat with Lean's bounds rule: out of bounds, array-get gives its
\ default and array-set its array unchanged, after Lean's message "Error: index out of
\ bounds" on stderr (lean_panic_fn; execution goes on, as Lean's does by default);
\ array-swap with an index out of bounds gives the array unchanged. ByteArray and
\ FloatArray (tag 248, element size 1 and 8) keep their elements unboxed, a FloatArray's
\ as Float bit patterns; their get! and set! out of bounds give 0 and the array unchanged
\ without a message, as lean.h's do. The reads and sizes are inline forms (words.fs). Not
\ here: Lean's linear marks (lean_array_mark_linear, lean_sarray_mark_linear); ByteArray's
\ toList and the like are Lean code, translated in part P2.
\
\ State: none of its own (the panic switch is heap.fs's). Requires object.fs, ctor.fs,
\ nat.fs and hash64.fs. Example: three pushes in place, then a shared copy.
\   mk-empty-array 1 box array-push 2 box array-push 3 box array-push
\   dup inc dup 0 9 box array-uset  array-size swap array-size . .   \ prints: 3 3

base @ decimal
require ./object.fs
require ./ctor.fs
require ./nat.fs
require ../lib/hash64.fs
require ../lib/bounds.fs

rt-open
lf-rt set-current
\ lean_nat_to_size_t: a Nat below 2^64 as a cell; a larger one is out of memory.
: nat-to-size-t ( x -- u )
  dup scalar? if unbox exit then
  dup mpz-count @ 1 > if out-of-memory then nat-low-bits ;
\ Whether panics print their message: panic-messages (heap.fs; lean_set_panic_messages).
lf-rt-private set-current
: panic-line ( addr u -- ) err-type s\" \n" err-type ;
lf-rt set-current
\ lean_panic_fn with a message text: the message on stderr, the default returned.
: panic-text ( x addr u -- x ) panic-messages @ if panic-line else 2drop then ;
: index-panic ( x -- x ) s" Error: index out of bounds" panic-text ;

\ ---- Array lean_alloc_array: count 1, size and capacity set, the elements not.
: alloc-array ( size capacity -- a )
  dup 1 cells /array object-bytes tag-array 0 rot alloc-object tuck array-m-capacity !
  tuck array-m-size ! ;
rt-macro: array-size ( a -- n ) array-m-size @ ;macro
: array-capacity ( a -- n ) array-m-capacity @ ;
\ lean_array_get_size: the size as a Nat.
rt-macro: array-get-size ( a -- x ) array-m-size @ box ;macro
: mk-empty-array ( -- a ) 0 0 alloc-array ;
\ lean_mk_empty_array_with_capacity (borrows x): a capacity that is not a scalar is out
\ of memory.
: mk-empty-array-with-capacity ( x -- a )
  dup scalar? 0= if out-of-memory then unbox 0 swap alloc-array ;
lf-rt-private set-current
macro: slot ( a i -- addr ) cells + array-cptr ;macro
: move-fields ( a r -- ) >r array-fields cells r> array-cptr swap move ;
\ The elements into the new array r; a freed (exclusive: moved) or counted down (shared).
: give-fields ( a r -- r )
  2dup move-fields over is-exclusive if swap free-object exit then
  over array-fields inc-cells swap dec ;
: new-capacity ( a expand? -- size cap )
  over array-size rot array-capacity rot if 1+ 2* then ;
\ Whether i is a boxed Nat below size (an mpz index is past every array).
: boxed-below? ( a i size -- a i flag )
  over scalar? if over unbox u> else drop false then ;
macro: in-array? ( a i -- a i flag ) over array-size boxed-below? ;macro
lf-rt set-current
\ lean_copy_expand_array (consumes a).
: copy-expand-array ( a expand? -- r ) over swap new-capacity alloc-array give-fields ;
\ lean_copy_array (Array copy): a fresh array of the same size and capacity.
: copy-array ( a -- r ) false copy-expand-array ;
: ensure-exclusive-array ( a -- r ) ['] copy-array ensure-exclusive ;
\ Reads: borrowed (get-core) and counted up (uget, fget, get).
rt-macro: array-get-core ( a i -- x ) cells + array-cptr @ ;macro
rt-macro: array-uget ( a i -- x ) array-get-core dup inc ;macro
\ xt ( i*x elem -- j*x ) on each element of a, borrowed, in order (ctor.fs's list-each for
\ an Array); a is borrowed too, and must not be changed by xt.
: array-each ( i*x a xt -- j*x ) {: a xt :}
  a array-size 0 ?do a i array-get-core xt execute loop ;
\ The first nonzero answer of xt ( i*x elem -- i*x y | i*x 0 ) for an element of a
\ (borrowed), in order; 0 when every answer is 0 (ctor.fs's list-first for an Array).
: array-first ( i*x a xt -- i*x y | i*x 0 ) {: a xt :} a array-size 0 ?do
  a i array-get-core xt execute ?dup if unloop exit then loop 0 ;
\ Whether xt ( i*x elem -- i*x flag ) is true of every element of a (borrowed); the first
\ false ends it. (xt is the index of an outer loop run once, as in lib/outcome.fs's all?.)
: array-cells ( a -- a-addr u ) dup array-cptr swap array-size cells ;   \ its elements
: array-every? ( i*x a xt -- i*x flag )
  dup 1+ swap ?do array-cells bounds ?do
    i @ j execute 0= if false unloop unloop exit then 1 cells +loop loop true ;
lf-rt-private set-current
: both-at ( a1 a2 i -- x1 x2 ) tuck array-get-core -rot array-get-core swap ;
: each-alike? ( a1 a2 xt -- flag )   \ of the places that a2 has
  dup 1+ swap ?do dup array-size 0 ?do
    2dup i both-at j execute 0= if 2drop false unloop unloop exit then
  loop loop 2drop true ;
lf-rt set-current
\ As many in both, and xt ( x1 x2 -- flag ) true of each two at one place.
: arrays-alike? ( a1 a2 xt -- flag )
  dup 1+ swap ?do  2dup ['] array-size 2each =
    if i each-alike? else 2drop false then  loop ;
rt-macro: array-fget ( a i -- x ) unbox array-uget ;macro
: array-get ( def a i -- x )
  in-array? if array-fget nip exit then 2drop dup inc index-panic ;
\ Writes (consume a and v): in place when a is exclusive, the old element counted down.
: array-uset ( a i v -- r )
  >r swap ensure-exclusive-array tuck swap slot dup @ dec r> swap ! ;
: array-fset ( a i v -- r ) swap unbox swap array-uset ;
: array-set ( a i v -- r )
  >r in-array? if r> array-fset exit then drop r> dec index-panic ;
lf-rt-private set-current
\ Room for one more: in place, or a copy as lean_array_push makes it.
: shared-grow? ( a -- a flag ) dup array-capacity over array-size 2* 1+ u< ;
: push-room ( a -- r )
  dup is-exclusive if dup array-capacity over array-size u> if exit then true
  else shared-grow? then copy-expand-array ;
\ The checking variant: room for one more element (rt-no-room), here and in ck-sroom.
: ck-below ( a size capacity -- a ) u< 0= rt-no-room and throw ;
: ck-room ( a -- a ) dup array-size over array-capacity ck-below ;
: append ( v r -- r ) ?ck ck-room dup dup array-size slot rot swap !
  1 over array-m-size +! ;
lf-rt set-current
: array-push ( a v -- r ) swap push-room append ;
: array-of-one ( x -- a ) mk-empty-array swap array-push ;
\ A cell of a record that holds an object, 0 for none: its object let go; x pushed on the
\ Array it holds (x consumed).
: held-go ( a-addr -- ) dup @ ?dup if dec then 0 swap ! ;
: held! ( x a-addr -- ) dup held-go ! ;
: held+ ( x a-addr -- ) {: a :} a @ swap array-push a ! ;
\ The same on a cell that may hold nothing yet: the Array is made first.
: held-array ( a-addr -- a-addr ) dup @ 0= if mk-empty-array over ! then ;
: held-more ( x a-addr -- ) held-array held+ ;
\ xt ( i*x v -- j*x ) on each of that Array, borrowed; on nothing for 0.
: held-each ( i*x a-addr xt -- j*x ) swap @ ?dup if swap array-each else drop then ;
\ Every cell of a range (BOUNDS' order): its object let go; a new empty Array put there.
: held-all-go ( end start -- ) ?do i held-go cell +loop ;
: held-all-new ( end start -- ) 2dup held-all-go ?do mk-empty-array i ! cell +loop ;
\ lean_array_pop: the last element counted down; an empty array unchanged.
: array-pop ( a -- r )
  ensure-exclusive-array dup array-size if -1 over array-m-size +!
  dup dup array-size array-get-core dec then ;
: held-pop ( a-addr -- ) dup @ array-pop swap ! ;   \ of the Array that a cell holds
: array-uswap ( a i j -- r )
  rot ensure-exclusive-array tuck swap slot >r tuck swap slot r> cell-exchange ;
: array-fswap ( a i j -- r ) unbox swap unbox swap array-uswap ;
\ Both indices boxed and in bounds, else a unchanged.
: array-swap ( a i j -- r )
  >r in-array? r> swap if swap >r in-array? r> swap if array-fswap exit then then 2drop ;
\ lean_mk_array (consumes n and v): n copies of v.
lf-rt-private set-current
: fill ( v a n -- v a ) 0 ?do 2dup i slot ! loop ;
\ n as a cell (lean_mk_array: a big one counted down; past 2^64, out of memory).
: array-count ( n -- u ) dup nat-to-size-t swap dec ;
lf-rt set-current
: mk-array ( n v -- a )
  swap array-count dup dup alloc-array swap dup >r fill swap r> ?dup if 1- inc-n exit then
  dec ;

\ ---- Lists (lean_array_mk, lean_array_to_list: Lean's List.toArrayImpl and
\ Array.toListImpl), both consuming their argument; the elements counted up.
\ The number of cells of a List (borrowed); public, for the kernel bridge.
: list-length ( l -- n )
  0 swap begin dup scalar? 0= while 1 ctor-get swap 1+ swap repeat drop ;
\ The index of the first element of the Array a (borrowed) that xt ( x -- flag )
\ accepts, or -1; public, for the kernel bridge.
: array-index ( a xt -- i | -1 ) {: xt :} -1 swap dup array-size 0 ?do
  dup i array-get-core xt execute if nip i swap leave then loop drop ;
lf-rt-private set-current
: list-into ( l a -- a ) swap begin dup scalar? 0= while
  dup 0 ctor-get dup inc rot append swap 1 ctor-get repeat drop ;
: cons-at ( a l i -- a l' ) >r over r> array-uget swap list-cons ;
lf-rt set-current
\ Array.mk: capacity the list's length.
: array-mk ( l -- a ) dup list-length 0 swap alloc-array over swap list-into swap dec ;
: array-to-list ( a -- l )
  0 box over array-size begin ?dup while 1- dup >r cons-at r> repeat swap dec ;

\ ---- Scalar arrays (lean_alloc_sarray): ByteArray (element size 1), FloatArray (8).
: alloc-sarray ( elem-size size capacity -- a )
  rot 2dup /sarray object-bytes tag-sarray -rot alloc-object tuck sarray-m-capacity !
  tuck sarray-m-size ! ;
rt-macro: sarray-size ( a -- n ) sarray-m-size @ ;macro
: sarray-capacity ( a -- n ) sarray-m-capacity @ ;
lf-rt-private set-current
: byte-slot ( a i -- addr ) swap sarray-cptr + ;
: float-slot ( a i -- addr ) cells swap sarray-cptr + ;
\ A scalar array's data and its length in bytes (size times element size).
: sarray-bytes ( a -- n ) dup sarray-m-size @ swap sarray-elem-size * ;
: sarray-span ( a -- c-addr u ) dup sarray-cptr swap sarray-bytes ;
: in-sarray? ( a i -- a i flag ) over sarray-size boxed-below? ;
: ck-sroom ( a -- a ) dup sarray-size over sarray-capacity ck-below ;
: copy-bytes ( a r -- a r ) 2dup >r sarray-span r> sarray-cptr swap move ;
lf-rt set-current
\ lean_copy_sarray (consumes a): its elements in a new one of capacity cap.
: copy-sarray ( a cap -- r )
  over sarray-elem-size 2 pick sarray-size rot alloc-sarray copy-bytes swap dec ;
: copy-byte-array ( a -- r ) dup sarray-capacity copy-sarray ;
: sarray-ensure-exclusive ( a -- r ) ['] copy-byte-array ensure-exclusive ;
\ lean_sarray_ensure_capacity: below min, a copy of capacity min (exact) or twice min.
: sarray-ensure-capacity-exact ( a min exact? -- r )
  >r 2dup swap sarray-capacity u> if r> 0= negate 1+ * copy-sarray else r> 2drop then ;
: sarray-ensure-capacity ( a min -- r ) false sarray-ensure-capacity-exact ;
lf-rt-private set-current
\ The shared shapes of the ByteArray and FloatArray words.
: own-at ( a i -- r r i ) swap sarray-ensure-exclusive tuck swap ;
: push-slot ( a -- r i )
  dup sarray-size 1+ sarray-ensure-capacity sarray-ensure-exclusive ?ck ck-sroom
  dup sarray-size 1 2 pick sarray-m-size +! ;
\ get! and set!: out of bounds, 0 and the array unchanged (no message, as Lean's).
: ?sarray-get ( a i xt -- u ) >r in-sarray? if r> execute exit then r> drop 2drop 0 ;
: ?sarray-set ( a i v xt -- r )
  2>r in-sarray? if 2r> execute exit then drop 2r> 2drop ;
\ Each index below n through xt ( a r i -- a r ), which writes r's element i from a's.
: map-into ( a r n xt -- a r ) swap 0 ?do i swap dup >r execute r> loop drop ;
: sarray-mk ( a elem-size xt -- r )
  >r over array-size dup alloc-sarray over array-size r> map-into swap dec ;
: sarray-data ( b xt -- a )
  >r dup sarray-size dup alloc-array over sarray-size r> map-into swap dec ;
lf-rt set-current

\ ---- ByteArray (lean_*byte_array*)
: mk-empty-byte-array ( x -- a ) 1 0 rot unbox alloc-sarray ;
: byte-array-size ( a -- x ) sarray-size box ;
rt-macro: byte-array-uget ( a i -- u ) swap sarray-cptr + c@ ;macro
: byte-array-fget ( a i -- u ) unbox byte-array-uget ;
: byte-array-get ( a i -- u ) ['] byte-array-fget ?sarray-get ;
: byte-array-uset ( a i u -- r ) >r own-at byte-slot r> swap c! ;
: byte-array-fset ( a i u -- r ) swap unbox swap byte-array-uset ;
: byte-array-set ( a i u -- r ) ['] byte-array-fset ?sarray-set ;
\ lean_byte_array_push: room for one more (doubled), then exclusive.
: byte-array-push ( a u -- r ) swap push-slot over swap byte-slot rot swap c! ;
\ ByteArray.hash: MurmurHash64A of the bytes, seed 11 (borrows a).
: byte-array-hash ( a -- u ) dup sarray-cptr swap sarray-size 11 murmur64a ;
lf-rt-private set-current
: byte-from ( a r i -- a r ) >r over r@ array-get-core unbox over r> byte-slot c! ;
: box-from-byte ( b r i -- b r ) >r over r@ byte-array-uget box over r> slot ! ;
\ ByteArray.copySlice's steps: the bytes src has from soff, at most len (cells), or false
\ when soff is past its end; the offset in dest, at most its size; dest grown to size,
\ exclusive (capacity exact or doubled); the bytes moved into it at doff.
: past-src? ( src soff -- flag ) swap sarray-size u> ;
: src-slice ( src soff len -- addr u true | false )
  >r 2dup past-src? if 2drop r> drop false exit then
  over sarray-size over - r> umin >r byte-slot r> true ;
: dest-off ( dest doff -- dest doff' ) nat-to-size-t over sarray-size umin ;
: grown ( dest size exact -- r )
  >r tuck r> sarray-ensure-capacity-exact sarray-ensure-exclusive tuck sarray-m-size ! ;
: slice-move ( addr u r doff -- r ) over >r byte-slot swap move r> ;
: slice-into ( addr u dest doff exact -- r ) {: addr u dest doff exact :}
  dest doff dest-off {: off :} off u + over sarray-size max exact grown
  addr u rot off slice-move ;
lf-rt set-current
\ lean_byte_array_mk (consumes an Array of boxed UInt8) and lean_byte_array_data.
: byte-array-mk ( a -- b ) 1 ['] byte-from sarray-mk ;
: byte-array-data ( b -- a ) ['] box-from-byte sarray-data ;
\ lean_byte_array_copy_slice (borrows src, consumes dest): bytes [soff, soff + len) of src
\ at doff in dest, which grows (capacity exact or doubled); dest unchanged when soff is
\ past src's end; doff past dest's end is its end.
: byte-array-copy-slice ( src soff dest doff len exact -- r )
  >r >r 2swap nat-to-size-t r> nat-to-size-t src-slice
  if 2swap r> slice-into exit then r> 2drop ;

\ ---- FloatArray (lean_*float_array*): elements are Float bit patterns, as Float is here.
: mk-empty-float-array ( x -- a ) 8 0 rot unbox alloc-sarray ;
: float-array-size ( a -- x ) sarray-size box ;
: float-array-cptr ( a -- addr ) sarray-cptr ;
: float-array-uget ( a i -- bits ) float-slot @ ;
: float-array-fget ( a i -- bits ) unbox float-array-uget ;
: float-array-get ( a i -- bits ) ['] float-array-fget ?sarray-get ;
: float-array-uset ( a i bits -- r ) >r own-at float-slot r> swap ! ;
: float-array-fset ( a i bits -- r ) swap unbox swap float-array-uset ;
: float-array-set ( a i bits -- r ) ['] float-array-fset ?sarray-set ;
: float-array-push ( a bits -- r ) swap push-slot over swap float-slot rot swap ! ;
lf-rt-private set-current
: float-from ( a r i -- a r ) >r over r@ array-get-core unbox-float over r> float-slot ! ;
: box-from-float ( f r i -- f r ) >r over r@ float-array-uget box-float over r> slot ! ;
lf-rt set-current
: float-array-mk ( a -- f ) 8 ['] float-from sarray-mk ;
: float-array-data ( f -- a ) ['] box-from-float sarray-data ;

rt-close
base !
