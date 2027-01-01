\ Unit tests of src/rt/array.fs (group 6 of the runtime): Array and ByteArray, the in-place
\ rule (exclusive in place, shared copied), Lean's growth, counts of elements, bounds.
include ../support/tester.fs
include ../support/checks.fs
require ../../src/rt/array.fs
require ../../src/rt/ctor.fs
require ../../src/rt/float.fs
lf-rt order+ lf-rt-private order+

: leaf ( -- o ) 0 0 0 alloc-ctor ;
: arr ( x1 .. xn n -- a ) mk-empty-array swap 0 ?do swap array-push loop ;
\ The panics' message goes to stderr; the THROW-free result is what is tested.

\ ---- Allocation, size, capacity: no heartbeat (lean_alloc_object).
T{ heartbeats@ 3 5 alloc-array dup array-size over array-capacity rot ptr-tag heartbeats@ 4 roll -
   -> 3 5 tag-array 0 }T
T{ mk-empty-array dup array-get-size swap array-capacity 7 box mk-empty-array-with-capacity
   array-capacity -> 0 box 0 7 }T
\ ---- Push: Lean's growth (cap + 1) * 2, in place while there is room.
T{ mk-empty-array 1 box array-push dup array-capacity swap 2 box array-push dup array-capacity
   swap 3 box array-push array-capacity -> 2 2 6 }T
T{ 3 box 2 box 1 box 3 arr dup 1 array-get-core swap array-get-size -> 2 box 3 box }T
T{ 4 2 alloc-array 0 over array-m-size ! dup 5 box array-push = -> true }T
\ A shared array is copied (its elements counted up), the original left as it was.
T{ leaf dup 1 arr dup inc dup 7 box array-push tuck = 0= swap array-size rot rc@ -> true 2 2 }T
T{ 9 box 8 box 2 arr dup inc dup 0 5 box array-uset 0 array-get-core swap 0 array-get-core
   -> 5 box 8 box }T
\ A shared array is copied to (cap + 1) * 2 when cap < 2 * size + 1 (review H4, F2): empty
\ (cap 0 = 2 * size), and at cap = 2 * size for a non-empty one; the original unchanged.
: push-shared ( a -- a cap size ) dup inc dup 1 box array-push dup array-capacity swap array-size ;
T{ mk-empty-array push-shared rot dup array-size swap array-capacity -> 2 1 0 0 }T
T{ mk-empty-array 1 box array-push push-shared rot dup array-size swap array-capacity -> 6 2 1 2 }T
\ The copy of an exclusive full array moves the elements (no count changes).
T{ leaf dup 1 arr 1 box array-push drop rc@ -> 1 }T
\ ---- Reads: get-core borrows, uget and fget count up, get checks the bounds.
T{ leaf dup 1 arr 0 array-uget rc@ nip -> 2 }T
T{ leaf dup 1 arr 0 box array-fget drop rc@ -> 2 }T
: get2 ( a -- x y ) >r 0 box r@ 0 box array-get 0 box r> 5 box array-get ;
T{ 7 box 1 arr get2 -> 7 box 0 box }T
\ ---- Writes: uset counts the old element down; set out of bounds drops v, keeps a.
T{ leaf dup inc dup 1 arr 0 1 box array-uset drop rc@ -> 1 }T
T{ 1 box 1 arr leaf dup inc tuck 3 box swap array-set swap rc@ swap array-size -> 1 1 }T
T{ 1 box 1 arr 0 box 4 box array-set 0 array-get-core 1 box 1 arr 0 box 4 box array-fset
   0 array-get-core -> 4 box 4 box }T
\ ---- Pop, swap, mk-array.
variable an-array   \ (the cell's Array is this one's alone, or shared: then the other stays)
T{ leaf leaf 2 arr an-array !  an-array held-pop an-array @ array-size
   an-array @ dup inc an-array held-pop dup array-size an-array @ array-size rot dec an-array @ dec
   -> 1 1 0 }T
T{ leaf dup inc dup 1 arr array-pop array-size swap rc@ mk-empty-array array-pop array-size -> 0 1 0 }T
T{ 3 box 2 box 1 box 3 arr 0 2 array-uswap dup 0 array-get-core swap 2 array-get-core -> 3 box 1 box }T
T{ 2 box 1 box 2 arr 0 box 1 box array-swap 0 array-get-core 2 box 1 box 2 arr 0 box 5 box
   array-swap 0 array-get-core -> 2 box 1 box }T
T{ 2 box 1 box 2 arr 1 box 0 box array-fswap 1 array-get-core -> 1 box }T
T{ leaf dup inc 3 box over mk-array 2 array-get-core over = swap rc@ 3 box 5 box mk-array array-size
   -> true 4 3 }T
T{ leaf dup inc 0 box over mk-array array-size swap rc@ -> 0 1 }T
\ ---- Freeing an array frees its elements (object.fs's worklist).
T{ leaf dup inc dup 1 arr dec rc@ -> 1 }T

\ ---- ByteArray: bytes, the same rule; push doubles size + 1.
T{ 0 box mk-empty-byte-array 7 byte-array-push 300 byte-array-push dup sarray-size
   over 1 byte-array-uget rot 0 box byte-array-fget -> 2 44 7 }T
T{ 0 box mk-empty-byte-array 1 byte-array-push dup sarray-capacity swap 2 byte-array-push
   sarray-capacity -> 2 2 }T
T{ 0 box mk-empty-byte-array 1 byte-array-push 2 byte-array-push 3 byte-array-push
   sarray-capacity -> 6 }T
T{ 0 box mk-empty-byte-array 5 byte-array-push dup inc dup 0 9 byte-array-uset 0 byte-array-uget
   swap 0 byte-array-uget -> 9 5 }T
T{ 0 box mk-empty-byte-array 5 byte-array-push dup 3 box byte-array-get swap 0 box byte-array-get
   -> 0 5 }T
T{ 0 box mk-empty-byte-array 5 byte-array-push 0 box 6 byte-array-set 1 box 7 byte-array-set
   dup sarray-size swap 0 byte-array-uget -> 1 6 }T
T{ 0 box mk-empty-byte-array 5 byte-array-push dup inc copy-byte-array dup sarray-size
   swap ptr-tag -> 1 tag-sarray }T
\ ---- Lists: Array.mk and Array.toList, the elements counted up, the argument consumed.
: list3 ( -- l ) 3 box 0 box list-cons 2 box swap list-cons 1 box swap list-cons ;
T{ list3 array-mk dup array-size over array-capacity rot dup 0 array-get-core swap 2 array-get-core
   -> 3 3 1 box 3 box }T
T{ 0 box array-mk dup array-size swap array-capacity -> 0 0 }T
\ array-index: the first element accepted, from index 0; -1 for none and for an empty
\ Array; the Array borrowed.
: even? ( x -- flag ) unbox 1 and 0= ;
T{ list3 array-mk dup ' even? array-index swap dec 0 box array-mk dup ' even? array-index
   swap dec -> 1 -1 }T
T{ 3 box 5 box 0 box list-cons list-cons array-mk dup ' even? array-index swap dec -> -1 }T
T{ leaf dup 0 box list-cons array-mk drop rc@ -> 1 }T   \ the list freed
T{ 7 box 8 box 9 box 3 arr array-to-list dup 0 ctor-get over 1 ctor-get 1 ctor-get 1 ctor-get
   rot 1 ctor-get 0 ctor-get -> 9 box 0 box 8 box }T
T{ mk-empty-array array-to-list -> 0 box }T
T{ leaf dup 1 arr dup inc array-to-list drop rc@ -> 2 }T   \ the array shared: its element counted
T{ leaf dup 1 arr array-to-list drop rc@ -> 1 }T   \ the array freed

\ ---- nat-to-size-t: below 2^64 a cell; above, Lean's out-of-memory panic.
T{ 5 box nat-to-size-t -1 cell-to-nat nat-to-size-t -> 5 -1 }T
T{ 2 box 64 box nat-pow ' nat-to-size-t catch nip -> rt-internal-panic }T
\ Sizes memory cannot hold: out of memory, as Lean's malloc failing (review L5).
2 box 64 box nat-pow constant 2^64   1 62 lshift box constant 2^62
T{ 2^64 leaf ' mk-array catch nip nip 2^62 leaf ' mk-array catch nip nip
   -> rt-internal-panic rt-internal-panic }T
T{ 2^64 ' mk-empty-array-with-capacity catch nip 2^62 ' mk-empty-array-with-capacity catch nip
   -> rt-internal-panic rt-internal-panic }T
T{ 2^62 ' mk-empty-float-array catch nip 1 55 lshift box ' mk-empty-byte-array catch nip
   -> rt-internal-panic rt-internal-panic }T
: big-n ( -- n ) 1 63 lshift cell-to-nat ;   \ a big n is counted down before the panic
T{ big-n dup dup inc leaf ' mk-array catch nip nip swap rc@ -> rt-internal-panic 1 }T

\ ---- ByteArray: mk and data, hash, copySlice.
: bytes ( u1 .. un n -- b ) 0 box mk-empty-byte-array swap 0 ?do swap byte-array-push loop ;
: byte-list ( b -- u1 .. un ) dup sarray-size 0 ?do dup i byte-array-uget swap loop dec ;
T{ 1 box 2 box 255 box 3 arr byte-array-mk dup sarray-size over sarray-capacity rot byte-list
   -> 3 3 255 2 1 }T
T{ 9 8 2 bytes byte-array-data dup array-size over 0 array-get-core rot 1 array-get-core
   -> 2 8 box 9 box }T
T{ 0 box mk-empty-byte-array dup byte-array-hash swap dec 0 box mk-empty-byte-array
   s" " 11 murmur64a swap dec -> 9877294847684254529 9877294847684254529 }T
: abc8 ( -- b ) 104 103 102 101 100 99 98 97 8 bytes ;
T{ abc8 dup byte-array-hash swap dec -> 4343876127666658534 }T
\ copySlice src soff dest doff len exact: Lean's model
\ dest[0, doff) ++ src[soff, soff + len) ++ dest[doff + n, size).
: slice ( src soff dest doff len exact -- r ) 5 pick >r byte-array-copy-slice r> dec ;
T{ abc8 2 box 1 2 3 3 bytes 1 box 3 box 1 slice byte-list -> 3 99 100 101 }T
T{ abc8 6 box 1 2 2 bytes 0 box 9 box 1 slice byte-list -> 103 104 }T    \ len clamped
T{ abc8 9 box 1 2 2 bytes 0 box 1 box 1 slice byte-list -> 2 1 }T        \ soff past
T{ abc8 8 box 1 2 2 bytes 0 box 1 box 1 slice byte-list -> 2 1 }T        \ soff at end
T{ abc8 0 box 1 1 bytes 5 box 2 box 1 slice byte-list -> 1 97 98 }T     \ doff past end
T{ abc8 0 box 0 box mk-empty-byte-array 0 box 3 box 1 slice sarray-capacity -> 3 }T
T{ abc8 0 box 0 box mk-empty-byte-array 0 box 3 box 0 slice sarray-capacity -> 6 }T
: shared-slice ( -- u1 .. u4 ) abc8 0 box 1 2 2 bytes dup inc dup >r 0 box 1 box 1 slice
  byte-list r> byte-list ;
T{ shared-slice -> 97 1 2 1 }T                        \ a shared dest is copied
T{ abc8 2 box 64 box nat-pow 1 1 bytes 0 box 1 box 1 ' slice catch nip nip nip nip nip nip
   -> rt-internal-panic }T

\ ---- FloatArray: Float bit patterns; out of bounds 0 and unchanged, no message.
1.5e float-put constant f1.5   -2.25e float-put constant f-2.25
T{ 0 box mk-empty-float-array f1.5 float-array-push f-2.25 float-array-push dup float-array-size
   over 1 box float-array-get 2 pick 5 box float-array-get 3 roll 0 float-array-uget
   -> 2 box f-2.25 0 f1.5 }T
T{ 0 box mk-empty-float-array f1.5 float-array-push dup ptr-other over sarray-capacity rot dec
   -> 8 2 }T
T{ 0 box mk-empty-float-array f1.5 float-array-push 3 box 7 float-array-set 0 box f-2.25
   float-array-set dup float-array-size swap 0 float-array-uget -> 1 box f-2.25 }T
T{ 0 box mk-empty-float-array f1.5 float-array-push dup inc dup 0 box f-2.25 float-array-fset
   0 float-array-uget swap 0 float-array-uget -> f-2.25 f1.5 }T          \ shared: copied
T{ f1.5 box-float f-2.25 box-float 2 arr float-array-mk dup 0 float-array-uget swap
   float-array-data dup array-size swap 1 array-get-core unbox-float -> f-2.25 2 f1.5 }T
\ array-each: every element in order, over the caller's own stack items, borrowed (no count
\ changed); no element of an empty array; the return stack balanced.
: digit+ ( n x -- n' ) unbox swap 10 * + ;
T{ 100 3 box 2 box 1 box 3 arr ' digit+ array-each -> 100123 }T
T{ 7 mk-empty-array ' drop array-each -> 7 }T
T{ mk-empty-array 1 arr dup ' is-exclusive array-each swap is-exclusive -> 1 1 }T
\ array-first: the first nonzero answer in order; none; an empty Array; the Array borrowed;
\ what lies below it is xt's to read, and stays.
: over? ( n x -- n y | n 0 ) unbox 2dup < and ;
mk-empty-array 3 box array-push 5 box array-push 9 box array-push constant a359
T{ 7 4 a359 ' over? array-first a359 rc@ -> 7 4 5 1 }T
T{ 7 9 a359 ' over? array-first -> 7 9 0 }T
mk-empty-array constant a0
T{ 7 1 a0 ' over? array-first -> 7 1 0 }T
\ Whether all are so: the first that is not ends the question.
: above? ( n x -- n flag ) unbox over > ;
: above+? ( m n x -- m' n flag ) rot 1+ -rot above? ;
T{ 2 a359 ' above? array-every?  3 a359 ' above? array-every?  9 a0 ' above? array-every? -> 2 true 3 false 9 true }T
T{ 0 4 a359 ' above+? array-every?  a359 rc@ -> 1 4 false 1 }T
\ Two beside each other: another length is another Array, and the order counts.
: of-two ( m n -- a ) swap box array-of-one swap box array-push ;
: alike? ( a1 a2 -- flag ) 2dup ['] = arrays-alike? -rot dec dec ;
T{ 3 5 of-two 3 5 of-two alike?  3 5 of-two 5 3 of-two alike?  3 5 of-two 3 box array-of-one alike?
   3 box array-of-one 3 5 of-two alike?  mk-empty-array mk-empty-array alike? -> true false false false true }T
a359 dec a0 dec
\ held+ and held-go: an Array a cell holds grows; let go, the cell holds nothing; again harmless.
variable held-cell  mk-empty-array held-cell !
T{ leaf dup inc dup held-cell held+ 4 box held-cell held+ held-cell @ array-size swap dup rc@
   held-cell held-go swap rc@ held-cell @ held-cell held-go -> 2 2 1 0 }T
\ held-more: on a cell that holds nothing the Array is made first.
T{ held-cell @  3 box held-cell held-more  4 box held-cell held-more  held-cell @ array-size
   held-cell held-go  held-cell @ -> 0 2 0 }T
\ held-each: each of them, in order; none of a cell that holds nothing.
: digit+ ( n v -- n' ) unbox swap 10 * + ;
T{ 1 held-cell ' + held-each  mk-empty-array held-cell !  3 box held-cell held+ 4 box held-cell held+
   0 held-cell ' digit+ held-each  held-cell held-go -> 1 34 }T
\ held-all-new and held-all-go: every cell of a range, the objects before let go; no cell.
create held-cells 0 , 0 ,
T{ leaf dup inc dup held-cells cell+ ! held-cells 2 cells bounds held-all-new rc@
   held-cells @ array-size held-cells cell+ @ array-size -> 1 0 0 }T
T{ held-cells 2 cells bounds held-all-go held-cells 2@ -> 0 0 }T
T{ held-cells dup held-all-new held-cells @ -> 0 }T
\ Interfaces: the return stack stays balanced.
T{ mk-empty-array 1 box ' array-push rs-checked array-size -> 1 }T
\ ---- Branch coverage round (S1c): the size of a ByteArray and the data address of a FloatArray.
T{ 0 box mk-empty-byte-array 7 byte-array-push 8 byte-array-push dup byte-array-size swap dec -> 2 box }T
T{ 0 box mk-empty-float-array f1.5 float-array-push dup float-array-cptr @ over sarray-cptr
   rot float-array-cptr = swap -> true f1.5 }T
cr .( src/rt/array.fs: all tests passed) cr
bye
