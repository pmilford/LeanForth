\ Unit tests of src/rt/array.fs (group 6 of the runtime): Array and ByteArray, the in-place
\ rule (exclusive in place, shared copied), Lean's growth, counts of elements, bounds.
include ../support/tester.fs
include ../support/checks.fs
require ../../src/rt/array.fs
require ../../src/rt/ctor.fs
lf-rt-private order+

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
T{ 0 box mk-empty-byte-array 7 byte-array-push 300 byte-array-push dup byte-array-size
   over 1 byte-array-uget rot 0 box byte-array-fget -> 2 44 7 }T
T{ 0 box mk-empty-byte-array 1 byte-array-push dup byte-array-capacity swap 2 byte-array-push
   byte-array-capacity -> 2 2 }T
T{ 0 box mk-empty-byte-array 1 byte-array-push 2 byte-array-push 3 byte-array-push
   byte-array-capacity -> 6 }T
T{ 0 box mk-empty-byte-array 5 byte-array-push dup inc dup 0 9 byte-array-uset 0 byte-array-uget
   swap 0 byte-array-uget -> 9 5 }T
T{ 0 box mk-empty-byte-array 5 byte-array-push dup 3 box byte-array-get swap 0 box byte-array-get
   -> 0 5 }T
T{ 0 box mk-empty-byte-array 5 byte-array-push 0 box 6 byte-array-set 1 box 7 byte-array-set
   dup byte-array-size swap 0 byte-array-uget -> 1 6 }T
T{ 0 box mk-empty-byte-array 5 byte-array-push dup inc copy-byte-array dup byte-array-size
   swap ptr-tag -> 1 tag-sarray }T
\ Interfaces: the return stack stays balanced.
T{ mk-empty-array 1 box ' array-push rs-checked array-size -> 1 }T
cr .( src/rt/array.fs: all tests passed) cr
bye
