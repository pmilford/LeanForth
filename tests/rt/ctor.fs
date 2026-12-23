\ Unit tests of src/rt/ctor.fs (group 2 of the runtime): constructors, their object, usize and
\ scalar fields, tags, release, boxing, and the words kept from il-speed-kept/rt.fs.
include ../support/tester.fs
include ../support/checks.fs
require ../../src/rt/ctor.fs
lf-rt order+ lf-rt-private order+

\ alloc-ctor: the tag, the field count, one heartbeat, the size with the scalar bytes.
T{ heartbeats@ 3 2 5 alloc-ctor dup ptr-tag over ctor-num-objs rot cs-sz heartbeats@ 4 roll -
   -> 3 2 32 1 }T
\ A size that is not a whole number of cells has its last cell zeroed.
T{ 0 1 0 alloc-ctor dup 0 -1 ctor-set free-object 0 0 1 alloc-ctor 1 cells + @ -> 0 }T
T{ 0 0 4 alloc-ctor 0 ctor-get-uint32 -> 0 }T
\ alloc-known, whose header and class are worked out before: alloc-ctor's header, a slot of
\ the same class and one heartbeat, at each shape the emitter gives it; the shapes it is not
\ for (a last cell to zero, above the small classes) are refused by known-ctor?.
: both-headers ( tag n ssz -- h h' ) 3dup alloc-ctor @ >r known-ctor alloc-known @ r> ;
: both-pages ( tag n ssz -- b b' )
  3dup alloc-ctor page-of @ >r known-ctor alloc-known page-of @ r> ;
: same-alloc? ( tag n ssz -- flag ) 3dup both-headers = >r both-pages = r> and ;
T{ 0 0 0 same-alloc? 0 0 8 same-alloc? 3 2 0 same-alloc? 7 1 16 same-alloc?
   -> true true true true }T
T{ 244 255 0 same-alloc? 1 255 2048 same-alloc? -> true true }T
T{ heartbeats@ 3 2 0 known-ctor alloc-known drop heartbeats@ swap - -> 1 }T
T{ 0 0 known-ctor? 2 8 known-ctor? 2 5 known-ctor? 0 1 known-ctor? -> true true false false }T
T{ 255 2048 known-ctor? 255 2056 known-ctor? -> true false }T
\ Object fields: set consumes, get borrows; a constructor's dec frees its fields.
: leaf ( -- o ) 0 0 0 alloc-ctor ;
T{ 1 2 0 alloc-ctor dup 0 5 box ctor-set dup 1 7 box ctor-set dup 1 ctor-get unbox swap
   0 ctor-get unbox -> 7 5 }T
T{ leaf dup inc dup 1 1 0 alloc-ctor tuck swap 0 swap ctor-set dec rc@ -> 1 }T
\ ctor-set-tag changes the tag only; ctor-release puts box 0 in the field.
T{ 4 3 0 alloc-ctor dup 9 ctor-set-tag dup ptr-tag over ctor-num-objs rot rc@ -> 9 3 1 }T
T{ leaf dup inc 0 1 0 alloc-ctor 2dup 0 rot ctor-set dup 0 ctor-release 0 ctor-get swap rc@
   -> 0 box 1 }T
\ Scalar fields of every width at their byte offsets after the object fields, and their
\ neighbours untouched; widths wrap their value.
: sc ( -- o ) 0 1 16 alloc-ctor dup 0 1 box ctor-set ;
T{ sc dup 8 $ab ctor-set-uint8 dup 9 $cd ctor-set-uint8 dup 8 ctor-get-uint8 swap 9
   ctor-get-uint8 -> $ab $cd }T
T{ sc dup 10 $1234 ctor-set-uint16 dup 12 -1 ctor-set-uint16 dup 10 ctor-get-uint16 swap 12
   ctor-get-uint16 -> $1234 $ffff }T
T{ sc dup 12 -1 ctor-set-uint32 dup 8 7 ctor-set-uint32 dup 12 ctor-get-uint32 swap 8
   ctor-get-uint32 -> 1 32 lshift 1- 7 }T
T{ sc dup 8 -2 ctor-set-uint64 dup 16 5 ctor-set-uint64 dup 8 ctor-get-uint64 swap 16
   ctor-get-uint64 -> -2 5 }T
T{ sc dup 8 -3 ctor-set-float dup 16 9 ctor-set-float32 dup 8 ctor-get-float swap 16
   ctor-get-float32 -> -3 9 }T
T{ sc dup 1 44 ctor-set-usize 1 ctor-get-usize -> 44 }T
\ Boxing: UInt32 and smaller are scalars; UInt64, USize, Float, Float32 constructors of tag 0.
T{ 1 32 lshift 1- box-uint32 dup scalar? swap unbox-uint32 -> true 1 32 lshift 1- }T
T{ heartbeats@ -1 box-uint64 dup ptr-tag swap unbox-uint64 heartbeats@ 3 roll - -> 0 -1 1 }T
T{ max-n box-usize unbox-usize 12345 box-float unbox-float 77 box-float32 unbox-float32
   -> max-n 12345 77 }T
T{ 1 32 lshift box-float32 unbox-float32 -> 0 }T
\ The words of il-speed-kept/rt.fs.
T{ 2 3 obj-alloc dup obj-nf over ptr-tag rot 5 box over 1 set-field 1 proj unbox -> 3 2 5 }T
T{ 2 3 obj-alloc dup free-obj 2 3 obj-alloc = -> true }T
\ persistent-ctor: count 0, the fields in order, never freed.
3 box 4 box 2 2 persistent-ctor pc
T{ pc rc@ pc ptr-tag pc ctor-num-objs pc 0 ctor-get unbox pc 1 ctor-get unbox -> 0 2 2 3 4 }T
T{ pc dec pc inc pc rc@ -> 0 }T
\ Interfaces: the return stack stays balanced.
T{ sc 8 5 ' ctor-set-uint16 rs-checked -> }T
\ Filling a new constructor (review M3): object fields by index, scalars by offset.
: fields ( o -- x0 x1 tag ) dup 0 ctor-get over 1 ctor-get rot ptr-tag ;
T{ 1 box 2 box 3 ctor-2 fields 4 box 5 ctor-1 dup 0 ctor-get swap ptr-tag
   -> 1 box 2 box 3 4 box 5 }T
T{ 1 box 0 box list-cons fields 6 box option-some dup 0 ctor-get swap ptr-tag
   -> 1 box 0 box 1 6 box 1 }T
\ take-field: field i with a count of its own, the object gone, or kept when shared; a scalar.
T{ 1 box 2 box 5 ctor-2 dup 7 box swap 0 ctor-2 1 take-field tuck = swap rc@ -> true 1 }T
T{ 1 box 2 box 5 ctor-2 9 box 0 ctor-2 dup inc dup 0 take-field rc@ swap rc@ -> 2 1 }T
T{ 8 box 9 box 0 ctor-2 dup inc dup 1 take-field swap 0 take-field -> 9 box 8 box }T
T{ 8 box 9 box 0 ctor-2 1 ' take-field rs-checked -> 9 box }T
\ option-take: the value with a count of its own, the Option gone; an Option shared is kept,
\ its value counted once more; a scalar value; 0 for none.
T{ 1 0 5 ctor-2 dup option-some option-take tuck = swap rc@ -> true 1 }T
T{ 1 0 5 ctor-2 option-some dup inc dup option-take rc@ swap rc@ -> 2 1 }T
T{ 6 box option-some option-take 0 box option-take -> 6 box 0 }T
\ Except (moved here from rt/interp.fs and bridge/kexc.fs): error tag 0, ok tag 1, one field.
T{ 7 box except-error dup 0 ctor-get over ptr-tag rot ctor-num-objs -> 7 box 0 1 }T
T{ 8 box except-ok dup 0 ctor-get over ptr-tag rot ctor-num-objs -> 8 box 1 1 }T
\ list-first (review tr-p3b R1): the first nonzero answer from the head on; 0 for none and
\ for nil; the list borrowed (its count kept).
: over4 ( x -- y | 0 ) unbox dup 4 > and ;
: l3 ( -- l ) 3 box 5 box 9 box 0 box list-cons list-cons list-cons ;
T{ l3 dup ' over4 list-first swap dup rc@ swap dec -> 5 1 }T
T{ 0 box ' over4 list-first -> 0 }T
\ What lies below the list is xt's to read, and stays: the bound 8, then 9; nil.
: over? ( n x -- n y | n 0 ) unbox 2dup < and ;
l3 constant l3'
T{ 7 8 l3' ' over? list-first -> 7 8 9 }T
T{ 7 9 l3' ' over? list-first -> 7 9 0 }T
T{ 7 0 box ' over? list-first -> 7 0 }T
\ list-each: each element from the head on, the list borrowed; nil runs nothing.
variable total
: sum+ ( x -- ) unbox total +! ;
T{ 0 total ! l3 dup ' sum+ list-each dup rc@ swap dec total @ -> 1 17 }T
T{ 7 total ! 0 box ' sum+ list-each total @ -> 7 }T
\ What lies below the list is xt's own (an accumulator).
: digit+ ( n x -- n' ) unbox swap 10 * + ;
T{ 1 l3' ' digit+ list-each l3' dec -> 1359 }T
\ ctor-n: n fields in order and scalar bytes, set with u8-field!; no field at all.
T{ 3 box 4 box 5 box 6 box 7 4 2 ctor-n 9 swap 4 cells u8-field! 8 swap 4 cells 1+ u8-field!
   dup obj-tag over ctor-num-objs 2 pick 0 ctor-get 3 pick 3 ctor-get 4 pick 4 cells ctor-get-uint8
   5 pick 4 cells 1+ ctor-get-uint8 6 roll dec -> 7 4 3 box 6 box 9 8 }T
T{ 3 0 8 ctor-n dup obj-tag swap dup ctor-num-objs swap dec -> 3 0 }T
T{ 1 box 2 box 3 box 5 ctor-3 dup obj-tag over 0 ctor-get 2 pick 2 ctor-get 3 roll dec
   -> 5 1 box 3 box }T
: never ( x -- 0 ) drop 0 ;
T{ l3 dup ' never list-first swap dec -> 0 }T
T{ 7 box 2 1 0 alloc-ctor 1 field! 1 ctor-get -> 7 box }T
: high-set ( -- o ) 0 0 8 alloc-ctor dup 0 -1 ctor-set-uint64 ;
T{ 5 high-set 0 u32-field! 0 ctor-get-uint64 6 high-set 0 u64-field! 0 ctor-get-uint64
   -> $ffffffff00000005 6 }T
cr .( src/rt/ctor.fs: all tests passed) cr
bye
