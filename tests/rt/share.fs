\ Unit tests of src/rt/share.fs (group 10 of the runtime): lean_sharecommon_quick. Equal
\ constructors, arrays, scalar arrays, strings and big numbers become one object, and only
\ those; an unequal tag, scalar field, length or element keeps two; the argument and its
\ counts stay; a tree with sharing is walked once; a call after a large one and after one
\ that was thrown out of; no heap. That Lean's bytes come of it: tests/elab/elab_output.py
\ and the module files of Init/Data/UInt (docs/design/OWN_BUILD.md, section 3).
include ../support/tester.fs
include ../support/checks.fs
\ The k-th allocation refused (refuse-at), by ALLOCATE or RESIZE.
variable allocs  variable refuse-at
: refused-now? ( -- flag ) 1 allocs +!  allocs @ refuse-at @ = ;
: allocate ( u -- addr ior ) refused-now? if drop 0 -1 else allocate then ;
: resize ( addr u -- addr' ior ) refused-now? if drop -1 else resize then ;
require ../../src/rt/share.fs
require ../../src/rt/nat.fs
lf-rt order+ lf-rt-private order+

: str ( c-addr u -- s ) mk-string ;
: pair ( x y -- o ) 0 ctor-2 ;
: fld ( o i -- x ) ctor-get ;
: both ( o -- x y ) dup 0 fld swap 1 fld ;
: one? ( o -- flag ) both = ;   \ its two fields are one object
: shared-one? ( x y -- flag ) pair dup sharecommon-quick dup one? swap dec swap dec ;

\ ---- What becomes one: x and y are made apart and equal
T{ s" ab" str s" ab" str shared-one? -> true }T
T{ s" " str s" " str shared-one? -> true }T
T{ 5 box s" ab" str pair 5 box s" ab" str pair shared-one? -> true }T
: three ( -- a ) mk-empty-array 1 box array-push s" x" str array-push 3 box array-push ;
T{ three three shared-one? -> true }T
T{ mk-empty-array mk-empty-array shared-one? -> true }T
\ (Room to spare is no part of an array.)
: roomy ( -- a ) 9 box mk-empty-array-with-capacity
  1 box array-push s" x" str array-push 3 box array-push ;
T{ three roomy shared-one? -> true }T
: bytes ( u1 u2 -- b ) 2 box mk-empty-byte-array rot byte-array-push swap byte-array-push ;
T{ 1 2 bytes 1 2 bytes shared-one? -> true }T
: big ( -- n ) s" 18446744073709551616" cstr-to-nat ;
T{ big big shared-one? -> true }T
\ A constructor's scalar fields: the same bytes are one.
: with-u8 ( x u -- o ) swap 0 1 1 alloc-ctor 0 field! tuck 8 rot ctor-set-uint8 ;
T{ s" x" str 7 with-u8 s" x" str 7 with-u8 shared-one? -> true }T
\ Deep: a pair of two equal trees of pairs, strings and numbers.
: tree ( -- o ) big s" k" str pair  three pair  1 2 bytes pair ;
T{ tree tree shared-one? -> true }T

\ ---- What stays two
T{ s" ab" str s" ac" str shared-one? -> false }T
T{ s" ab" str s" abc" str shared-one? -> false }T
T{ s" x" str 7 with-u8 s" x" str 8 with-u8 shared-one? -> false }T
T{ 5 box 6 box pair 5 box 6 box 1 ctor-2 shared-one? -> false }T       \ their tags
\ (The tag is in the hash too, so content= itself is asked.)
T{ 5 box 6 box pair 5 box 6 box 1 ctor-2 content=  5 box 6 box pair dup content= -> false true }T
T{ 5 box 0 ctor-1 5 box 0 box pair shared-one? -> false }T
\ The same tag, size and bytes, but one field and 8 bytes of scalars.
: with-u64 ( x u -- o ) swap 0 1 8 alloc-ctor 0 field! tuck 2 cells + ! ;
T{ 5 box 7 box with-u64 5 box 7 box pair shared-one? -> false }T
T{ three three 4 box array-push shared-one? -> false }T
T{ mk-empty-array 0 box mk-empty-byte-array shared-one? -> false }T
T{ 1 2 bytes 2 1 bytes shared-one? -> false }T
T{ big big 1 box nat-add shared-one? -> false }T
T{ big s" -18446744073709551616" cstr-to-int shared-one? -> false }T
\ A module file's number has its size in the header, the heap's has none: never one object,
\ as in lean_sharecommon_eq; two of module files are.
: filed ( n -- n' ) dup @ over mpz-byte-size 32 lshift or over ! ;
T{ big cs-sz big filed cs-sz -> 0 40 }T
T{ big big filed shared-one? -> false }T
T{ big filed big filed shared-one? -> true }T

\ Equal strings or scalar arrays of different capacity stay two, as in the C++.
: spare ( -- s ) s" a" str [char] b string-push ;
: roomy-bytes ( -- b ) 9 box mk-empty-byte-array 1 byte-array-push 2 byte-array-push ;
T{ s" ab" str spare string-eq  s" ab" str spare shared-one?  1 2 bytes roomy-bytes shared-one?
   -> true false false }T

\ ---- What it does not look into: a closure is the argument's own, with one count more
: adder ( x y -- z ) unbox swap unbox + box ;
: add5 ( -- c ) ['] adder 2 1 alloc-closure 5 box over closure-arg-cptr ! ;
add5 add5 pair constant cs
T{ cs sharecommon-quick dup one? over 0 fld cs 0 fld = rot 1 fld rc@ -> false true 2 }T

\ ---- The result's parts are the old ones' values; scalars and a scalar itself
T{ 7 box sharecommon-quick -> 7 box }T
T{ 5 box s" ab" str pair sharecommon-quick dup 0 fld swap 1 fld string-text s" ab" compare
   -> 5 box 0 }T
T{ s" x" str 7 with-u8 sharecommon-quick dup 8 ctor-get-uint8 swap ptr-tag -> 7 0 }T
T{ roomy sharecommon-quick dup array-size swap array-m-capacity @ -> 3 3 }T

\ ---- Counts: the argument as it was (its strings are used by the result too), and all given
\ back with the result
s" a" str constant sa  s" a" str constant sb
sa sb pair constant p
p sharecommon-quick constant r
T{ p rc@ p one? sa rc@ sb rc@ r one? r rc@ -> 1 false 3 1 true 1 }T
T{ r dec sa rc@ sb rc@ p one? -> 1 1 false }T
\ An object that lives for ever (count 0) is copied like any other, and stays so.
s" z" str s" z" str pair dup mark-persistent constant q
T{ q sharecommon-quick dup q <> over one? rot dec q rc@ -> true true 0 }T

\ ---- A tree of 2^20 paths, 20 pairs: each made once (a heartbeat is an object made)
: doubled ( o -- o' ) dup inc dup pair ;
: tower ( -- o ) s" t" str 20 0 do doubled loop ;
: foot ( o -- c-addr u ) 20 0 do dup one? 0= abort" two" 0 fld loop string-text ;
: made ( o -- r n ) 0 heartbeats! sharecommon-quick heartbeats@ ;
T{ tower made swap foot s" t" compare -> 20 0 }T
\ Two towers made apart are one.
T{ tower tower shared-one? -> true }T

\ ---- Many objects, then few: the tables are small again
: many ( n -- a ) mk-empty-array swap 0 ?do i box i 1 and box pair array-push loop ;
T{ 5000 many sharecommon-quick dup array-size swap 4999 array-get-core both
   sharer sh-set htab-slots htab-small-slots <= sharer sh-objects slab-count sharer sh-cache memo-count
   sharer sh-objects slab-capacity htab-small-slots <= -> 5000 4999 box 1 box true 0 0 true }T

\ ---- The copies not needed are let go: after the first calls no page of the heap is new
: shared-pair ( -- ) s" a" str s" b" str pair  s" a" str s" b" str pair  pair
  dup sharecommon-quick dec dec ;
: pairs ( n -- ) 0 ?do shared-pair loop ;
10 pairs  page-next @ constant pages
T{ 100000 pairs page-next @ pages - -> 0 }T

\ ---- No heap for a table: out of memory, and the next call is right
: refused-at ( a k -- code ) allocs @ + refuse-at !
  ['] sharecommon-quick catch nip 0 refuse-at ! ;
sharer-free
T{ 5000 many 1 refused-at 0<> s" ab" str s" ab" str shared-one? -> true true }T
\ Deeper than the return stack: its overflow, and the next call is right.
: chain ( n -- l ) 0 box swap 0 ?do 7 box swap pair loop ;
T{ 3000000 chain ' sharecommon-quick catch nip 0<> tree tree shared-one? -> true true }T
cr .( src/rt/share.fs: all tests passed) cr
bye
