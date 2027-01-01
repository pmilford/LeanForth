\ Unit tests of src/rt/ir.fs (the IR forms' del and unreachable) and src/rt/externs.fs
\ (externs of Init, Std and Lean the groups 1 to 9 lack): every outcome of each word,
\ their stack effects (rs-checked), and the counts left as lean.h leaves them.
include ../support/tester.fs
include ../support/checks.fs
require ../../src/rt/ir.fs
require ../../src/rt/externs.fs
require ../../src/lib/decimal.fs
lf-rt order+

\ del-object: an object's memory back, its children untouched; a scalar left alone.
: leaf ( -- o ) 0 0 0 alloc-ctor ;
T{ leaf dup inc 1 1 0 alloc-ctor dup 0 3 pick ctor-set del-object rc@ -> 2 }T   \ not counted down
T{ 7 box del-object -> }T
T{ 7 box ' del-object rs-checked -> }T
\ internal-panic-unreachable: Lean's message, then the internal panic's THROW.
T{ ' internal-panic-unreachable catch -> rt-internal-panic }T

\ The borrowed array reads: the element's count unchanged; out of bounds the default,
\ counted up, and Lean's message (on standard error).
: arr ( -- a ) 0 box mk-empty-array-with-capacity leaf array-push 9 box array-push ;
arr constant a2
T{ a2 0 array-get-core rc@ a2 0 array-uget-borrowed rc@ -> 1 1 }T
T{ a2 1 array-uget-borrowed a2 1 box array-fget-borrowed -> 9 box 9 box }T
T{ a2 0 box array-fget-borrowed a2 0 array-get-core = -> true }T
leaf constant def
T{ def a2 0 box array-get-borrowed a2 0 array-get-core = a2 0 array-get-core rc@ -> true 1 }T
T{ def a2 2 box array-get-borrowed def = def rc@ -> true 2 }T
T{ def a2 -1 1 rshift box array-get-borrowed def = -> true }T   \ the largest small index
s" 99999999999999999999" cstr-to-nat constant huge
T{ def a2 huge array-get-borrowed def = -> true }T            \ a big Nat index: out of bounds
T{ def a2 1 box ' array-get-borrowed rs-checked -> 9 box }T
T{ a2 1 ' array-uget-borrowed rs-checked a2 1 box ' array-fget-borrowed rs-checked
   -> 9 box 9 box }T

\ Objects: is-scalar and is-exclusive-obj as 0/1, ptr-addr the address, void-mk lets x
\ go, runtime-forget keeps o. runtime-mark-persistent marks nothing: the first object given
\ to it is held by one count more, a later one is as it was.
T{ 7 box is-scalar leaf is-scalar -> 1 0 }T
T{ leaf dup is-exclusive-obj swap dup inc is-exclusive-obj -> 1 0 }T
T{ leaf dup ptr-addr = -> true }T
T{ heartbeats@ leaf void-mk heartbeats@ rot - -> 0 box 1 }T
T{ leaf dup inc dup void-mk swap rc@ -> 0 box 1 }T
T{ runtime-first-marked leaf runtime-mark-persistent dup rc@ swap dup dec rc@ -> 0 2 1 }T
T{ runtime-first-marked rc@ leaf runtime-mark-persistent dup rc@ swap runtime-first-marked =
   -> 1 1 false }T
\ Refused until part P6 (externs.fs): no such runtime word, so a seed's call of it is
\ the loader's not-yet word, which names it (review tr-s1 L3).
\ A word that runs once, when the first object is marked; not when another has been.
variable marks   : one-mark ( -- ) 1 marks +! ;
: marked-twice ( -- n ) runtime-when-marked!
  2 0 do leaf runtime-mark-persistent drop loop marks @ ;
context-new throw context-use   T{ ' one-mark marked-twice -> 1 }T
context-new throw context-use   T{ ' one-mark runtime-when-marked! 0 marked-twice -> 1 }T
context-main context-use
T{ ' one-mark marked-twice -> 1 }T
T{ s" runtime-mark-multi-threaded" lf-rt search-wordlist -> 0 }T
T{ leaf dup inc dup runtime-forget swap rc@ -> 0 box 2 }T
T{ leaf dup runtime-hold swap rc@ -> 0 box 1 }T
\ Linear marks: set on an exclusive array in place, on a shared one's copy (the
\ original's count down); propagated only from a marked source; a scalar array's
\ element size and a string's length unchanged by the mark.
: arr1 ( -- a ) 0 box mk-empty-array-with-capacity 7 box array-push ;
: marked? ( o -- flag ) @ $80 48 lshift and 0<> ;
T{ arr1 dup array-mark-linear tuck = swap marked? -> true true }T
: mark-shared ( a -- copy-marked? count a-marked? same? )
  dup inc dup array-mark-linear 2dup = >r marked? swap dup rc@ swap marked? r> ;
T{ arr1 mark-shared -> true 1 false false }T
T{ arr1 array-mark-linear arr1 array-propagate-mark marked? -> true }T
T{ arr1 arr1 array-propagate-mark marked? -> false }T
: bytes2 ( u1 u2 -- a ) 0 box mk-empty-byte-array rot byte-array-push swap byte-array-push ;
T{ 1 2 bytes2 sarray-mark-linear dup marked? swap sarray-elem-size -> true 1 }T
T{ 1 2 bytes2 sarray-mark-linear 3 4 bytes2 sarray-propagate-mark marked? -> true }T
T{ 1 2 bytes2 3 4 bytes2 sarray-propagate-mark marked? -> false }T
T{ s" ab" mk-string string-mark-linear dup marked? swap string-length unbox -> true 2 }T
T{ s" ab" mk-string string-mark-linear s" c" mk-string string-propagate-mark marked? -> true }T
T{ s" ab" mk-string s" c" mk-string string-propagate-mark marked? -> false }T
\ sarray-dec-eq: the same object, equal bytes, other bytes, another size.
T{ 1 2 bytes2 dup sarray-dec-eq -> 1 }T
T{ 1 2 bytes2 1 2 bytes2 sarray-dec-eq  1 2 bytes2 1 3 bytes2 sarray-dec-eq -> 1 0 }T
T{ 1 2 bytes2 0 box mk-empty-byte-array 1 byte-array-push sarray-dec-eq -> 0 }T
\ byteslice-beq: the bytes from the start to the stop, whatever is around them.
: slice ( a start stop -- slice )
  box swap box rot 0 3 0 alloc-ctor >r r@ 0 rot ctor-set r@ 1 rot ctor-set r@ 2 rot ctor-set r> ;
T{ 1 2 bytes2 1 2 slice 2 9 bytes2 0 1 slice byteslice-beq
   1 2 bytes2 0 1 slice 2 1 bytes2 0 1 slice byteslice-beq -> 1 0 }T
T{ 1 2 bytes2 0 2 slice 1 2 bytes2 0 1 slice byteslice-beq
   1 2 bytes2 1 1 slice 3 4 bytes2 2 2 slice byteslice-beq -> 0 1 }T
\ expr-data: the UInt64 after the object fields (an Expr.app of two fields here).
: expr2 ( -- e ) 5 2 8 alloc-ctor dup 0 leaf ctor-set dup 1 leaf ctor-set
  dup 16 123456789012345 ctor-set-uint64 ;
T{ expr2 expr-data 0 0 8 alloc-ctor dup 0 77 ctor-set-uint64 expr-data -> 123456789012345 77 }T
T{ 0 box manual-get-root dup string-cstr swap string-size 1-
   s" https://lean-lang.org/doc/reference/4.35.0/" compare -> 0 }T
\ ShareCommon.State.shareCommon: the pair of the object and the state, both consumed, the
\ state factory only borrowed.
0 0 0 alloc-ctor constant factory   0 0 0 alloc-ctor constant sc-state   0 0 0 alloc-ctor constant sc-object
T{ factory sc-state sc-object ' state-sharecommon rs-checked
   dup 0 ctor-get sc-object = over 1 ctor-get sc-state = rot ptr-tag -> true true 0 }T
T{ factory rc@ sc-state rc@ sc-object rc@ -> 1 1 1 }T
\ IO.initializing: true while the initialisers run, false once they are marked done.
T{ io-initializing io-mark-end-initialization io-initializing -> 1 0 }T
T{ 1 2 ' uint64-mix-hash rs-checked 0 box ' get-githash rs-checked drop -> 16582581243253999004 }T
\ Whether this is a stage 0 is what the command line said, 0 without a word.
T{ 0 box internal-is-stage0  true runtime-stage0!  0 box internal-is-stage0  runtime-stage0?
   false runtime-stage0!  0 box internal-is-stage0 -> 0 1 true 0 }T

\ Pinned Lean's values (tests/rt/externs-values.txt, made by tests/rt/externs_values.py):
\ a kind word, the Forth that computes the value, }= and Lean's result.
variable compare-xt  variable lean-rows  variable differ
: w-same ( u -- flag ) parse-name decimal>u = ;
: i-same ( x -- flag ) int>decimal parse-name compare 0= ;
\ The text after }= and its space (the text interpreter took the space).
: s-same ( s -- flag ) dup string-cstr swap string-size 1- 0 parse compare 0= ;
: w{ ( -- ) ['] w-same compare-xt ! ;
: i{ ( -- ) ['] i-same compare-xt ! ;
: s{ ( -- ) ['] s-same compare-xt ! ;
: }= ( x "result" -- ) compare-xt @ execute 1 lean-rows +!
  0= if 1 differ +! ." differs from Lean: " source type cr then ;
include externs-values.txt
T{ lean-rows @ differ @ -> 53 0 }T
cr .( src/rt/ir.fs and externs.fs: all tests passed) cr
bye
