\ A stub of the Lean runtime word set lf-rt for the tests of src/il/, until
\ part P1's src/rt/ lands: built from the 2026-12-18 speed experiment's
\ rt.fs and extended with what the tests run. Not a product runtime: no
\ big numbers (their paths THROW rt-stub-throw), objects from ALLOCATE,
\ frees by recursion. Layout (cells): 0 the count (0 persistent), 1 the
\ tag + 256 * object fields, then the fields; a constructor's scalar area
\ follows its fields; a closure (tag 245) holds xt, arity, fixed count and
\ the fixed arguments; a string (249) its byte size, length, bytes.
\ Argument order is Lean's C order (src/il/RUNTIME_WORDS.md).

[undefined] lf-rt [if] table constant lf-rt [then]
get-current lf-rt set-current lf-rt >order
-4330 constant rt-stub-throw
: stub-fail ( -- ) rt-stub-throw throw ;
-1 1 rshift constant max-small
: scalar? ( x -- f ) 1 and 0<> ;
: box ( n -- x ) 2* 1+ ;
: unbox ( x -- n ) 1 rshift ;
\ A new object of bytes, nf object fields and a tag, count 1.
: new-obj ( bytes nf tag -- o ) rot allocate throw >r swap 8 lshift or r@ cell+ ! 1 r@ ! r> ;
: obj-nf ( o -- n ) cell+ @ 8 rshift ;
: ptr-tag ( o -- tag ) cell+ @ 255 and ;
: obj-tag ( x -- tag ) dup scalar? if unbox else ptr-tag then ;
: fields ( o -- addr ) 2 cells + ;
: alloc-ctor ( tag n ssz -- o ) over 2 + cells + swap rot new-obj ;
: ctor-get ( o i -- x ) cells swap fields + @ ;
: ctor-set ( o i x -- ) -rot cells swap fields + ! ;
: ctor-set-tag ( o tag -- ) over cell+ @ -256 and or swap cell+ ! ;
: ctor-get-usize ( o i -- u ) ctor-get ;
: ctor-set-usize ( o i u -- ) ctor-set ;
: sfield ( o off -- addr ) swap fields + ;
: ctor-get-uint8 ( o off -- u ) sfield c@ ;     : ctor-set-uint8 ( o off u -- ) -rot sfield c! ;
: ctor-get-uint16 ( o off -- u ) sfield w@ ;    : ctor-set-uint16 ( o off u -- ) -rot sfield w! ;
: ctor-get-uint32 ( o off -- u ) sfield l@ ;    : ctor-set-uint32 ( o off u -- ) -rot sfield l! ;
: ctor-get-uint64 ( o off -- u ) sfield @ ;     : ctor-set-uint64 ( o off u -- ) -rot sfield ! ;
: ctor-get-float ( o off -- u ) sfield @ ;      : ctor-set-float ( o off u -- ) -rot sfield ! ;
: box-uint64 ( u -- o ) 0 0 8 alloc-ctor tuck swap 0 swap ctor-set-uint64 ;
: unbox-uint64 ( o -- u ) 0 ctor-get-uint64 ;
: box-uint32 ( u -- x ) box ;  : unbox-uint32 ( x -- u ) unbox ;
: box-usize ( u -- o ) 0 0 8 alloc-ctor tuck swap 0 swap ctor-set-usize ;
: unbox-usize ( o -- u ) 0 ctor-get-usize ;

\ ---- counts
defer dec ( x -- )
: free-object ( o -- ) free throw ;
: cl@ ( o k -- x ) cells + @ ;
: children ( o -- addr n )
  dup ptr-tag 245 = if dup 5 cells + swap 4 cl@ exit then
  dup ptr-tag 246 = if dup 4 cells + swap 2 cl@ exit then dup fields swap obj-nf ;
: dec-children ( o -- ) children cells bounds ?do i @ dec cell +loop ;
: inc-ref-n ( o n -- ) over @ if swap +! else 2drop then ;
: inc-ref ( o -- ) 1 inc-ref-n ;
: inc-n ( x n -- ) over scalar? if 2drop else inc-ref-n then ;
: inc ( x -- ) 1 inc-n ;
: dec-ref ( o -- )
  dup @ 0= if drop exit then -1 over +! dup @ if drop exit then dup dec-children free-object ;
:noname ( x -- ) dup scalar? if drop else dec-ref then ; is dec
: is-exclusive ( o -- u8 ) @ 1 = 1 and ;
: is-shared ( o -- u8 ) is-exclusive 1 xor ;
: mark-persistent ( o -- )
  dup scalar? if drop exit then dup @ 0= if drop exit then 0 over !
  children cells bounds ?do i @ recurse cell +loop ;
: ctor-release ( o i -- ) 2dup ctor-get dec 1 ctor-set ;
: internal-panic-unreachable ( -- ) ." unreachable code reached" cr stub-fail ;

\ ---- Nat, small only
: small ( x -- x ) dup scalar? 0= if stub-fail then ;
: n2 ( a b -- u v ) small unbox swap small unbox swap ;
: nat ( u -- x ) dup max-small u> if stub-fail then box ;
: nat-add ( a b -- c ) n2 + nat ;
: nat-sub ( a b -- c ) n2 2dup u< if 2drop 0 else - then box ;
: nat-mul ( a b -- c ) n2 um* if stub-fail then nat ;
: nat-div ( a b -- c ) n2 ?dup if u/ else drop 0 then box ;
: nat-mod ( a b -- c ) n2 ?dup if umod then box ;
: nat-dec-eq ( a b -- u8 ) n2 = 1 and ;
: nat-dec-lt ( a b -- u8 ) n2 u< 1 and ;
: nat-dec-le ( a b -- u8 ) n2 u> 0= 1 and ;
: uint64-of-nat ( x -- u ) small unbox ;
: uint64-to-nat ( u -- x ) nat ;
: cstr-to-nat ( c-addr u -- x ) 2drop stub-fail ;
: nat-shiftr ( a b -- c ) n2 dup 63 u> if 2drop 0 else rshift then box ;
: uint32-of-nat ( x -- u ) small unbox $ffffffff and ;
: uint32-of-nat-mk ( x -- u ) uint32-of-nat ;
: uint32-to-nat ( u -- x ) box ;
: usize-of-nat ( x -- u ) small unbox ;
: usize-dec-eq ( a b -- u8 ) = 1 and ;
: usize-sub ( a b -- c ) - ;
: uint64-add ( a b -- c ) + ;
: uint64-mul ( a b -- c ) * ;
: uint64-dec-eq ( a b -- u8 ) = 1 and ;
: uint64-dec-le ( a b -- u8 ) u<= 1 and ;
: uint64-shift-right ( a b -- c ) 63 and rshift ;
: uint64-shift-left ( a b -- c ) 63 and lshift ;
: system-platform-nbits ( unit -- x ) drop 64 box ;
: uint64-dec-lt ( a b -- u8 ) u< 1 and ;
: uint64-mod ( a b -- c ) ?dup if umod then ;
: uint64-div ( a b -- c ) ?dup if u/ else drop 0 then ;
: nat-pow ( a b -- c ) n2 1 swap 0 ?do over um* if stub-fail then loop nip nat ;
: uint8-add ( a b -- c ) + 255 and ;
: uint16-shift-left ( a b -- c ) 15 and lshift $ffff and ;
: uint32-add ( a b -- c ) + $ffffffff and ;
: usize-add ( a b -- c ) + ;
: usize-mul ( a b -- c ) * ;
: usize-dec-lt ( a b -- u8 ) u< 1 and ;

\ ---- Int, small only: a boxed signed scalar
: nat-to-int ( x -- x ) small ;
: int ( n -- x ) dup 2* 2/ over <> if stub-fail then 2* 1+ ;
: int-neg ( a -- c ) small 2/ negate int ;
: int-sub ( a b -- c ) small 2/ swap small 2/ swap - int ;

\ ---- closures (tag 245): xt, arity, fixed count, fixed arguments
: alloc-closure ( xt arity n -- o )
  dup 5 + cells 0 245 new-obj >r r@ 4 cells + ! r@ 3 cells + ! r@ 2 cells + ! r> ;
: closure-set ( o i a -- ) -rot 5 + cells + ! ;
: need ( f -- k ) dup 3 cl@ swap 4 cl@ - ;
\ The n arguments on top moved to a heap buffer, and back.
: >args ( a1 .. an n -- buf n )
  dup cells allocate throw over 0 ?do rot over 3 pick i - 1- cells + ! loop swap ;
: args> ( buf n -- a1 .. an ) 0 ?do dup i cells + @ swap loop free throw ;
\ The fixed arguments counted again, then the closure let go.
: fixed> ( o -- i*x ) dup 4 cl@ 0 ?do dup i 5 + cl@ dup inc swap loop dec ;
: call-exact ( buf n f -- r ) dup 2 cl@ >r -rot 2>r fixed> 2r> args> r> execute ;
: copy-fixed ( c f -- c ) dup 4 cl@ 0 ?do 2dup i 5 + cl@ dup inc i swap closure-set loop dec ;
: place-args ( c k buf n -- c )
  0 ?do 2 pick 2 pick i + 2 pick i cells + @ closure-set loop free throw drop ;
: under-apply ( f a1 .. an n -- c )
  >args rot dup 2 cl@ over 3 cl@ 2 pick 4 cl@ 4 pick + alloc-closure
  over 4 cl@ >r swap copy-fixed r> 2swap place-args ;
defer apply-m ( f a1 .. an n -- r )
: over-apply ( f a1 .. an n k -- r )
  tuck - swap >r >args r> -rot 2>r apply-m 2r> dup >r args> r> apply-m ;
:noname ( f a1 .. an n -- r )
  dup 1+ pick need 2dup = if drop >args rot call-exact exit then
  2dup u> if over-apply exit then drop under-apply ; is apply-m
: apply-word ( n "name" -- ) create , does> @ apply-m ;
1 apply-word apply-1   2 apply-word apply-2   3 apply-word apply-3   4 apply-word apply-4
5 apply-word apply-5   6 apply-word apply-6   7 apply-word apply-7   8 apply-word apply-8

\ ---- strings (tag 249): byte size, length, bytes (and a 0 byte)
: str-bytes ( s -- c-addr u ) dup 4 cells + swap 2 cl@ ;
: str-length ( s -- n ) 3 cl@ ;
: new-string ( sz len -- s ) over 4 cells + 1+ 0 249 new-obj tuck 3 cells + ! tuck 2 cells + ! ;
: mk-string-unchecked ( c-addr sz len -- s ) over swap new-string dup >r 4 cells + swap move r> ;
: string-append {: s1 s2 -- s :}
  s1 str-bytes nip s2 str-bytes nip + s1 str-length s2 str-length + new-string {: s :}
  s1 str-bytes s 4 cells + swap move
  s2 str-bytes s 4 cells + s1 str-bytes nip + swap move s1 dec s ;
: string-length ( s -- x ) str-length box ;
: string-utf8-byte-size ( s -- x ) 2 cl@ box ;
: string-dec-eq ( s1 s2 -- u8 ) str-bytes rot str-bytes compare 0= 1 and ;
: string-of-usize ( u -- s ) 0 <# #s #> dup mk-string-unchecked ;
\ A character pushed: ASCII only.
: string-push ( s c -- s' ) dup 127 u> if stub-fail then
  pad c! pad 1 1 mk-string-unchecked {: t :} t string-append t dec ;

\ ---- arrays (tag 246): size, capacity, items
: new-array ( cap -- a ) dup 4 + cells 0 246 new-obj 0 over 2 cells + ! tuck 3 cells + ! ;
: mk-empty-array-with-capacity ( x -- a ) small unbox new-array ;
: array-get-size ( a -- x ) 2 cl@ box ;
: array-size ( a -- u ) 2 cl@ ;
: item ( a i -- addr ) 4 + cells + ;
: array-uget-borrowed ( a i -- x ) item @ ;
: array-uget ( a i -- x ) item @ dup inc ;
: array-fget ( a x -- v ) unbox array-uget ;
: array-fget-borrowed ( a x -- v ) unbox array-uget-borrowed ;
\ A copy with room for one more, the items counted again, the old one let go.
: grown ( a -- a' ) dup 2 cl@ dup 2* 4 max new-array tuck 2 cells + !
  over 4 cells + over 4 cells + 2 pick 2 cl@ cells move
  dup 4 cells + over 2 cl@ cells bounds ?do i @ inc cell +loop swap dec ;
: full? ( a -- f ) dup 2 cl@ swap 3 cl@ = ;
: array-push ( a v -- a' ) swap dup is-exclusive 0= over full? or if grown then
  tuck dup 2 cl@ item ! 1 over 2 cells + +! ;
\ An item replaced, in a copy when the array is shared.
: array-uset ( a i v -- a' ) {: a i v :} a is-exclusive 0= if a grown to a then
  a i item dup @ dec v swap ! a ;
: array-mk ( list -- a ) 0 new-array over begin dup obj-tag while
  dup 0 ctor-get dup inc rot swap array-push swap 1 ctor-get repeat drop swap dec ;
: string-cstr ( s -- c-addr ) 4 cells + ;
: string-size ( s -- n ) 2 cl@ 1+ ;
set-current previous
