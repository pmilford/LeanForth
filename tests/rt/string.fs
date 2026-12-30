\ Unit tests of src/rt/string.fs (group 7 of the runtime): the string object, UTF-8
\ positions in and out of range, the in-place rule, lossy decoding, order, hashes, lists,
\ byte arrays, literals and names. tests/rt/lean-values.txt holds pinned Lean's values of
\ the same words on 725 calls; these cases pin the counts, capacities and edges.
include ../support/tester.fs
include ../support/checks.fs
require ../../src/rt/string.fs
lf-rt order+ lf-rt-private order+

: str ( addr u -- s ) mk-string ;
: text= ( s addr u -- flag ) rot dup >r string-text compare 0= r> dec ;
\ "aé∀𝔸": bytes 0 a, 1-2 é, 3-5 ∀, 6-9 𝔸; 10 bytes, 4 characters.
: mixed ( -- s ) s" aé∀𝔸" str ;

\ ---- The object: tag, size with its 0, capacity, length; no heartbeat.
T{ heartbeats@ mixed dup ptr-tag over string-size 2 pick string-capacity 3 pick string-len
   4 roll string-cstr 10 + c@ 5 roll heartbeats@ - -> tag-string 11 11 4 0 0 }T
T{ mixed dup string-length swap string-utf8-byte-size -> 4 box 10 box }T
T{ s" " str dup string-size swap string-len -> 1 0 }T
T{ s" abc" mk-ascii-string-unchecked s" abc" text= -> true }T
\ Lossy decoding: each invalid sequence one U+FFFD, the continuation bytes after it
\ skipped (an overlong, a lone continuation, a cut sequence at the end, a surrogate), as
\ lean_mk_string_lossy_recover.
T{ s\" a\xc0\x80b" str s\" a\xef\xbf\xbdb" text= -> true }T
T{ s\" \x80\x80x\xe2\x88" str dup string-len swap s\" \xef\xbf\xbdx\xef\xbf\xbd" text= -> 3 true }T
T{ s\" \xed\xa0\x80" str string-len -> 1 }T

\ ---- Push and append: in place when exclusive, copied when shared.
T{ s" ab" str dup string-capacity swap $3b1 string-push dup string-capacity swap
   s" abα" text= -> 3 11 true }T
T{ s" ab" str dup inc dup $1f600 string-push 2dup = swap s" ab😀" text= rot dup rc@ swap
   s" ab" text= -> false true 1 true }T
T{ s" ab" str dup inc $61 string-push string-capacity -> 16 }T   \ mk_capacity(3 + 5)
T{ s" xy" str s" zé" str tuck string-append dup string-len swap s" xyzé" text= rot rc@
   -> 4 true 1 }T
T{ s" xy" str dup inc s" z" str string-append dup string-capacity swap s" xyz" text= -> 8 true }T
\ A long append loop grows the capacity (cap + size + extra) and keeps every byte.
: appends ( n -- s ) s" " str swap 0 ?do s" é" str tuck string-append swap dec loop ;
T{ 1000 appends dup string-len over string-size rot dup 1998 box string-utf8-get swap dec
   -> 1000 2001 $e9 }T
\ A persistent literal is copied by push, never changed or freed.
T{ s" lit" persistent-string dup rc@ swap dup $21 string-push s" lit!" text= swap s" lit" text=
   -> 0 true true }T
\ A literal held by a freed constructor is left alone (review H4, F1).
s" lit" persistent-string constant held-lit
T{ 0 1 0 alloc-ctor dup 0 held-lit ctor-set dec held-lit rc@ held-lit ptr-tag -> 0 249 }T

\ ---- Positions: get, next, prev, at-end, valid-pos at every edge.
: gets ( s -- c0 c1 c2 c3 c10 ) >r r@ 0 box string-utf8-get r@ 1 box string-utf8-get
  r@ 2 box string-utf8-get r@ 3 box string-utf8-get r@ 10 box string-utf8-get r> dec ;
T{ mixed gets -> $61 $e9 65 $2200 65 }T
: both ( x y xt -- r ) >r 2dup r> execute >r dec dec r> ;   \ x and y freed after
T{ mixed 2 box 64 box nat-pow ' string-utf8-get both -> 65 }T   \ an mpz position
T{ mixed dup 3 box string-utf8-get-fast swap 6 box string-utf8-get-fast -> $2200 $1d538 }T
T{ mixed dup 1 box string-utf8-get-opt dup 0 ctor-get unbox swap dec swap 2 box
   string-utf8-get-opt -> $e9 0 box }T
T{ mixed dup 2 box string-utf8-get-bang swap 0 box string-utf8-get-bang -> 65 $61 }T
: nexts ( s -- n1 n3 n4 n10 n11 ) >r r@ 1 box string-utf8-next r@ 3 box string-utf8-next
  r@ 4 box string-utf8-next r@ 10 box string-utf8-next r@ 11 box string-utf8-next r> dec ;
T{ mixed nexts -> 3 box 6 box 5 box 11 box 12 box }T
T{ mixed dup 6 box string-utf8-next-fast swap 0 box string-utf8-next-fast -> 10 box 1 box }T
: prevs ( s -- p0 p1 p6 p10 p12 ) >r r@ 0 box string-utf8-prev r@ 1 box string-utf8-prev
  r@ 6 box string-utf8-prev r@ 10 box string-utf8-prev r@ 12 box string-utf8-prev r> dec ;
T{ mixed prevs -> 0 box 0 box 3 box 6 box 11 box }T
T{ mixed dup 9 box string-utf8-at-end over 10 box string-utf8-at-end rot 99 box
   string-utf8-at-end -> 0 1 1 }T
T{ mixed dup 3 box string-is-valid-pos over 4 box string-is-valid-pos 2 pick 10 box
   string-is-valid-pos 3 pick 11 box string-is-valid-pos 4 roll dec -> 1 0 1 0 }T
T{ mixed dup 3 string-uget-byte-fast swap 3 box string-get-byte-fast -> $e2 $e2 }T

\ ---- Extract: inside characters, past the end, reversed.
: extract ( b e -- s ) >r >r mixed dup r> box r> box string-utf8-extract swap dec ;
T{ 1 6 extract s" é∀" text= 0 2 extract s" a" text= 2 6 extract s" " text= -> true false true }T
T{ 1 7 extract s" é∀𝔸" text= 6 3 extract s" " text= 10 12 extract s" " text= -> true true true }T
T{ 3 99 extract s" ∀𝔸" text= -> true }T
T{ mixed dup 1 box 3 box string-utf8-extract-fast s" é" text= swap 3 box 1 box
   string-utf8-extract-fast s" " text= -> true true }T

\ ---- Set: ASCII in place, a wider character in a new string, out of range unchanged.
T{ s" abc" str dup 1 box $5a string-utf8-set tuck = swap s" aZc" text= -> true true }T
T{ mixed 3 box $62 string-utf8-set dup string-len swap s" aéb𝔸" text= -> 4 true }T
T{ mixed 0 box $1f600 string-utf8-set s" 😀é∀𝔸" text= -> true }T
T{ mixed 2 box $62 string-utf8-set s" aé∀𝔸" text= -> true }T   \ inside é: unchanged
T{ mixed 10 box $62 string-utf8-set s" aé∀𝔸" text= -> true }T
T{ s" ab" str dup inc dup 0 box $78 string-utf8-set 2dup = 0= swap s" xb" text= rot
   s" ab" text= -> true true true }T

\ ---- Order, equality, hashes, memcmp, slices.
: two ( a u b u -- s1 s2 ) 2swap str -rot str ;
: cmp ( s1 s2 -- eq lt ord ) 2dup string-dec-eq >r 2dup string-dec-lt >r 2dup string-compare
  >r dec dec r> r> r> -rot swap ;
T{ s" ab" s" ab" two cmp s" ab" s" abc" two cmp s" b" s" abc" two cmp
   -> 1 0 1 0 1 0 0 0 2 }T
T{ s" é" s" z" two cmp -> 0 0 2 }T                           \ bytes, unsigned: $c3 > $7a
T{ mixed dup dup string-eq over dup string-ne rot dec -> true false }T
T{ s" " str string-hash s" a" str string-hash -> 9877294847684254529 15917291556903334389 }T
: memcmps ( s1 s2 -- f1 f2 )
  2dup 1 box 1 box 3 box string-memcmp >r 2dup 0 box 0 box 1 box string-memcmp >r dec dec r> r> ;
T{ s" abcde" s" xbcdy" two memcmps -> 0 1 }T
: slice ( s b e -- sl ) 2 3 0 alloc-ctor tuck 2 rot box ctor-set tuck 1 rot box ctor-set
  tuck 0 rot ctor-set ;
T{ s" xabcx" str 1 4 slice dup slice-text s" abc" compare swap slice-hash s" abc" 11 murmur64a =
   -> 0 true }T
T{ s" zab" str 1 3 slice s" abc" str 0 3 slice 2dup slice-dec-lt -rot swap slice-dec-lt -> 1 0 }T

\ ---- Lists and byte arrays: String.mk and String.data, toUTF8, fromUTF8, validate.
T{ mixed string-data dup 0 ctor-get unbox over 1 ctor-get 1 ctor-get 1 ctor-get 0 ctor-get
   unbox rot string-mk s" aé∀𝔸" text= -> $61 $1d538 true }T
T{ s" " str string-data 0 box string-mk s" " text= -> 0 box true }T
T{ mixed string-to-utf8 dup sarray-size over 1 byte-array-uget 2 pick string-validate-utf8
   3 roll string-from-utf8-unchecked s" aé∀𝔸" text= -> 10 $c3 1 true }T
T{ 0 box mk-empty-byte-array $ff byte-array-push $41 byte-array-push dup string-validate-utf8
   swap decode-lossy-utf8 s\" \xef\xbf\xbdA" text= -> 0 true }T
\ ---- Numbers: String.ofUSize, Nat.repr, decimal text to Nat.
T{ 0 string-of-usize s" 0" text= -1 string-of-usize s" 18446744073709551615" text= -> true true }T
T{ 2 box 70 box nat-pow nat-repr s" 1180591620717411303424" text= -> true }T
T{ s" 123" str dup string-to-nat swap dec -> 123 box }T
\ ---- Names: hashes as Prelude's Name.hash, equality as lean_name_eq.
: nm ( -- n ) 0 box s" Lean" str name-mk-str s" Meta" str name-mk-str ;
T{ 0 box name-hash nm dup name-hash swap dec -> 1723 nm dup name-hash-ptr swap dec }T
T{ nm nm ' name-eq both -> 1 }T
T{ 0 box 7 box name-mk-num dup ptr-tag swap dec nm dup ptr-tag swap dec -> 2 1 }T
T{ nm 0 box s" Lean" str name-mk-str s" Meto" str name-mk-str ' name-eq both -> 0 }T
T{ nm 0 box name-eq nm dup name-eq -> 0 1 }T
: hash= ( n1 n2 -- flag ) name-hash swap name-hash = ;
: num7s ( -- flag u8 )
  0 box 7 box name-mk-num 0 box 7 box name-mk-num 2dup hash= >r ['] name-eq both r> swap ;
T{ num7s -> true 1 }T
T{ 0 box 7 box name-mk-num 0 box s" 7" str name-mk-str name-eq -> 0 }T
\ Big numeric parts: below 2^64 hashed as themselves, above as 17.
T{ 0 box -1 cell-to-nat name-mk-num name-hash 1723 -1 mix-hash = -> true }T
T{ 0 box 2 box 70 box nat-pow name-mk-num name-hash 1723 17 mix-hash = -> true }T
\ Freeing a name frees its string (worklist), leaving a shared string alive.
T{ s" k" str dup inc 0 box over name-mk-str dec rc@ -> 1 }T
\ ---- Branch coverage round (S1c). Positions beyond 2^64 (values of pinned Lean's String.Pos.Raw.next,
\ prev and isValid on "abc" at 2^64: 2^64+1, 2^64-1, false).
2 box 64 box nat-pow constant pos64
T{ s" abc" str dup pos64 string-utf8-next nat-repr dup string-utf8-byte-size swap dec swap dec
   -> 20 box }T
T{ s" abc" str dup pos64 string-utf8-next swap dec nat-repr s" 18446744073709551617" text= -> true }T
T{ s" abc" str dup pos64 string-utf8-prev swap dec nat-repr s" 18446744073709551615" text= -> true }T
T{ s" abc" str dup pos64 string-is-valid-pos swap dec -> 0 }T
\ Names with equal hashes: a Name.num whose number is a Name.str's string hash; and two numbers above 2^64
\ (hashed as 17); lean_name_eq walks the parts and finds them different.
: hash-str ( -- n ) 0 box s" k" str name-mk-str ;
: hash-num ( -- n ) 0 box s" k" str string-hash cell-to-nat name-mk-num ;
T{ hash-str hash-num hash= hash-str hash-num ' name-eq both -> true 0 }T
T{ 0 box pos64 name-mk-num 0 box pos64 2 box nat-mul name-mk-num hash= -> true }T
T{ 0 box pos64 name-mk-num 0 box pos64 2 box nat-mul name-mk-num ' name-eq both -> 0 }T
\ All pairs of 64 names, each made twice: equal only with itself. (In the trial of machine
\ code a wrong place for the hash gave a wrong answer here and no crash.)
: part-of ( n k -- n' )   \ parts 0..6: a string; 7: the number 7
  dup 7 = if box name-mk-num exit then [char] a + pad c!  pad 1 mk-string name-mk-str ;
: name-of ( i -- n )   \ i below 8: one part, else two
  0 box over 8 / ?dup if part-of then swap 7 and part-of ;
: pair-eq? ( i j -- flag )
  name-of swap name-of 2dup name-eq >r dec dec r> ;
: wrong-pairs ( -- n )
  0 64 0 do 64 0 do i j pair-eq? 1 =  i j = <> if 1+ then loop loop ;
T{ wrong-pairs -> 0 }T
\ Interfaces: the return stack stays balanced.
T{ s" ab" str $63 ' string-push rs-checked s" abc" text= -> true }T
cr .( src/rt/string.fs: all tests passed) cr
bye
