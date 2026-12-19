\ Unit tests of the runtime's checking variant (src/rt/words.fs, ?ck): loaded with lf-rt-check
\ defined, the same words refuse a freed or forged object, a wrong kind and an index outside the
\ object, by THROW, and freed memory is poisoned and never reused. The inline forms check too.
include ../support/tester.fs
include ../support/checks.fs
: lf-rt-check ( -- ) ;
require ../../src/rt/ctor.fs
require ../../src/rt/closure.fs
require ../../src/rt/nat.fs
require ../../src/rt/string.fs
lf-rt order+ lf-rt-private order+

: refused ( i*x xt -- code ) catch >r depth 0 ?do drop loop r> ;
: leaf ( -- o ) 0 0 0 alloc-ctor ;
T{ rt-checking -> true }T
\ Group 1: sizes, freed objects, counts.
T{ 0 0 0 ' alloc-small refused -> rt-bad-size }T
T{ leaf dup dec ' dec refused -> rt-dead-object }T
T{ leaf dup dec ptr-tag -> tag-reserved }T
T{ leaf dup dec leaf = -> false }T
T{ leaf dup dec ' inc refused -> rt-dead-object }T
T{ leaf dup @ 1 31 lshift or over ! ' inc refused -> rt-bad-count }T
: rs-case1 ( -- i*x ) 0 1 0 alloc-ctor dup 0 leaf dup >r ctor-set dec r> ['] dec refused ;
T{ rs-case1 -> rt-dead-object }T
\ Group 2: kinds and fields.
T{ leaf 0 ' ctor-get refused -> rt-bad-index }T
T{ 0 2 0 alloc-ctor 2 ' ctor-get refused -> rt-bad-index }T
T{ 0 2 0 alloc-ctor -1 ' ctor-get refused -> rt-bad-index }T
T{ tag-closure 0 /closure alloc-object 0 ' ctor-get refused -> rt-bad-tag }T
T{ 0 1 4 alloc-ctor 16 ' ctor-get-uint32 refused -> rt-bad-index }T
T{ 0 1 4 alloc-ctor 13 7 ' ctor-set-uint32 refused -> rt-bad-index }T
T{ 0 1 4 alloc-ctor dup 8 7 ctor-set-uint32 8 ctor-get-uint32 -> 7 }T
T{ leaf dup 3 ' ctor-set-tag catch swap ptr-tag -> 0 3 }T
T{ tag-closure 0 /closure alloc-object 3 ' ctor-set-tag refused -> rt-bad-tag }T
\ Group 3: only a scalar or a closure is applied.
T{ 1 box leaf ' apply-1 refused -> rt-bad-tag }T
T{ 1 box 2 box leaf ' apply-2 refused -> rt-bad-tag }T
T{ 1 box ' 1+ 1 0 alloc-closure dup dec ' apply-1 refused -> rt-dead-object }T
\ The inline forms check as their references do.
: inline-get ( o i -- x ) [ lf-rt-inline order+ ] ctor-get [ order- ] ;
T{ 0 1 0 alloc-ctor dup 0 5 box ctor-set 0 inline-get -> 5 box }T
T{ leaf 0 ' inline-get refused -> rt-bad-index }T
\ Numbers (nat.fs): a big path refuses an object that is not an mpz, and a freed mpz.
T{ leaf 1 box ' nat-big-add refused -> rt-bad-tag }T
T{ 1 box leaf ' int-big-mul refused -> rt-bad-tag }T
T{ s" 18446744073709551616" cstr-to-nat dup dec 1 box ' nat-big-compare refused -> rt-dead-object }T
T{ 3 box 1 box nat-big-sub -> 2 box }T
\ Every write checks its room (review M1): an element, bytes, a character, a byte array's.
: one-of-one ( -- a ) 1 box mk-empty-array-with-capacity 1 box swap append ;
T{ one-of-one array-size -> 1 }T
T{ 2 box one-of-one ' append refused -> rt-no-room }T
T{ s" ab" mk-string string-capacity -> 3 }T
T{ s" c" s" ab" mk-string ' put-bytes refused -> rt-no-room }T
T{ char c s" ab" mk-string ' put-char refused -> rt-no-room }T
T{ s" ab" mk-string char c string-push s" de" mk-string string-append string-len -> 5 }T
T{ 0 box mk-empty-byte-array ' ck-sroom refused -> rt-no-room }T
T{ 0 box mk-empty-byte-array 7 byte-array-push 8 byte-array-push sarray-size -> 2 }T
\ A child owned only by its dying parent dies with it (poisoned here); a shared one lives.
T{ leaf 0 1 0 alloc-ctor 2dup 0 rot ctor-set dec ptr-tag -> 255 }T
T{ leaf dup inc 0 1 0 alloc-ctor 2dup 0 rot ctor-set dec rc@ -> 1 }T
cr .( the checking variant: all tests passed) cr
bye
