\ Unit tests of the runtime's checking variant (src/rt/words.fs, ?ck): loaded with lf-rt-check
\ defined, the same words refuse a freed or forged object, a wrong kind and an index outside the
\ object, by THROW, and freed memory is poisoned and never reused. The inline forms check too.
include ../support/tester.fs
include ../support/checks.fs
: lf-rt-check ( -- ) ;
require ../../src/rt/ctor.fs
require ../../src/rt/closure.fs
lf-rt-private order+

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
T{ 0 1 0 alloc-ctor dup 0 leaf dup >r ctor-set dec r> ' dec refused -> rt-dead-object }T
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
cr .( the checking variant: all tests passed) cr
bye
