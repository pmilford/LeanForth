\ Unit tests of src/rt/persistent.fs: a walk over Lean's persistent tables, made by hand in
\ the layout that its compiled code gives them. Lean's own tables are walked in every text
\ that elab reads (src/text/recorded.fs).
include ../support/tester.fs
include ../support/checks.fs
require ../../src/rt/persistent.fs
require ../../src/rt/ctor.fs
lf-rt order+

: row ( o1 .. on n -- a )   \ o1 first
  mk-empty-array {: a :}  begin dup while dup roll a swap array-push to a 1- repeat drop a ;
: numbers ( lo hi -- a ) mk-empty-array -rot swap ?do i box array-push loop ;
: leaves ( a -- node ) 1 ctor-1 ;
: nodes ( a -- node ) 0 ctor-1 ;
: parray ( node tail -- array ) 0 2 0 ctor-n ;
\ What the walk gives, in its order, each as a digit; 7 lies below and stays.
: digit ( n x -- n' ) unbox swap 10 * + ;
: walked ( array -- 7 n ) >r 7 0 ['] digit r> lean-array-each ;
T{ mk-empty-array nodes mk-empty-array parray walked -> 7 0 }T
T{ mk-empty-array nodes 1 4 numbers parray walked -> 7 123 }T
\ Nodes two deep, then the tail.
T{ 1 3 numbers leaves 3 5 numbers leaves 2 row nodes  5 6 numbers leaves 1 row nodes  2 row nodes
   6 9 numbers parray walked -> 7 12345678 }T

\ ---- A map: entries of a key and a value, an empty one, a node below, two keys of one hash.
: entry ( value -- entry ) 9 box swap box 0 ctor-2 ;
: below ( node -- entry ) 1 ctor-1 ;
: sum ( n x -- n' ) unbox + ;
: added ( map -- 7 n ) >r 7 0 ['] sum r> lean-map-each ;
T{ mk-empty-array nodes added -> 7 0 }T
T{ 1 entry 2 box 20 entry 3 row nodes added -> 7 21 }T
T{ 1 entry  2 box  400 entry  9 box 9 box 2 row 20 box 3000 box 2 row 1 ctor-2 below  2 row nodes below
   3 row nodes added -> 7 3421 }T
\ Both are borrowed: a walk again gives the same.
T{ 1 3 numbers leaves 1 row nodes 3 4 numbers parray dup walked rot walked -> 7 123 7 123 }T
.( tests/rt/persistent.fs: all tests passed) cr bye
