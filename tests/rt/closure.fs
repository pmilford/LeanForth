\ Unit tests of src/rt/closure.fs (group 3 of the runtime): closures, exact, partial and over-
\ application through apply-1 .. apply-16 and apply-n, the counts of fixed arguments and of
\ the closure, scalar (erased) functions, and the argument limit.
include ../support/tester.fs
include ../support/checks.fs
require ../../src/rt/closure.fs
require ../../src/rt/ctor.fs
lf-rt order+ lf-rt-private order+

\ Words on boxed numbers: sums, and 10 times the first plus the second, which shows the order.
: +b ( x y -- z ) unbox swap unbox + box ;
: sum3 ( x y z -- s ) +b +b ;
: ordered ( x y -- z ) unbox swap unbox 10 * + box ;
: closure ( xt arity -- c ) 0 alloc-closure ;
\ alloc-closure: its fields, count 1, no heartbeat.
T{ heartbeats@ ' sum3 3 1 alloc-closure dup closure-arity over closure-num-fixed rot
   closure-fun@ heartbeats@ 4 roll - -> 3 1 ' sum3 0 }T
T{ ' sum3 3 2 alloc-closure dup 1 5 box closure-set 1 closure-get unbox -> 5 }T
\ Exact application, without and with fixed arguments, in order.
T{ 4 box ' unbox 1 closure apply-1 -> 4 }T
T{ ' unbox 1 closure apply-unit  0 box apply-unit -> 0 0 box }T   \ on Unit; an erased proof
T{ 1 box 2 box ' ordered 2 closure apply-2 unbox -> 12 }T
T{ ' ordered 2 1 alloc-closure dup 0 1 box closure-set 2 box swap apply-1 unbox -> 12 }T
\ fixed-1 and fixed-2 (mk_closure_N_1, mk_closure_N_2; review tr-p3b R2): the arguments
\ fixed first, in order; count 1.
T{ 1 box ' ordered 2 fixed-1 dup rc@ swap 2 box swap apply-1 unbox -> 1 12 }T
T{ 1 box 2 box ' sum3 3 fixed-2 dup closure-num-fixed swap 4 box swap apply-1 unbox -> 2 7 }T
: ordered3 ( x y z -- w ) unbox rot unbox 100 * rot unbox 10 * + + box ;
T{ 1 box 2 box ' ordered3 3 fixed-2 3 box swap apply-1 unbox -> 123 }T
\ Partial application keeps the order of fixed and new arguments; an exclusive closure's
\ memory is reused.
T{ 1 box ' ordered 2 closure apply-1 2 box swap apply-1 unbox -> 12 }T
T{ 1 box 2 box ' sum3 3 closure apply-2 dup closure-num-fixed swap 3 box swap apply-1 unbox
   -> 2 6 }T
: rs-case5 ( -- i*x ) ['] sum3 3 1 alloc-closure dup 0 1 box closure-set dup >r 2 box swap apply-1 r> = ;
T{ rs-case5 -> false }T
: rs-case4 ( -- i*x ) ['] sum3 3 closure dup >r 1 box swap apply-1 drop ['] sum3 3 closure r> = ;
T{ rs-case4 -> true }T
\ Over-application: a function of one argument returning a closure of two more.
: adder ( x -- c ) >r ['] sum3 3 1 alloc-closure dup 0 r> closure-set ;
T{ 1 box 2 box 3 box ' adder 1 closure apply-3 unbox -> 6 }T
T{ 1 box 2 box 3 box ' adder 1 closure 3 apply-n unbox -> 6 }T
\ A scalar function (an erased proof) consumes the arguments and is the result.
: leaf ( -- o ) 0 0 0 alloc-ctor ;
T{ leaf dup inc dup 7 box apply-1 swap rc@ -> 7 box 1 }T
T{ leaf dup inc dup 2 box 3 box 9 box 3 apply-n swap rc@ -> 9 box 1 }T
\ Counts: a shared closure's fixed argument is counted up and the closure down; an exclusive
\ closure's argument moves.
: second ( a x -- x ) nip ;
: holder ( a -- c ) >r ['] second 2 1 alloc-closure dup 0 r> closure-set ;
: rs-case3 ( -- i*x ) leaf dup inc dup holder dup inc dup >r 5 box swap apply-1 unbox r> rc@ rot rc@ ;
T{ rs-case3 -> 5 1 3 }T
T{ leaf dup inc dup holder 5 box swap apply-1 unbox swap rc@ -> 5 2 }T
\ apply-2 .. apply-16 and apply-n of 20: the sum of 1 .. k after a fixed mark.
-1 box constant mark
: to-mark ( mark x1 .. xk -- s ) 0 begin swap dup mark <> while unbox + repeat drop box ;
: ones ( k -- x1 .. xk ) 0 ?do i 1+ box loop ;
create apply-table ' apply-2 , ' apply-3 , ' apply-4 , ' apply-5 , ' apply-6 , ' apply-7 ,
  ' apply-8 , ' apply-9 , ' apply-10 , ' apply-11 , ' apply-12 , ' apply-13 , ' apply-14 ,
  ' apply-15 , ' apply-16 ,
: marked ( k -- c ) ['] to-mark swap 1+ 1 alloc-closure dup 0 mark closure-set ;
: kth ( k -- sum ) dup >r ones r@ marked r> 2 - cells apply-table + @ execute unbox ;
: all-k? ( -- flag ) true 17 2 do i kth i dup 1+ * 2/ = and loop ;
T{ all-k? -> true }T
T{ 20 ones 20 marked 20 apply-n unbox 20 ones 20 marked 20 apply-m unbox -> 210 210 }T
T{ 20 ones 20 marked 7 apply-n 13 apply-n unbox -> 210 }T
\ Malformed: more than 256 arguments are refused.
: drops ( x1 .. xn n -- ) 0 ?do drop loop ;
: rs-case2 ( -- i*x ) 300 ones 300 marked 300 ['] apply-n catch >r 302 drops r> ;
T{ rs-case2 -> rt-bad-index }T
\ Interfaces: the return stack stays balanced.
T{ 1 box 2 box ' ordered 2 closure ' apply-2 rs-checked unbox -> 12 }T
\ The frame holds 256 arguments: 257 are refused before any is taken.
: boxes ( n -- x1 .. xn ) 0 ?do 0 box loop ;
: drops ( i*x n -- ) 0 ?do drop loop ;
: too-many ( -- code ) 257 boxes ['] sum3 3 closure 257 ['] apply-n catch >r 259 drops r> ;
T{ too-many -> rt-bad-index }T
cr .( src/rt/closure.fs: all tests passed) cr
bye
