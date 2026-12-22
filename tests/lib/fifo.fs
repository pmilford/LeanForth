\ Unit tests of src/lib/fifo.fs, first-in first-out queues of cells, outside the
\ checker, in the classes of docs/development/TEST_COVERAGE_REVIEW.md. Interfaces:
\ the public words and hidden helpers, the header's example, stack effects with the
\ return stack checked. Results and refusals: a queue never made or freed (invalid),
\ a pop of an empty queue (slab-underflow), a cell taken out of turn and one that is
\ not queued. Resources: the heap refusing growth (full, nothing changed), the dead
\ units given back (memory at most twice the cells queued), blocks freed. State:
\ clears; 5,000 random pushes, pops and removals against a model. Loaded under HEX:
\ the module must not depend on BASE. T{ }T checks results and data-stack depth.
include ../support/tester.fs
include ../support/checks.fs
include ../support/heap-watch.fs
hex require ../../src/lib/fifo.fs base @ decimal constant base-after-load

T{ base-after-load -> 16 }T
: blocks ( -- n ) live-blocks @ ;

\ ---- The interface (ADR 0010).
T{ [defined] /fifo [defined] fifo-init [defined] fifo-free [defined] fifo-count
   -> true true true true }T
T{ [defined] fifo-push [defined] fifo-pop [defined] fifo-remove [defined] fifo-clear
   -> true true true true }T
T{ [defined] fifo-cells [defined] fifo-head [defined] fifo-compact [defined] fifo-find
   -> false false false false }T

\ ---- The header's example.
create q /fifo allot   1000 q fifo-init drop
7 q fifo-push drop  3 q fifo-push drop  5 q fifo-push drop
T{ 3 q fifo-remove q fifo-pop q fifo-pop q fifo-count -> true 7 5 0 }T
q fifo-free
T{ blocks q fifo-count -> 0 0 }T

\ ---- Refusals: a queue never made, or freed; a pop of an empty queue; a cell
\ not queued.
create r /fifo allot   r /fifo erase
T{ r fifo-count 5 r fifo-push r fifo-count -> 0 outcome-invalid 0 }T
T{ 10 r fifo-init r ' fifo-pop catch nip -> outcome-ok slab-underflow }T
T{ 4 r fifo-push 9 r fifo-remove r fifo-count r fifo-pop -> outcome-ok false 1 4 }T
r fifo-free
T{ 5 r fifo-push blocks -> outcome-invalid 0 }T

\ ---- Order: first in, first out; duplicates kept; out of turn, the oldest equal.
: pushes ( x1 .. xn n q -- ) swap 0 ?do tuck fifo-push drop loop drop ;
: pops ( n q -- x1 .. xn ) swap 0 ?do dup fifo-pop swap loop drop ;
1000 q fifo-init drop
\ In: 2 3 2 1 (pushes takes the top first); the first 2 taken out of turn.
T{ 1 2 3 2 4 q pushes 2 q fifo-remove q fifo-count -> true 3 }T
T{ 3 q pops q fifo-count -> 3 2 1 0 }T
T{ 1 2 3 3 q pushes q fifo-clear q fifo-count 8 q fifo-push q fifo-pop
   -> 0 outcome-ok 8 }T
T{ 5 q ' fifo-push rs-checked q ' fifo-count rs-checked q ' fifo-pop rs-checked
   -> outcome-ok 1 5 }T
T{ 2 q fifo-push drop 2 q ' fifo-remove rs-checked q fifo-count -> true 0 }T
q fifo-free

\ ---- The limit, the dead units counted: 4 cells, then a pop, refuse a fifth until
\ the dead one is given back by the next pop's compaction.
4 q fifo-init drop
T{ 1 2 3 4 4 q pushes 5 q fifo-push q fifo-count -> outcome-full 4 }T
T{ q fifo-pop 5 q fifo-push q fifo-pop 5 q fifo-push q fifo-count
   -> 4 outcome-full 3 outcome-ok 3 }T
T{ 3 q pops -> 2 1 5 }T
q fifo-free

\ ---- The heap refusing growth: the 17th cell needs a larger block (16 cells
\ first). Full, the queue as it was.
1000 q fifo-init drop
: ups ( n q -- ) swap 0 ?do i over fifo-push drop loop drop ;
T{ 16 q ups q fifo-count blocks -> 16 1 }T
T{ 1 heap-refusals ! 99 q fifo-push q fifo-count q fifo-pop -> outcome-full 16 0 }T
T{ 99 q fifo-push q fifo-count q fifo-pop -> outcome-ok 16 1 }T
q fifo-free
T{ blocks -> 0 }T

\ ---- Memory: a queue that keeps 8 cells through 10,000 pushes and pops holds at
\ most 16 units (the dead ones given back as it goes).
1000000 q fifo-init drop
lf-lib-private order+
: churn ( n -- ) 0 ?do i q fifo-push drop q fifo-pop drop loop ;
T{ 8 q ups 10000 churn q fifo-count q fifo-cells slab-count 17 < -> 8 true }T
\ The same with each oldest cell removed by value (review tr-p3b L3: the head's taken as a pop
\ takes it, in constant time, the dead units given back too).
: churn-remove ( n -- ) 0 ?do i 8 + q fifo-push drop i q fifo-remove drop loop ;
T{ q fifo-clear 8 q ups 10000 churn-remove q fifo-count q fifo-cells slab-count 17 < -> 8 true }T
T{ 10000 q fifo-remove 10001 q fifo-remove q fifo-pop q fifo-count -> true true 10002 5 }T
lf-lib-private order-
q fifo-free

\ ---- 5,000 random pushes, pops and removals against a model: an array of the cells
\ queued, oldest first.
variable test-seed  2463534242 test-seed !
: rand-below ( n -- u )
  test-seed @ dup 13 lshift xor dup 7 rshift xor dup 17 lshift xor dup test-seed !
  1 rshift swap mod ;
create model 6000 cells allot   variable m#
: m-at ( i -- addr ) cells model + ;
: m-push ( x -- ) m# @ m-at ! 1 m# +! ;
: m-cut ( i -- ) dup >r 1+ m-at r@ m-at m# @ r> - 1- cells move -1 m# +! ;
: m-pop ( -- x ) 0 m-at @ 0 m-cut ;
: m-find ( x -- i | -1 )
  m# @ 0 ?do dup i m-at @ = if drop i unloop exit then loop drop -1 ;
: m-remove ( x -- flag ) m-find dup 0< if drop false exit then m-cut true ;
variable bad
: agree ( flag -- ) 0= if 1 bad +! then ;
: one-push ( -- ) 50 rand-below dup m-push q fifo-push ok? agree ;
: one-pop ( -- ) m# @ if m-pop q fifo-pop = agree then ;
: one-remove ( -- ) 50 rand-below dup m-remove swap q fifo-remove = agree ;
\ Three pushes in five steps, so that the queue grows (and compacts) as it goes.
: one-step ( -- ) 5 rand-below dup 3 < if drop one-push exit then 4 < if one-pop exit then
  one-remove ;
\ The oldest cell a test is true of, left where it is; the dead units are not looked at.
: over5? ( x -- flag ) 5 > ;
T{ 100 q fifo-init q ' over5? fifo-first -> outcome-ok 0 }T
T{ 9 q fifo-push 3 q fifo-push 8 q fifo-push 7 q fifo-push 4 q fifo-push q fifo-pop
   q ' over5? fifo-first q fifo-count -> 0 0 0 0 0 9 8 4 }T
T{ 8 q fifo-remove 7 q fifo-remove q ' over5? fifo-first q fifo-count -> true true 0 2 }T
q fifo-free
1000000 q fifo-init drop  0 m# !  0 bad !
: steps ( n -- ) 0 ?do one-step q fifo-count m# @ = agree loop ;
T{ 5000 steps bad @ -> 0 }T
T{ m# @ 0> -> true }T
q fifo-free
T{ blocks -> 0 }T

cr .( src/lib/fifo.fs: all tests passed) cr
bye
