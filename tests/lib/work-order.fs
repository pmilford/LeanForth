\ Unit tests of src/lib/work-order.fs: the order in which workers would finish jobs that
\ wait for one another. Results: chains before breadth, workers that wait, ties by number,
\ every job after its needs, also in 300 random sets held against a plain model. Refusals:
\ a need that is not a lower number, no worker, too many jobs. Resources: no memory at each
\ step in turn (full, nothing left behind), blocks freed. State: two records, one used
\ again. Loaded under HEX: the module must not depend on BASE.
include ../support/tester.fs
include ../support/checks.fs
include ../support/heap-watch.fs
hex require ../../src/lib/work-order.fs base @ decimal constant base-after-load
T{ base-after-load -> 16 }T
T{ [defined] /work-order [defined] work-begin [defined] work-cost! [defined] work-needs
   [defined] work-ordered [defined] work-turn [defined] work-free -> true true true true true true true }T
T{ [defined] one-finished [defined] /work [defined] keyed -> false false false }T
: blocks ( -- n ) live-blocks @ ;
create wo /work-order allot  wo /work-order erase
create wo2 /work-order allot  wo2 /work-order erase
: turns ( n -- k1 .. kn ) 0 ?do i wo work-turn loop ;
: wants ( j k -- ) wo work-needs ok? 0= abort" wants" ;
: ordered ( n -- k1 .. kn outcome ) wo work-ordered {: n o :} n turns o ;

\ ---- The header's example; no job, one job.
T{ 3 2 wo work-begin  9 1 wo work-cost!  0 2 wants  3 ordered -> outcome-ok 0 2 1 outcome-ok }T
T{ 0 1 wo work-begin 0 ordered  1 1 wo work-begin 1 ordered -> outcome-ok outcome-ok outcome-ok 0 outcome-ok }T
\ One worker: the longest chain first, whatever the numbers. 0, 1 alone; 2 <- 3 <- 4.
T{ 5 1 wo work-begin  2 3 wants 3 4 wants  5 ordered -> outcome-ok 2 3 0 1 4 outcome-ok }T
\ A chain is as long as its costs: 0 alone, cost 5, goes before 1 <- 2 of cost 1 each.
T{ 3 1 wo work-begin  5 0 wo work-cost!  1 2 wants  3 ordered -> outcome-ok 0 1 2 outcome-ok }T
\ What needs two waits for the later; a need said twice is met once for each time.
T{ 4 2 wo work-begin  7 1 wo work-cost!  0 2 wants 1 2 wants 1 2 wants  4 ordered -> outcome-ok 0 3 1 2 outcome-ok }T
\ Equal ones and those that finish together: by their numbers.
T{ 4 4 wo work-begin 4 ordered  4 1 wo work-begin 4 ordered -> outcome-ok 0 1 2 3 outcome-ok outcome-ok 0 1 2 3 outcome-ok }T
\ Costs outside the bounds count as the nearest.
T{ 3 3 wo work-begin  0 2 wo work-cost!  -1 1 wo work-cost!  max-n 0 wo work-cost!  3 ordered
   -> outcome-ok 1 2 0 outcome-ok }T

\ ---- Refused.
T{ 1 0 wo work-begin  -1 1 wo work-begin  1 20 lshift 1+ 1 wo work-begin
   -> outcome-invalid outcome-invalid outcome-invalid }T
T{ 3 1 wo work-begin  1 1 wo work-needs  2 1 wo work-needs  -1 1 wo work-needs  0 3 wo work-needs
   -> outcome-ok outcome-invalid outcome-invalid outcome-invalid outcome-invalid }T
T{ 3 ordered -> 0 1 2 outcome-ok }T   \ (nothing of these was taken)

\ ---- Against a model: random jobs; the plain way asks every job at each moment.
variable seed  1766 seed !
: random ( n -- u ) seed @ 1103515245 * 12345 + 2147483647 and dup seed ! 8 rshift swap mod ;
40 constant jobs-most
create costs jobs-most cells allot   create chains jobs-most cells allot
create ends jobs-most cells allot    create begun jobs-most cells allot
create need? jobs-most dup * allot   variable jobs   variable workers
: need-at ( j k -- c-addr ) jobs-most * + need? + ;
: chain-made ( k -- )
  0 jobs @ 0 ?do over i need-at c@ if i cells chains + @ max then loop
  over cells costs + @ + swap cells chains + ! ;
: free-at? ( k t -- flag )   \ all that k needs has ended by t
  {: k t :}  true jobs @ 0 ?do
    i k need-at c@ if i cells begun + @ 0<> i cells ends + @ t > 0= and and then loop ;
: best ( t -- k | -1 )   \ of those that may begin at t
  {: t :}  -1 jobs @ 0 ?do i cells begun + @ 0= if i t free-at? if
    dup 0< if drop i else dup cells chains + @ i cells chains + @ < if drop i then then then then loop ;
: busy# ( t -- n ) {: t :} 0 jobs @ 0 ?do i cells begun + @ 0<> i cells ends + @ t > and - loop ;
: begun-at ( k t -- ) over cells costs + @ + over cells ends + !  cells begun + on ;
: next-end ( t -- t' ) {: t :}  max-n jobs @ 0 ?do
    i cells begun + @ if i cells ends + @ dup t > if min else drop then then loop ;
: model ( -- )
  begun jobs-most cells erase  0 begin dup max-n <> while
    begin dup busy# workers @ < if dup best else -1 then dup 0< 0= while over begun-at repeat drop
    next-end repeat drop ;
: random-jobs ( -- )
  need? jobs-most dup * erase  jobs-most random 1+ jobs !  5 random 1+ workers !
  jobs @ workers @ wo work-begin throw
  jobs @ 0 ?do  9 random 1+ dup i cells costs + ! i wo work-cost!
    i 0 ?do 6 random 0= if 1 i j need-at c!  i j wants then loop loop
  0 jobs @ 1- do i chain-made -1 +loop ;
\ (One end after the other, and equal ends as the model has them in some order.)
: same-order? ( -- flag )
  true jobs @ 1 ?do
    i 1- wo work-turn cells ends + @  i wo work-turn cells ends + @  > 0= and loop ;
: all-there? ( -- flag )
  begun jobs-most cells erase  jobs @ 0 ?do i wo work-turn cells begun + on loop
  true jobs @ 0 ?do i cells begun + @ 0<> and loop ;
\ (Where two jobs end together the model begins what follows by the better of all, the
\ module by what the first has set free; so costs are made distinct in the last digits.)
: fitting? ( -- flag )
  random-jobs  jobs @ 0 ?do
    i cells costs + dup @ 100000 * 1000 random + i 1000 * + dup rot ! i wo work-cost! loop
  0 jobs @ 1- do i chain-made -1 +loop
  model  wo work-ordered ok?  same-order? and all-there? and ;
: misfits ( n -- n' ) 0 swap 0 ?do fitting? 0= - loop ;
T{ 300 misfits -> 0 }T

\ ---- No memory at each of its requests in turn: said, and nothing stays.
wo work-free  wo2 work-free
: whole ( -- outcome )
  40 2 wo work-begin dup ok? 0= if exit then drop
  39 0 ?do i i 1+ wo work-needs dup ok? 0= if unloop exit then drop loop  wo work-ordered ;
\ (Each request refused in turn, until a run makes fewer.)
: refused-at ( n -- outcome refused? ) heap-refusals ! whole heap-refusals @ 0=  0 heap-refusals ! ;
: sweep ( -- n ok# )   \ how many runs were refused something, and how many of these said ok
  0 0 begin over 1+ refused-at while ok? - swap 1+ swap repeat drop ;
T{ blocks sweep 0= swap 5 > wo work-free blocks 3 roll - -> true true 0 }T
\ ---- Two records are apart; free twice; used again.
T{ 2 1 wo work-begin 2 1 wo2 work-begin  0 1 wo2 work-needs  9 1 wo work-cost!
   wo work-ordered wo2 work-ordered  0 wo work-turn 0 wo2 work-turn -> 0 0 0 0 0 1 0 }T
T{ blocks wo work-free wo work-free wo2 work-free blocks > wo work-ordered -> true 0 }T
cr .( src/lib/work-order.fs: all tests passed) cr bye
