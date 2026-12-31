\ The order in which a number of workers would finish jobs that wait for one another: each
\ job has a cost and the jobs that it needs; a worker that is free takes, of those whose
\ needs are all finished, the one with the longest chain of work above it. A general tool
\ with no Lean knowledge; untrusted.
\
\ Nothing is run here: the order is reckoned from the numbers alone, so it is the same
\ whenever they are. Every job comes after all that it needs. Equal chains, and jobs that
\ finish together, go by their numbers. For whoever runs jobs at once but wants to hear of
\ them in an order that does not hang on which ended first (cli/build.fs).
\
\ Interface (lf-lib):
\   /work-order   the size of an order: a record of the caller's, zero at first
\   work-begin ( n workers order -- outcome )  n jobs, 0 .. n-1, of cost 1 and no needs;
\       invalid for less than one worker or more than 2^20 jobs
\   work-cost! ( u k order -- )  job k takes u, at least 1 and at most 2^22 - 1
\       (what is outside counts as the nearest)
\   work-needs ( j k order -- outcome )  job k waits for j, a lower number, else invalid
\   work-ordered ( order -- outcome )  the order made: once, after all of these
\   work-turn ( i order -- k )  the job whose turn is the i-th, from 0
\   work-free ( order -- )
\
\ Cost: n log n steps, and one more for each need. It needs cells of 64 bits: a key has
\ a job's number and a time in one, and the file refuses to load on another host.
\
\ Example: job 2 needs job 0; job 1 takes long. Two workers.
\   create wo /work-order allot  wo /work-order erase
\   3 2 wo work-begin drop  9 1 wo work-cost!  0 2 wo work-needs drop
\   wo work-ordered drop  0 wo work-turn . 1 wo work-turn . 2 wo work-turn .  wo work-free
\   \ prints: 0 2 1
\
\ State: the caller's record. Helpers are private in lf-lib-private.

base @ decimal
require ./portability.fs
require ./bounds.fs
require ./outcome.fs
require ./slab.fs
require ./sort.fs
require ./pqueue.fs
require ./module.fs

1 cells 8 <> [if] .( src/lib/work-order.fs needs 64-bit cells) cr abort [then]

lf-lib-private module-open
begin-structure /work
  field: wk-cost
  field: wk-chain           \ its cost and the longest way through those that wait for it
  field: wk-waits           \ how many that it needs are not finished
  field: wk-users           \ 1 + the last of its edges, or 0
end-structure
begin-structure /order
  /slab +field wo-works     \ /work each
  /slab +field wo-edges     \ two cells each: a job that waits, 1 + the edge before it
  /pqueue +field wo-ready   \ keys: the longest chain first
  /pqueue +field wo-busy    \ keys: what is finished first
  /slab +field wo-turns     \ the jobs as they are finished
  field: wo-workers
  field: wo-now
  field: wo-outcome         \ the first that was not ok
end-structure
lf-lib set-current
/order constant /work-order
lf-lib-private set-current
20 constant number-bits     \ of a key: its job; above that a time or a chain
1 number-bits lshift 1- constant number-most
1 22 lshift 1- constant cost-most
1 42 lshift constant chain-most     \ (all costs together are below it)

: work ( k order -- a-addr ) wo-works slab-at ;
: works# ( order -- n ) wo-works slab-count ;
: noted ( outcome order -- ) wo-outcome outcome-first! ;
: keyed ( u k -- key ) swap number-bits lshift or ;
: key-job ( key -- k ) number-most and ;
\ xt ( i*x user -- j*x ) on each job that waits for k.
: users-each ( i*x xt k order -- j*x )
  {: xt k order :}  k order work wk-users @ begin ?dup while
    1- order wo-edges slab-at 2@ >r xt execute r> repeat ;

\ ---- The chains, from the last job down: those that wait for one have higher numbers.
: higher ( order most user -- order most' ) 2 pick work wk-chain @ max ;
: chained ( order k -- )
  {: order k :}  order 0 ['] higher k order users-each nip
  k order work {: w :}  w wk-cost @ + w wk-chain ! ;
: all-chained ( order -- ) dup works# begin dup while 1- 2dup chained repeat 2drop ;

\ ---- The jobs done, on paper.
: made-ready ( k order -- )
  {: k order :}  chain-most k order work wk-chain @ - k keyed
  order wo-ready pq-push order noted ;
: ?made-ready ( k order -- )
  2dup work wk-waits @ if 2drop else made-ready then ;
: may-begin? ( order -- flag )
  dup wo-ready pq-count 0<>  over wo-busy pq-count rot wo-workers @ < and ;
: one-begun ( order -- )
  {: order :}  order wo-ready pq-pop key-job {: k :}
  k order work wk-cost @ order wo-now @ + k keyed  order wo-busy pq-push order noted ;
: one-need-less ( order user -- order )
  2dup swap work wk-waits -1 swap +!  over ?made-ready ;
: one-finished ( order -- )
  {: order :}  order wo-busy pq-pop dup number-bits rshift order wo-now !
  key-job dup order wo-turns slab-push order noted
  order ['] one-need-less rot order users-each drop ;
: sound? ( order -- flag ) wo-outcome @ ok? ;
: all-finished ( order -- )
  begin
    begin dup may-begin? while dup one-begun repeat
    dup wo-busy pq-count 0<> over sound? and while dup one-finished repeat drop ;

: queue-new ( pq order -- ) swap ['] sort-signed swap pq-init swap noted ;
: jobs-claimed ( n order -- )
  tuck wo-works slab-zeroed over noted
  dup sound? if dup works# 0 ?do 1 over i swap work wk-cost ! loop then drop ;
: stores-opened ( order -- )
  {: order :}  /work order wo-works slab-open order noted
  2 cells order wo-edges slab-open order noted
  1 cells order wo-turns slab-open order noted
  order wo-ready order queue-new  order wo-busy order queue-new ;
: shape? ( n workers -- flag ) 0> swap 0 number-most 1+ between? and ;
lf-lib set-current
: work-free ( order -- )
  dup wo-works slab-free dup wo-edges slab-free dup wo-turns slab-free
  dup wo-ready pq-free dup wo-busy pq-free  /work-order erase ;
: work-begin ( n workers order -- outcome )
  {: n workers order :}  n workers shape? 0= if outcome-invalid exit then
  order work-free  workers order wo-workers !  order stores-opened
  order sound? if n order jobs-claimed then  order wo-outcome @ ;
: work-cost! ( u k order -- ) work wk-cost swap 1 max cost-most min swap ! ;
: work-needs ( j k order -- outcome )
  {: j k order :}  j k u< k order works# u< and 0= if outcome-invalid exit then
  j order work wk-users {: users :}
  k users @ order wo-edges slab-2push dup ok? 0= if exit then
  order wo-edges slab-count users !  1 k order work wk-waits +! ;
: work-ordered ( order -- outcome )
  {: order :}  order sound? if
    order all-chained  order works# 0 ?do i order ?made-ready loop
    order all-finished then
  order wo-outcome @ ;
: work-turn ( i order -- k ) wo-turns slab-at @ ;
module-close
base !
