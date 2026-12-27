\ First-in first-out queues of cells on a growable heap store (slab.fs). A
\ general tool with no Lean knowledge; untrusted. Written for the Lean
\ runtime's task queues of one thread (src/rt/tasks.fs, part P3b of the
\ translation route), which Lean keeps as a std::deque per priority.
\
\ The method. The cells are the slab's units from the head on: fifo-push
\ appends one (slab-push), fifo-pop takes the head's and moves the head on.
\ The units before the head are dead; when they are at least as many as
\ the live ones, fifo-pop moves the live ones down to unit 0 (one MOVE)
\ and cuts the slab, so each cell is moved at most once per time the queue
\ halves: a push and a pop cost constant time, amortised, and memory is at
\ most twice the cells queued (the slab doubles as it fills, from 16).
\ fifo-remove takes the first unit holding a value out: the head's as
\ fifo-pop takes it (constant time: a caller that removes cells in the order
\ they went in pays no more than pops), another out of the middle
\ (slab-remove, the later ones moved down one): linear in the queue's
\ length, for a caller that takes a cell out of turn now and then.
\
\ Outcomes (lib/outcome.fs): fifo-init and fifo-push have slab-init's and
\ slab-push's outcomes (ok; full when the slab cannot grow or its limit
\ would be passed, the dead units before the head counted, nothing
\ changed; invalid for a queue that is not live). fifo-pop of an empty
\ queue throws slab-underflow (-4132), as slab-pop does: callers test
\ fifo-count first.
\
\ Example: three cells out in the order they went in, one taken out of turn.
\   create q /fifo allot   1000 q fifo-init drop
\   7 q fifo-push drop  3 q fifo-push drop  5 q fifo-push drop
\   3 q fifo-remove .  q fifo-pop .  q fifo-pop .  q fifo-count .
\   q fifo-free                       \ prints: -1 7 5 0
\
\ Interface: /fifo fifo-init fifo-free fifo-count fifo-push fifo-pop
\ fifo-remove fifo-first fifo-clear. State: none of its own; every word takes a queue
\ record made by the caller (in the dictionary or inside a larger record),
\ which owns its heap block until fifo-free. One queue is single-threaded;
\ separate queues are independent. Requires portability.fs, slab.fs, macro.fs,
\ texts.fs and module.fs; helpers are private in lf-lib-private (ADR 0010). Loads in
\ decimal whatever BASE is, then restores it.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ./portability.fs
require ./slab.fs
require ./module.fs

lf-lib-private module-open

lf-lib set-current
begin-structure /fifo
lf-lib-private set-current
  /slab +field fifo-cells       \ the cells, the oldest live one at the head
  field: fifo-head              \ the head's unit; the units before it are dead
end-structure
lf-lib set-current
: fifo-count ( fifo -- n ) dup fifo-cells slab-count swap fifo-head @ - ;
lf-lib-private set-current

\ The live units: the head's address and their count.
: fifo-live ( fifo -- addr n ) dup fifo-head @ over fifo-cells slab-at swap fifo-count ;
\ The live units moved down to unit 0, the dead ones given back.
: fifo-compact ( fifo -- ) dup fifo-live >r over fifo-cells slab-base r@ cells move
  r> over fifo-cells slab-cut 0 swap fifo-head ! ;
\ Whether the dead units are at least as many as the live ones.
: fifo-dead-half? ( fifo -- flag ) dup fifo-head @ 2* swap fifo-cells slab-count < 0= ;
: fifo-at? ( x i fifo -- flag ) fifo-cells slab-at @ = ;
\ The unit of the first live cell equal to x, or -1.
: fifo-find ( x fifo -- i | -1 ) dup fifo-cells slab-count over fifo-head @ ?do
  2dup i swap fifo-at? if 2drop i unloop exit then loop 2drop -1 ;
\ The head's cell, the head moved on; the live cells moved down when half are dead.
: fifo-take ( fifo -- x ) dup fifo-live drop @ swap 1 over fifo-head +!
  dup fifo-dead-half? if fifo-compact else drop then ;

lf-lib set-current
\ An empty queue of at most limit cells (the dead units before the head counted).
: fifo-init ( limit fifo -- outcome )
  0 over fifo-head ! fifo-cells 1 cells -rot slab-init ;
\ Its heap block given back; the queue is empty and must be made again to be used.
: fifo-free ( fifo -- ) 0 over fifo-head ! fifo-cells slab-free ;
\ x after every cell in the queue.
: fifo-push ( x fifo -- outcome ) fifo-cells slab-push ;
\ The oldest cell, taken out.
: fifo-pop ( fifo -- x ) dup fifo-count 0= if slab-underflow throw then fifo-take ;
\ The oldest cell equal to x taken out, the order of the others kept: true; false
\ when no cell is x.
: fifo-remove ( x fifo -- flag ) tuck fifo-find dup 0< if 2drop false exit then
  over fifo-head @ over = if drop fifo-take drop true exit then
  swap fifo-cells slab-remove true ;
\ The oldest cell x, not 0, that the test xt ( x -- flag ) is true of, left in the
\ queue; 0 when it is true of none. Linear in the queue's length.
: fifo-first ( fifo xt -- x | 0 ) {: xt :}
  fifo-live cells bounds ?do i @ xt execute if i @ unloop exit then cell +loop 0 ;
: fifo-clear ( fifo -- ) 0 over fifo-head ! fifo-cells slab-clear ;

module-close
base !   \ the BASE this file was loaded with
