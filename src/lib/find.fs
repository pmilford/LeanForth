\ The first or last index of a linear search by a caller's test (review F4 of
\ 2026-11-18 and the author review's R3: the linear finds of a store, slab
\ or table by index). A general tool with no Lean knowledge; untrusted.
\
\ find-index ( x n xt -- k true | false ) runs xt ( x k -- x flag ) for
\ k = 0, 1, ... n-1 and gives the first k for which it answers true (any
\ nonzero flag), after which none runs; else false. x, one value the test
\ reads (a key, a record), is dropped either way; n <= 0 gives false. It
\ is any? of outcome.fs that keeps the place. Cost: one call of xt per
\ index up to the first hit; no memory; the return stack holds two loop
\ frames, so xt may use it but must leave it as it found it.
\
\ find-last-index ( x n xt -- k true | false ) is the same search from
\ k = n-1 down to 0: the last k for which xt answers true (Lean's
\ findRev?, findDeclRevM?), at the same cost from the end.
\
\ count-index ( x n xt -- m ) runs xt ( x k -- x flag ) for every k = 0,
\ 1, ... n-1, in order, and gives how many answered true (any nonzero
\ flag); x is dropped; n <= 0 gives 0 (review tactic-move-c4 B4 and its
\ re-check R1: the counts of a run's or a table's entries that pass a
\ test, which may read one value x: a table, a record, a code). It is
\ find-index's convention, so one test serves both; a test ( k -- flag )
\ that reads no value is given any x, 0 by custom, which stays below k.
\ The same cost as a find that never hits: one call of xt per index, no
\ memory, two loop frames on the return stack.
\
\ find-sorted ( x n xt -- k ) is the search by halves, for a test xt ( x k -- x flag )
\ that answers false up to some index and true from there on (sorted records: whether the
\ k-th is not before x): the first k for which it answers true, n when none does. At most
\ log2 n + 1 calls of xt, in no order; n <= 0 gives 0. For another test k is some index
\ from 0 to n.
\
\ Example: the first negative cell of a table 5 -2 -7 is at index 1; a
\ search of no cells finds none; the last negative cell is at index 2;
\ two of the three cells are negative.
\   create sample 5 , -2 , -7 ,
\   : cell-neg? ( addr k -- addr flag ) cells over + @ 0< ;
\   sample 3 ' cell-neg? find-index . .
\   sample 0 ' cell-neg? find-index .
\   sample 3 ' cell-neg? find-last-index . .
\   sample 3 ' cell-neg? count-index .   \ prints: -1 1 0 -1 2 2
\
\ Interface: find-index, find-last-index, find-sorted, count-index.
\ State: none. Requires module.fs (ADR 0010). Loads in decimal whatever
\ BASE is.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ./portability.fs
require ./module.fs

lf-lib-private module-open
lf-lib set-current
\ The first k < n for which xt ( x k -- x flag ) answers true, x dropped.
\ (The outer loop runs once, with xt as its index, so that j gives xt to
\ the inner loop without a return-stack operation of its own.)
: find-index ( x n xt -- k true | false )
  dup 1+ swap ?do 0 max 0 ?do i j execute if drop i true unloop unloop exit then
  loop loop drop false ;
\ The first k < n from which on xt ( x k -- x flag ) answers true, or n, x dropped.
lf-lib-private set-current
: sorted-step ( x lo hi xt -- x lo' hi' ) {: lo hi xt :}
  lo hi + 1 rshift {: mid :}  mid xt execute if lo mid else mid 1+ hi then ;
lf-lib set-current
: find-sorted ( x n xt -- k )
  {: xt :}  0 max 0 swap begin 2dup < while xt sorted-step repeat drop nip ;
\ The last k < n for which xt ( x k -- x flag ) answers true, x dropped.
: find-last-index ( x n xt -- k true | false )
  over 1 < if 2drop drop false exit then
  dup 1+ swap ?do 1- 0 swap do i j execute if drop i true unloop unloop exit then
  -1 +loop loop drop false ;
\ How many k < n for which xt ( x k -- x flag ) answers true, x dropped
\ (n <= 0: none). x stays below the count; each test is given a copy of x
\ above it.
: count-index ( x n xt -- m )
  dup 1+ swap ?do 0 max 0 swap 0 ?do over i j execute nip 0<> - loop nip loop ;
module-close
base !   \ the BASE this file was loaded with
