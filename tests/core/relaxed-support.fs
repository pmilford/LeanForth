\ What the unit tests of the relaxed check share (check-mutual.fs, unsafe-block.fs): the checker
\ loaded, a file opened and its declarations checked one by one, and claims that no check of
\ LeanForth makes, for the publisher by itself. Test-only.
include ../support/heap-watch.fs
include ../support/tester.fs
require ../../src/load/checker.fs
require ../../src/import/checker-input.fs
require ../../src/cli/tally.fs
decimal

20000000 constant fuel
create cs /stage allot  cs /stage erase
create cf /feed allot
variable env
2variable path
create path-buf 128 allot
: file! ( c-addr u -- ) path-buf swap 2dup path 2! move ;
: must ( flag -- ) 0= abort" check-mutual: refused" ;
: must-ok ( outcome -- ) ok? must ;
: loaded ( -- outcome ) 12 cs stage-init ok? must path 2@ cs stage-load-unchecked ;
: fed ( -- outcome ) loaded dup ok? if drop cs cf lf-feed then ;
: unread ( -- ) lf-name-detach cs stage-free ;
: env-made ( -- ) 64 lf-env-new ok? must dup env ! lf-env-use ok? must ;
: opened ( c-addr u -- ) file! fed ok? must fuel lf-check-budget env-made ;
: closed ( -- ) env @ lf-env-free ok? must unread ;
: slot ( d -- slot ) lf-env lf-env-slot ;
: class ( d -- class ) slot lf-slot-relaxed @ ;
\ Check declaration d with xt; the slot's outcome and class.
: by ( xt d -- outcome class ) tuck lf-env-step 2drop dup slot lf-slot-outcome@ swap class ;
: checked ( d -- outcome class ) ['] lf-check-declaration swap by ;
: check-to ( d -- )   \ every opened slot below d
  0 ?do i lf-env-done? 0= if i checked 2drop then loop ;
: all-checked ( -- ) lf-input-count check-to ;
: claim ( -- ) outcome-ok lf-env-finish ;
: part ( -- code part ) lf-diag@ nip rot drop swap ;
\ The snapshot's writer on a file with everything checked.
create snap /snap allot
: not-saved ( c-addr u -- outcome )
  opened all-checked cs stage-seal drop
  snap snap-begin ok? must s" /nonexistent/never-written" fuel cs snap snap-save
  snap snap-free closed ;
