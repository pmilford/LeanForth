\ Lean's persistent tables as its compiled code lays them out (Lean/Data/PersistentArray
\ .lean, PersistentHashMap.lean): a walk over all of one, no Lean code run.
\
\   lean-array-each ( i*x xt array -- j*x )   xt ( i*x value -- j*x ) on each value of a
\       PersistentArray, in order; both borrowed
\   lean-map-each ( i*x xt map -- j*x )   the same on each value of a PersistentHashMap,
\       in no order that a caller may rely on
\
\   item-given ( i*x xt value -- j*x xt )   xt on one value, and xt again: for a walk that
\       passes some of its values by
\
\ Example:  ['] drop array lean-array-each       \ goes over it and leaves nothing
\
\ Cost: one call of xt a value; the return stack is as deep as the table, 7 nodes at most.
\ Callers: bridge/settled.fs (a file's own constants), text/recorded.fs (info trees).
\ State: none.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ./array.fs

rt-open
lf-rt set-current
: item-given ( i*x xt value -- j*x xt ) over >r swap execute r> ;
lf-rt-private set-current
\ An array's node: nodes (tag 0) or values (tag 1).
: array-node-each ( i*x xt node -- j*x xt ) recursive
  dup 0 ctor-get swap obj-tag if ['] item-given else ['] array-node-each then
  array-each ;
: array-root ( array -- node ) 0 ctor-get ;
: array-tail ( array -- values ) 1 ctor-get ;
\ A map's node: an array of entries (tag 0), each a key and value (tag 0), a node (tag 1)
\ or empty (a scalar); or the keys and the values of one hash (tag 1). A map is
\ its root.
defer map-node-each ( i*x xt node -- j*x xt )
: map-entry-each ( i*x xt entry -- j*x xt )
  dup scalar? if drop exit then
  dup obj-tag if 0 ctor-get map-node-each else 1 ctor-get item-given then ;
:noname ( i*x xt node -- j*x xt )
  dup obj-tag if 1 ctor-get ['] item-given else 0 ctor-get ['] map-entry-each then
  array-each ; is map-node-each
lf-rt set-current
: lean-array-each ( i*x xt array -- j*x )   \ the nodes, then the tail
  dup >r array-root array-node-each  r> array-tail swap array-each ;
: lean-map-each ( i*x xt map -- j*x ) map-node-each drop ;
rt-close
base !   \ the BASE this file was loaded with
