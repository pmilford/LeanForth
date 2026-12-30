\ On an engine that the machine code is not made for, the plain gforth of the unit tests
\ and of the coverage check: the generator runs all the same, and its code stays unused.
\ So its refusals and its counts are tested there too; what it makes runs on gforth-fast.
\ Included by rules.fs and both-ways.fs after translate.fs. Not a test by itself.
require ../../support/leads.fs
lf-native order+
: made-unused ( xt -- )   \ then why-threaded answers as after words-translated
  notes-indexed noted-end  ['] all-made with-codes drop
  small-sum drop  given-back  0 0 ways 2! ;   \ (no word leads to it)
create a-body 5 ,   \ how a first cell is changed, and back
a-body 7 changes slab-2push throw
1 0 exchanged-from  a-body @ 7 <> throw
1 0 exchanged-from  a-body @ 5 <> throw  0 changes slab-cut
: translated-or-tried ( xt -- n )
  native-engine? 0= if dup made-unused then words-translated ;
previous
