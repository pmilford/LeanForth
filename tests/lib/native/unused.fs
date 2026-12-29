\ On an engine that the machine code is not made for, the plain gforth of the unit tests
\ and of the coverage check: the generator runs all the same, and its code stays unused.
\ So its refusals and its counts are tested there too; what it makes runs on gforth-fast.
\ Included by rules.fs and both-ways.fs after translate.fs. Not a test by itself.
lf-native order+
: made-unused ( xt -- )   \ then why-threaded answers as after words-translated
  notes-indexed noted-end  ['] all-made with-codes drop
  small-sum drop  given-back ;
create a-body 5 ,   create a-change 7 , a-body ,   \ how a first cell is changed, and back
a-change exchanged  a-body @ a-change @ 5 = swap 7 = and 0= throw
a-change exchanged  a-body @ 5 <> throw
: translated-or-tried ( xt -- n )
  native-engine? 0= if dup made-unused then words-translated ;
previous
