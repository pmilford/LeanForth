\ On an engine that the machine code is not made for, the plain gforth of the unit tests and
\ of the coverage check: every function and its stub are made as machine code all the same,
\ and that code stays unused, since the record is put back and emit.fs makes the word that
\ runs. So the generator's refusals and its ways are tested there too. Included after
\ compile.fs. Not a test by itself.
\   lean-functions-tried ( -- )  as lean-functions-native, and there as said above
native-host? [if]
lf-il order+ lf-il-private order+ lf-native order+ lf-il-native order+
create record-before /lean-info allot
: record-kept ( info -- ) record-before /lean-info move ;
: record-back ( info -- ) record-before swap /lean-info move ;
: stub-tried ( info -- )   \ and one of its entry's word
  0 over info-xt !  dup native-stub  dup info-xt @ native-entry? if
    dup info-xt @ ['] noop over native-stub-set drop then  record-back ;
: function-tried ( em decl -- )
  over em-info @ dup record-kept {: em decl info :}
  0 info info-xt !  em decl native-or-threaded  info record-back ;
: tried-then-threaded ( em decl -- )
  2dup function-tried  over em-info @ stub-tried  compile-threaded ;
: lean-functions-tried ( -- )
  native-engine? if lean-functions-native exit then
  machine-code-chosen
  ['] tried-then-threaded is compile-decl  ['] deferred-stub is function-stub ;
order- order- order- order-
[else]
: lean-functions-tried ( -- ) ;
[then]
