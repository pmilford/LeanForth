\ On an engine that the machine code is not made for, the plain gforth of the unit tests and
\ of the coverage check: every function and its stub are made as machine code all the same,
\ and that code stays unused, since the record is put back and emit.fs makes the word that
\ runs. So the generator's refusals and its ways are tested there too. Included after
\ compile.fs. Not a test by itself.
\   lean-functions-tried ( -- )  as lean-functions-native, and there as said above
native-host? [if]
lf-il order+ lf-il-private order+ lf-native order+ lf-il-native order+
\ (One function made may make a constant that it reads: so each has its own copy.)
: record-kept ( info -- copy ) /lean-info allocate throw  tuck /lean-info move ;
: record-back ( copy info -- ) over swap /lean-info move  free throw ;
: stub-tried ( info -- )   \ and one of its entry's word
  dup record-kept {: info copy :}
  0 info info-xt !  info native-stub  info info-xt @ native-entry? if
    info info-xt @ ['] noop over native-stub-set drop then  copy info record-back ;
: function-tried ( em decl -- )   \ (the body is counted when emit.fs makes it)
  over em-info @ dup record-kept {: em decl info copy :}
  0 info info-xt !  em decl ['] native-made catch dup if
    nip nip made-otherwise else drop  -1 em em-bodies +! then  copy info record-back ;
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
