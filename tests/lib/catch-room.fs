\ CATCH near the end of the return stack (src/lib/portability.fs): at every depth around the
\ end it gives a result or a THROW, and comes back. With Gforth's own CATCH this file never
\ ends: run it under a timeout. Also for a
\ CATCH within words of ours that use it: FINALLY and CONTEXT-CATCH.
include ../support/tester.fs
require ../../src/lib/portability.fs
require ../../src/lib/bounds.fs
require ../../src/lib/context.fs

defer at-the-end ( -- )
: down ( n -- ) dup if 1- recurse else drop at-the-end then ;
: ended ( n -- ior ) ['] down catch dup if nip then ;
\ The first depth that does not fit, found by halves: low fits, high does not.
: first-unfit ( -- n )
  0 s" RETURN-STACK-CELLS" env-cells 2* begin 2dup 1- < while
    2dup + 2/ dup ended if nip else rot drop swap then repeat nip ;
: stack-full? ( ior -- flag ) dup -5 = swap -9 = or ;
\ Every depth from well before the first unfit one to well after it: how many fit, and how
\ many went wrong: another THROW, or one that fits after one that does not.
variable fits   variable wrong
: told ( ior -- )
  ?dup if stack-full? 0= if 1 wrong +! then -1000 fits +! exit then
  fits @ 0< if 1 wrong +! else 1 fits +! then ;
: around ( xt -- fits? wrong )
  is at-the-end  0 fits !  0 wrong !
  first-unfit dup 100 + swap 100 - ?do i ended told loop
  fits @ 1000 mod 80 120 within  wrong @ ;
: plain ( -- ) ['] noop catch drop ;
: freed ( -- ) 0 ['] drop ['] drop finally ;
: in-context ( -- ) ['] noop context-catch throw ;
T{ ' plain around -> true 0 }T
T{ ' freed around -> true 0 }T
T{ ' in-context around -> true 0 }T
\ What a CATCH is for is unchanged.
: raises ( n -- ) throw ;
T{ 7 8 ' raises catch nip -> 7 8 }T
T{ 7 ' negate catch -> -7 0 }T
.( lib/catch-room.fs: all tests passed) cr bye
