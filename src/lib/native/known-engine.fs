\ Whether this Gforth is the build that the machine code was made for. A general tool
\ with no Lean knowledge; untrusted. Loaded only where native-host? is true (noted.fs).
\
\   native-engine? ( -- flag )
\ The engine's code of every primitive that prims.fs replaces, and of one for each thing
\ that the replacements rely on (the register of each stack, the user area, a colon
\ word's way in, THROW), up to its first jump, gives one sum; it is among those recorded
\ here, and so is Gforth's version: how a colon word is laid down is Forth of Gforth's
\ own, which the sum does not see. (Of a primitive with two ends, such as ?branch, the
\ second is not compared; the small words of small-words.fs take both.)
\ A new build is added when the tests have passed with it: engine-sum gives the number.
\ (1.0.0 and 1.0.2 have the same sum, and the same files that compile: compared
\ 2026-12-29.)

base @ decimal
require ./prims.fs

lf-native module-open
defer a-deferred
create roles ' a-colon , ' a-deferred , ' lp! , ' rp! , ' sp! , ' fp! , ' up! , ' flit ,
  ' f+ , ' um* , ' fast-throw , ' ;s , ' call ,
13 constant roles#
: jump-rax? ( addr -- flag ) dup c@ 255 =  swap 1+ c@ 224 =  and ;
: bytes-sum ( sum addr -- sum' )
  dup 200 + swap ?do
    i jump-rax? if unloop exit then  16777619 *  i c@ xor loop ;
: code-sum ( sum xt -- sum' ) >code-address bytes-sum ;
: op-sum ( sum a-addr -- sum' )
  @ dup op-replaced @ if op-prim @ code-sum else drop then ;
: engine-sum ( -- sum )
  0  ['] op-sum ops memo-each
  roles# 0 do i cells roles + @ code-sum loop
  dup 32 rshift xor 2147483647 and ;
create engines-known 561263324 ,   \ sums: gforth-fast 1.0.0 and 1.0.2, GCC 13.3
1 constant engines#
: known-version? ( c-addr u -- flag )
  {: a u :}  a u s" 1.0.0" str=  a u s" 1.0.2" str= or ;
: known-build? ( c-addr u sum -- flag )   \ the version, and the sum of its engine
  {: a u sum :}  a u known-version?  sum engines-known engines# cells-has? and ;
lf-lib set-current
: native-engine? ( -- flag ) version-string engine-sum known-build? ;
module-close
base !
