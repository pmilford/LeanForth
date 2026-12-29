\ Whether this Gforth is the build that the machine code was made for. A general tool
\ with no Lean knowledge; untrusted. Loaded only where native-host? is true (noted.fs).
\
\   native-engine? ( -- flag )
\ The engine's code of every primitive that prims.fs replaces, and of one for each thing
\ that the replacements rely on (the register of each stack, the user area, a colon
\ word's way in, THROW), up to its first jump, gives one sum; it is among those recorded
\ here. (Of a primitive with two ends, such as ?branch, the second is not compared; the
\ small words of small-words.fs take both.)
\ A new build is added when the tests have passed with it: engine-sum gives the number.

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
create engines-known 561263324 ,   \ sums: Gforth 1.0.0, gforth-fast, GCC 13.3
1 constant engines#
lf-lib set-current
: native-engine? ( -- flag ) engine-sum engines-known engines# cells-has? ;
module-close
base !
