\ Small words that are run both ways, as Forth and as machine code, at each start,
\ before any other word is changed: at least one for each part of prims.fs. A general
\ tool with no Lean knowledge; untrusted. Loaded only where native-host? is true
\ (noted.fs).
\
\   small-words ( -- a-addr ), small-words# ( -- n )  the words, each ( a b c -- n )
\   small-sum ( -- sum )  one number from the results of all on twelve inputs

base @ decimal
require ./prims.fs

lf-native module-open
variable t-cell
defer t-later
1 62 lshift constant t-large
: t-longer ( a b -- n ) 2dup < if swap then drop ;
: t-deep ( n -- n' ) dup 0> if 1- recurse 2 + then ;
: t-leaves ( a b c -- a ) >r >r r@ 1 and if 7 throw then 2r> 2drop ;
: t-stack ( a b c -- n ) 2dup + >r rot swap over - r> * + xor ;
: t-most ( a b c -- n ) t-longer t-longer ;
: t-recursion ( a b c -- n ) 7 and t-deep -rot 2drop ;
: t-sum ( a b c -- n ) 15 and 0 ?do i + swap 1+ swap loop - ;
: t-down ( a b c -- n ) drop 7 and -20 swap do i xor -3 +loop ;
: t-early ( a b c -- n ) 0 do i 5 = if drop i + unloop exit then 1+ loop 5 * + ;
: t-ends ( a b c -- n ) 7 and 1+ t-early ;
: t-locals ( a b c -- n ) {: a b c :} a b and c or  b to a  a c - xor ;
: t-address ( a b c -- n ) {: a W^ b c :} a b +!  c b @ + ;
: t-gives ( a b c -- n ) 1 and ?dup if + else 1+ then xor ;
: t-gives-not ( a b c -- n ) 1 and ?dup 0= if 9 then - xor ;
: t-memory ( a b c -- n ) t-cell ! t-cell +! t-cell @ t-cell c@ + + ;
: t-token ( a b c -- n ) ['] t-longer execute swap ['] negate execute max ;
: t-defers ( a b c -- n ) t-later xor ;
: t-shifts ( a b c -- n ) 63 and lshift swap 2/ 3 rshift umin ;
: t-divides ( a b c -- n ) 1 or / + ;
: t-throws ( a b c -- n ) ['] t-leaves catch if 2drop drop 1 else 2 + then ;
: t-pairs ( a b c -- n ) 2>r 2r@ + r> r> - * + ;
: t-user ( a b c -- n ) base @ + within if 1 else 2 then ;
: t-loops ( a b c -- n ) 3 and 0 ?do 4 0 do i j * + loop loop xor ;
: t-far ( a b c -- n ) + t-large + 1+ < if 3 else 4 then ;
create small-words ' t-stack , ' t-most , ' t-recursion , ' t-sum , ' t-down , ' t-ends ,
  ' t-locals , ' t-address , ' t-gives , ' t-gives-not , ' t-memory , ' t-token ,
  ' t-defers , ' t-shifts , ' t-divides , ' t-throws , ' t-pairs , ' t-user , ' t-loops ,
  ' t-far ,
20 constant small-words#   ' t-longer is t-later
create small-inputs 0 , 1 , -1 , 7 , -20 , 65535 , max-n , 3 , 256 , -5 , 12 , 40 ,
: input ( k i -- x ) + 12 mod cells small-inputs + @ ;
: small-run ( k xt -- n )   \ (a missing or extra item changes the sum too)
  depth {: k xt was :}  k 0 input  k 5 input  k 10 input  xt execute
  depth was - 1000 * + ;
: small-sum ( -- sum )
  0 small-words# 0 do 12 0 do
    16777619 *  i j cells small-words + @ small-run xor loop loop ;
module-close
base !
