\ Words of the runtime whose machine code stands in place of a call: the arithmetic and
\ comparisons of fixed-size numbers, and those of Nat while both numbers are small.
\ Untrusted; loaded where native-host? is true.
\
\ A table gives for the runtime's word ours, ( x -- ): it takes the gathered arguments
\ (calls.fs) by their number and leaves the result to variable x. stands-for ( xt "names"
\ -- ) enters the rest of its line. The runtime's word stays the definition (src/rt), and
\ tests/il/native compares. A Nat beyond 62 bits goes to that word by a routine that keeps
\ the registers. Which words are worth it was counted: these save 3 % of a whole run,
\ thirty more of arrays, strings and names 1 % together.
\
\ State: the table, filled while loading.

base @ decimal
require ../../rt/fixed.fs
require ../../rt/externs.fs
require ./values.fs

lf-il order+  lf-il-private order+  lf-native order+  lf-il-native module-open
create places-of /memo allot   1 1 places-of memo-init ok-or-full
: stands-for ( xt "name1 .. namen" -- )
  begin parse-name dup while
    lf-rt find-name-in name>interpret over swap 0 places-of memo! ok-or-full
  repeat 2drop drop ;
:noname ( xt -- xt' | 0 ) 0 places-of memo-or-0 ; is maker-of

\ ---- Fixed-size numbers.
: argument ( i -- reg ) nth-arg if number-in else use then ;
: small-number? ( i -- n true | false )
  nth-arg if dup n32? dup 0= if nip then else drop false then ;
\ op ( src dst -- ) and op# ( n dst -- ) lay down the instruction.
: combined ( x op op# -- )
  0 argument fresh-reg {: x op op# a to :}
  1 small-number? if a to mov,  to op# execute else
    1 argument  a to mov,  to op execute then  x to now-in ;
: times#, ( n dst -- ) tuck imul#, ;
: sum ( x -- ) ['] add, ['] add#, combined ;
: difference ( x -- ) ['] sub, ['] sub#, combined ;
: product ( x -- ) ['] imul, ['] times#, combined ;
: both-bits ( x -- ) ['] and, ['] and#, combined ;
: either-bits ( x -- ) ['] or, ['] or#, combined ;
: other-bits ( x -- ) ['] xor, ['] xor#, combined ;
: compared ( x cc -- )
  0 argument fresh-reg {: x cc a to :}
  1 small-number? if a cmp#, else 1 argument a cmp, then
  cc to bool,  x to now-in ;
: equal ( x -- ) cc-= compared ;
: less ( x -- ) cc-u< compared ;
: not-more ( x -- ) cc-u<= compared ;
\ The count is taken modulo 64, by the processor as by the runtime.
: count-in-cl, ( src dst op -- ) {: src dst op :} src rcx mov,  dst op execute ;
: left ( x -- ) [: ['] shl-cl, count-in-cl, ;] [: swap 63 and swap shl#, ;] combined ;
: right ( x -- ) [: ['] shr-cl, count-in-cl, ;] [: swap 63 and swap shr#, ;] combined ;
: one-to-one ( x op -- )   \ op ( from to -- )
  0 argument fresh-reg {: x op from to :}  from to op execute  x to now-in ;
: same-number ( x -- ) ['] mov, one-to-one ;
: low-half ( x -- ) ['] low32, one-to-one ;
: as-small-nat ( x -- ) ['] boxed, one-to-one ;

\ ---- Nat: fast ( a b to -- at | 0 ) computes from two boxes, at: a jump taken when the
\ result is no box. The slow way is the runtime's word.
: large ( xt n -- addr ) 1 routine ;
lf-rt order+
' nat-add 2 large constant large-add     ' nat-sub 2 large constant large-sub
' nat-dec-eq 2 large constant large-eq   ' nat-dec-lt 2 large constant large-lt
' nat-dec-le 2 large constant large-le   ' usize-of-nat 1 large constant large-of
' usize-to-nat 1 large constant large-to
order-
: both-boxes, ( a b -- at )   \ a jump taken when one is not
  rax mov,  rax and,  rax bit0-tested,  cc-= jump-if-later, ;
: slowly, ( at at' a b to addr -- )   \ at': another jump to here, or 0
  {: a b to addr :}  jump-later, {: at at' over :}
  at lands  at' ?dup if lands then
  a rax mov,  b rdx mov,  addr call,  rax to mov,  over lands ;
: of-boxes ( x fast addr -- )
  0 argument 1 argument fresh-reg {: x fast addr a b to :}
  a b both-boxes,  a b to fast execute  a b to addr slowly,  x to now-in ;
: boxes-added, ( a b to -- at )
  >r -1 swap r@ lea,  r> add,  cc-u< jump-if-later, ;
: boxes-subtracted, ( a b to -- 0 )
  {: a b to :}  a to mov,  b to sub,  cc-u>= jump-if-soon,  0 to lit,  lands-soon
  1 to or#,  0 ;
: boxes-compared, ( a b to cc -- 0 ) >r >r swap cmp,  r> r> swap bool,  0 ;
: nat-sum ( x -- ) ['] boxes-added, large-add of-boxes ;
: nat-difference ( x -- ) ['] boxes-subtracted, large-sub of-boxes ;
: nat-equal ( x -- ) [: cc-= boxes-compared, ;] large-eq of-boxes ;
: nat-less ( x -- ) [: cc-u< boxes-compared, ;] large-lt of-boxes ;
: nat-not-more ( x -- ) [: cc-u<= boxes-compared, ;] large-le of-boxes ;
: from-nat ( x -- )
  0 argument fresh-reg {: x a to :}  a bit0-tested,  cc-= jump-if-later,
  a to mov,  1 to shr#,  0 a a to large-of slowly,  x to now-in ;
: to-nat ( x -- )
  0 argument fresh-reg {: x a to :}  a tested  cc-0< jump-if-later,
  a to boxed,  0 a a to large-to slowly,  x to now-in ;

\ ---- The table.
' sum stands-for uint64-add usize-add
' difference stands-for uint64-sub usize-sub
' product stands-for uint64-mul usize-mul
' both-bits stands-for uint64-land usize-land uint32-land uint8-land strict-and
' either-bits stands-for uint64-lor usize-lor uint32-lor uint8-lor strict-or
' other-bits stands-for uint64-xor usize-xor uint32-xor uint8-xor
' equal stands-for uint64-dec-eq usize-dec-eq uint32-dec-eq uint8-dec-eq
' less stands-for uint64-dec-lt usize-dec-lt uint32-dec-lt uint8-dec-lt
' not-more stands-for uint64-dec-le usize-dec-le uint32-dec-le uint8-dec-le
' left stands-for uint64-shift-left usize-shift-left
' right stands-for uint64-shift-right usize-shift-right
' same-number stands-for uint64-to-usize usize-to-uint64 uint32-to-uint64 uint32-to-usize
' same-number stands-for uint8-to-uint64 uint8-to-uint32 bool-to-uint64 ptr-addr
' low-half stands-for uint64-to-uint32
' as-small-nat stands-for uint32-to-nat uint8-to-nat
' to-nat stands-for usize-to-nat uint64-to-nat
' from-nat stands-for usize-of-nat uint64-of-nat
' nat-sum stands-for nat-add
' nat-difference stands-for nat-sub
' nat-equal stands-for nat-dec-eq
' nat-less stands-for nat-dec-lt
' nat-not-more stands-for nat-dec-le
module-close order- order- order-
base !
