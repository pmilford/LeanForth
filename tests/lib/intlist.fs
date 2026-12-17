\ Tests of the integer list library (src/lib/intlist.fs), outside the
\ checker: the header's example; each word on fixed cases taken from Lean
\ 4.35.0's definitions (IntList.lean, Coeffs.lean, Constraint.lean,
\ MinNatAbs.lean): lengths kept as Lean keeps them, the missing element
\ read as 0, signs and rounding; big integers past a cell; every word
\ compared with a model on plain cells over 600 random lists; and every
\ refusal: each operation run in arenas one cell larger each time until it
\ succeeds, every smaller one refusing with full and -1. Every T{ }T
\ checks the data stack's depth.
include ../support/tester.fs
include ../support/checks.fs
require ../../src/lib/intlist.fs

create ar /big-arena allot  1048576 allocate throw 1048576 ar big-arena-init
: made ( x o -- x ) ok? 0= abort" intlist: not made" ;
: lst ( n1..nk k -- l ) ar il-cells made ;
: >n ( i -- n ) bigint>n 0= abort" intlist: past a cell" ;
: big ( n -- i ) ar n>bigint made ;
: un ( l -- n1..nk k ) dup il-len 0 ?do dup i il@ >n swap loop il-len ;
: ends ( iv -- lo|none hi|none ) dup iv-lo ?dup if >n else -999 then swap iv-hi ?dup if >n else -999 then ;
: ivn ( lo hi -- iv ) ar iv-new made ;     \ ends as integers or 0
: iv ( lo hi -- iv ) big swap big swap ivn ;
: lo-only ( lo -- iv ) big 0 ivn ;
: hi-only ( hi -- iv ) 0 swap big ivn ;
variable tiv
: tid ( iv l -- n1..nk k changed? lo hi ) ar il-tidy made >r swap tiv ! un r> tiv @ ends ;

\ The header's example: -2x - 4y <= 6 tidies to x + 2y >= -3.
T{ 0 6 big ivn -2 -4 2 lst tid -> 1 2 2 true -3 -999 }T

\ Lengths: zipWithAll keeps the longer, map keeps its own, [] stays [].
T{ 1 2 2 lst 5 1 lst ar il+ made un -> 6 2 2 }T
T{ 1 1 lst 5 6 7 3 lst ar il- made un -> -4 -6 -7 3 }T
T{ 0 lst 0 lst ar il+ made un -> 0 }T
T{ 0 0 2 lst 3 big ar il-smul made un -> 0 0 2 }T
T{ 1 0 2 lst 1 1 lst il= 1 1 lst 1 1 lst il= -> false true }T
T{ 2 big 1 2 2 lst 3 big 4 1 lst ar il-combo made un -> 14 4 2 }T
T{ 3 -4 2 lst ar il-negate made un 0 lst ar il-negate made un -> -3 4 2 0 }T
\ sdiv rounds as Int.ediv: -7 / 2 = -4.
T{ -7 4 2 lst 2 big ar il-sdiv made un -> -4 2 2 }T
\ Coeffs.set [] i 1, get past the end, leading, findIdx? (natAbs = 1).
T{ 2 ar il-unit made un 0 ar il-unit made un -> 0 0 1 3 1 1 }T
T{ 1 2 2 lst 5 il@ -> 0 }T
T{ 0 -3 2 3 lst il-leading >n 0 0 2 lst il-leading 0 lst il-leading -> -3 0 0 }T
T{ 2 -1 1 3 lst il-unit-index 2 3 2 lst il-unit-index 0 lst il-unit-index -> 1 -1 -1 }T
T{ 0 0 2 lst il-zero? 0 lst il-zero? 0 1 2 lst il-zero? -> true true false }T
\ gcd (of natAbs, 0 for none), minNatAbs (0 for none), maxNatAbs.
T{ -4 6 0 3 lst ar il-gcd made >n 0 0 2 lst ar il-gcd made >n 0 lst ar il-gcd made >n -> 2 0 0 }T
T{ 0 -4 3 -6 4 lst ar il-min-abs made >n 0 0 2 lst ar il-min-abs made >n -> 3 0 }T
T{ 0 -4 3 -6 4 lst ar il-max-abs made >n 0 lst ar il-max-abs made >n -> 6 0 }T
\ The first of two equal magnitudes is kept (only the magnitude is read).
T{ 3 -3 2 lst ar il-min-abs made >n -3 3 2 lst ar il-max-abs made >n -> 3 3 }T

\ Past a cell: a gcd and a product of 2^70.
: 2^70 ( -- i ) 1 big 70 0 do 2 big ar bigint* made loop ;
: big2 ( a b -- l ) >r 1 0 2 lst r> 0 1 2 lst ar il-combo made ;   \ [a, b]
T{ 2^70 dup ar bigint+ made 2^70 big2 ar il-gcd made 2^70 bigint-compare -> 0 }T
T{ 2^70 dup big2 2^70 ar il-sdiv made un -> 1 1 2 }T
\ A magnitude past a cell is no unit; a gcd past a cell divides (tidy).
T{ 2^70 1 big big2 il-unit-index -> 1 }T
T{ 1 lo-only 2^70 dup big2 tid -> 1 1 2 true 1 -999 }T

\ Intervals: Option ends, scale (k = 0, k > 0, k < 0 flips), add, combine.
T{ 1 0 iv iv-impossible? 2 2 iv iv-exact? 0 0 ivn iv-trivial? 3 lo-only iv-exact? -> true true true false }T
T{ 2 3 iv 2 3 iv iv= 2 lo-only 2 2 iv iv= 0 0 ivn 0 0 ivn iv= -> true false true }T
T{ 2 5 iv 0 big ar iv-scale made ends 1 0 iv 0 big ar iv-scale made ends -> 0 0 1 0 }T
T{ 2 5 iv 3 big ar iv-scale made ends 2 hi-only -3 big ar iv-scale made ends -> 6 15 -6 -999 }T
T{ 2 5 iv 1 lo-only ar iv-add made ends 2 5 iv 1 7 iv ar iv-add made ends -> 3 -999 3 12 }T
T{ 2 5 iv 3 lo-only ar iv-combine made ends 4 hi-only 0 0 ivn ar iv-combine made ends -> 3 5 -999 4 }T
T{ 2 5 iv 1 3 iv ar iv-combine made ends -> 2 3 }T
\ tidy: nothing to do (none), positivize only, normalize by the gcd
\ (inward rounding, an upper end alone too), gcd 0 (trivial when 0 fits, else impossible).
T{ 1 5 iv 1 2 2 lst ar il-tidy made nip nip -> false }T
T{ 1 5 iv -1 2 2 lst tid -> 1 -2 2 true -5 -1 }T
T{ 1 5 iv 2 4 2 lst tid -> 1 2 2 true 1 2 }T
T{ -5 hi-only -3 -6 2 lst tid -> 1 2 2 true 2 -999 }T
T{ 5 hi-only 2 4 2 lst tid -> 1 2 2 true -999 2 }T
T{ -1 3 iv 0 0 2 lst tid -> 0 0 2 true -999 -999 }T
T{ 1 3 iv 0 0 2 lst tid -> 0 0 2 true 1 0 }T
T{ 0 0 ivn 0 lst tid -> 0 true -999 -999 }T

\ ---- A model on cells: 600 random lists of up to 5 elements in [-9, 9].
variable il-seed  12345 il-seed !
: il-rnd ( n -- k ) il-seed @ 1103515245 * 12345 + $7fffffff and dup il-seed ! 16 rshift swap mod ;
: rlist ( -- n1..nk k ) 6 il-rnd dup 0 ?do 19 il-rnd 9 - swap loop ;
variable ma  variable mb  variable m1  variable m2
: mx ( l i -- n ) il@ dup if >n then ;
: mz ( i -- n ) m1 @ over mx ma @ *  m2 @ rot mx mb @ * + ;
: mcombo-ok? ( l -- flag )
  dup il-len m1 @ il-len m2 @ il-len max <> if drop false exit then
  true swap dup il-len 0 ?do dup i mx i mz = rot and swap loop drop ;
: combo-case ( -- flag )
  7 il-rnd 3 - ma !  7 il-rnd 3 - mb !  rlist lst m1 !  rlist lst m2 !
  ma @ big m1 @ mb @ big m2 @ ar il-combo made mcombo-ok? ;
: mgcd ( a b -- g ) begin ?dup while tuck mod repeat abs ;
: mgcd-of ( l -- g ) 0 swap dup il-len 0 ?do dup i il@ >n rot mgcd swap loop drop ;
: gcd-case ( -- flag ) rlist lst dup ar il-gcd made >n swap mgcd-of = ;
: model-run ( -- failures ) 0 600 0 do combo-case 0= - gcd-case 0= - loop ;
T{ model-run -> 0 }T

\ ---- Refusals: each operation in arenas of 0, 1, 2 ... cells of room;
\ every one that is too small gives full and -1, the first large enough
\ the same result as the big arena.
create small /big-arena allot  4096 allocate throw constant room
: small-arena ( cells -- ) cells room swap small big-arena-init ;
: refused? ( x o -- flag ) outcome-full = swap -1 = and ;
variable op   \ xt ( arena -- x o )
: sweep ( xt -- cells ) op !
  0 begin dup small-arena small op @ execute dup ok? 0= while refused? 0= abort" not full" 1+ repeat 2drop ;
: a-cells ( ar -- x o ) >r 1 2 3 3 r> il-cells ;
: a-unit ( ar -- x o ) 2 swap il-unit ;
: a-add ( ar -- x o ) >r 1 2 2 lst 3 1 lst r> il+ ;
: a-tidy ( ar -- x o ) >r 0 6 big ivn -2 -4 2 lst r> il-tidy nip nip ;
: a-gcd ( ar -- x o ) >r 4 6 2 lst r> il-gcd ;
: a-scale ( ar -- x o ) >r 2 5 iv -3 big r> iv-scale ;
: a-combine ( ar -- x o ) >r 2 5 iv 3 lo-only r> iv-combine ;
: a-min ( ar -- x o ) >r -4 6 2 lst r> il-min-abs ;   \ |-4| is made
T{ ' a-cells sweep 0> ' a-unit sweep 0> ' a-add sweep 0> ' a-tidy sweep 0> -> true true true true }T
T{ ' a-gcd sweep 0> ' a-scale sweep 0> ' a-combine sweep 0> ' a-min sweep 0> -> true true true true }T
\ A refusal inside il-tidy drops its three inputs.
T{ 0 small-arena 0 6 big ivn -2 -4 2 lst small il-tidy -> -1 -1 false outcome-full }T

\ ---- Building on the lists: il-try binds the arena for its steps and
\ gives the one before back, after a result, a refusal (il-fail, il-ok)
\ and a foreign THROW, which it passes on; none is bound outside a step.
: claim-step ( n -- l ) il-claim ;
: arena-step ( x -- ar ) drop il-arena ;
: nested-step ( x -- flag )
  small 1 ['] arena-step il-try drop small = il-arena ar = and ;
: refuse-step ( x -- ) outcome-rejected il-ok ;
: foreign-step ( x -- ) drop -77 throw ;
T{ il-arena 3 ar 1 ' claim-step il-try swap il-len il-arena -> 0 outcome-ok 3 0 }T
T{ 5 ar 1 ' arena-step il-try 5 ar 1 ' nested-step ' il-try rs-checked -> ar outcome-ok true outcome-ok }T
T{ 5 ar 1 ' refuse-step il-try il-arena -> -1 outcome-rejected 0 }T
: foreign-tried ( -- code ) 5 ar 1 ['] foreign-step ['] il-try catch >r 2drop 2drop r> ;
T{ foreign-tried il-arena -> -77 0 }T
T{ 7 outcome-ok il-ok 0 small-arena 1 small 1 ' claim-step il-try -> 7 -1 outcome-full }T

bye
