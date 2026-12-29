\ Unit tests of src/bridge/term-sum.fs: which terms have the same sum and which another one,
\ for each kind of node, name and level; one sum against its message, written out here;
\ the size; terms that are refused; every object, and each allocation refused in turn.
include ../support/heap-watch.fs
include support.fs
include leaks.fs
require ../../src/lib/sha256.fs
require ../../src/bridge/term-sum.fs
create one sha-digest-bytes allot   create two sha-digest-bytes allot
: sum-of ( e addr -- )   \ e taken
  {: e at :}  e term-sum throw  term-digest at sha-digest-bytes move  e dec ;
: same? ( e1 e2 -- flag )
  two sum-of one sum-of  one sha-digest-bytes two sha-digest-bytes compare 0= ;
: size-of ( e -- n ) dup term-sum throw dec term-size ;
: c-T ( -- e ) s" T" cst ;   : c-a ( -- e ) s" a" cst ;

create hexed 64 chars allot
: is-hex ( e c-addr u -- flag )
  2>r one sum-of  one hexed sha256-hex  hexed 64 2r> compare 0= ;
: c-l ( l -- e ) >r s" C" r> cst-u ;   : pu ( -- l ) s" u" param ;   : pv ( -- l ) s" v" param ;
: s-proj ( c-addr u k e -- e' ) 2>r nm 2r> swap box swap expr-mk-proj ;
: named ( c-addr u info -- e )   \ fun with a binder of that name and kind
  >r nm c-T 0 bv r> expr-mk-lambda ;
: a-let ( type value nondep -- e ) {: t v d :}  s" y" nm t v 0 bv d expr-mk-let ;

\ ---- First, with nothing made yet: each allocation refused in turn. No memory is an
\ outcome or a THROW, and what comes after it is right.
c-T c-a app constant first-e
create first-sum sha-digest-bytes allot
: tried-sum ( -- outcome ) first-e ['] term-sum catch if drop outcome-full then ;
\ Term-sum with its k-th allocation refused; true while there was such a one.
: short-sum ( k -- refused? )
  heap-refusals !  tried-sum heap-refusals @ 0 heap-refusals !
  if ok? 0= abort" the last one failed" false else outcome-full <> abort" not told" true then ;
: short-sums ( -- n ) 1 begin dup short-sum while 1+ repeat ;
T{ short-sums 5 > -> true }T

\ ---- The same term made twice, each kind of node.
T{ c-T c-T same? 3 bv 3 bv same? zero sort zero sort same? -> true true true }T
T{ c-T c-a app c-T c-a app same? c-T 0 bv lam c-T 0 bv lam same? -> true true }T
T{ c-T 0 bv all c-T 0 bv all same? 12 nat-lit 12 nat-lit same? -> true true }T
T{ s" ab" str-lit s" ab" str-lit same? pu pv level-mk-max c-l pu pv level-mk-max c-l same?
   -> true true }T
T{ s" S" 1 c-a s-proj s" S" 1 c-a s-proj same? c-T c-a 0 a-let c-T c-a 0 a-let same?
   -> true true }T
\ What the kernel does not see: a variable's name and kind, a mark, a let's `have`.
T{ s" x" 0 named s" other" 1 named same? 0 box c-T expr-mk-mdata c-T same?
   c-T c-a 0 a-let c-T c-a 1 a-let same? -> true true true }T

\ ---- One thing changed: another sum. Each part of each kind of node, and the order.
T{ c-T c-a same? 3 bv 4 bv same? zero sort zero succ sort same? -> false false false }T
T{ c-T c-a app c-a c-T app same? c-T c-a app c-T c-T app same? -> false false }T
: t-and-ta ( -- t ta ) c-T dup dup inc c-a app ;   \ one object T in both
T{ t-and-ta swap app  t-and-ta app same? -> false }T
T{ c-T 0 bv lam c-T 0 bv all same? c-T 0 bv lam c-a 0 bv lam same? -> false false }T
T{ c-T 0 bv lam c-T 1 bv lam same? c-T 0 bv all c-a 0 bv all same?
   c-T 0 bv all c-T 1 bv all same? -> false false false }T
T{ 12 nat-lit 13 nat-lit same? 12 nat-lit s" 12" str-lit same? 12 nat-lit 12 bv same?
   -> false false false }T
T{ s\" a" str-lit s\" a\zb" str-lit same? s" ab" str-lit s" ac" str-lit same? -> false false }T
T{ s" S" 1 c-a s-proj s" S" 2 c-a s-proj same? s" S" 1 c-a s-proj s" R" 1 c-a s-proj same?
   s" S" 1 c-a s-proj s" S" 1 c-T s-proj same? -> false false false }T
T{ c-T c-a 0 a-let c-a c-a 0 a-let same? c-T c-a 0 a-let c-T c-T 0 a-let same?
   c-T c-a 0 a-let c-T c-a 0 bv lam app same? -> false false false }T
T{ s" y" nm c-T c-a 0 bv 0 expr-mk-let s" y" nm c-T c-a 1 bv 0 expr-mk-let same? -> false }T
\ Names: a dot in a part is no two parts, a number no text, the anonymous none of these.
T{ s" a.b" cst s" a" nm s" b" nm. 0 box expr-mk-const same? -> false }T
T{ s" a" nm s" 1" nm. 0 box expr-mk-const s" a" nm 1 nm# 0 box expr-mk-const same? -> false }T
T{ s" " cst 0 box 0 box expr-mk-const same? -> false }T
\ Levels.
T{ zero c-l zero succ c-l same? pu c-l pv c-l same? pu c-l zero c-l same? -> false false false }T
T{ pu pv level-mk-max c-l pu pv level-mk-imax c-l same?
   pu pv level-mk-max c-l pv pu level-mk-max c-l same? -> false false }T
T{ pu pv level-mk-imax c-l pv pu level-mk-imax c-l same? pu c-l s" C" cst same? -> false false }T

\ ---- The sum is the one that term-sum.fs's description gives (made apart from it, by
\ Python's hashlib): T a; and forall (x : T), C.{u+1} x.
T{ c-T c-a app s" 2f86984353a36d87548e88bfd1ef788703c8333971d436efbf66ec0f5ee107f5" is-hex
   -> true }T
T{ c-T pu succ c-l 0 bv app all
   s" 109a519cddb08f88111b36713cb79ac2be0f02893087c932bcd301f06646d6df" is-hex -> true }T

\ ---- The size: each node 1, a text its bytes; a shared part as often as it is used.
T{ 0 bv size-of  0 bv 0 bv app size-of  s" abc" str-lit size-of -> 2 5 4 }T
: doubled ( e n -- e' ) 0 ?do dup dup inc app loop ;
T{ 0 bv 3 doubled size-of  0 bv 40 doubled size-of -> 23 size-most }T
T{ 0 bv 3 doubled  0 bv 0 bv app 0 bv 0 bv app app  0 bv 0 bv app 0 bv 0 bv app app app
   same? -> true }T

\ ---- What no declaration can have is refused, and the next sum is right.
T{ s" h" fv dup term-sum swap dec  s" m" mv dup term-sum swap dec
   -> outcome-unsupported outcome-unsupported }T
T{ s" m" mv s" n" mv app dup term-sum swap dec -> outcome-unsupported }T
T{ c-T s" m" mv app dup term-sum swap dec  c-T c-T same? -> outcome-unsupported true }T

\ ---- Every object given back; no memory is an outcome, never a sum.
variable summed-e
: lost ( e -- n )
  summed-e !  [: summed-e @ term-sum throw ;] leaked-by  summed-e @ dec ;
T{ c-T pu succ c-l 0 bv app all lost  12 nat-lit lost  s" ab" str-lit lost -> 0 0 0 }T
bye
