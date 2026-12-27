\ Integer lists and intervals: immutable dense lists of src/lib/bigint.fs's
\ integers, and intervals with optional ends, with the semantics of Lean
\ 4.35.0's IntList, Coeffs and Constraint (src/lean/Init/Omega/IntList.lean,
\ Coeffs.lean, Constraint.lean; Lean/Elab/Tactic/Omega/MinNatAbs.lean).
\ A general tool with no Lean code (Lean names only in comments), written
\ for by-omega's coefficients (src/front/omega/); untrusted.
\
\ Lists. A list is the address of a counted array in a bignum arena
\ (bignum.fs's /big-arena): its length n, then n integers. Lists and their
\ integers are never changed after they are made; every operation makes a
\ new list at the arena's top. Lengths matter, as in Lean: [1, 0] is not
\ [1], and the list operations below keep Lean's lengths exactly.
\   il-len ( l -- n )        List.length
\   il@ ( l i -- x | 0 )     element i, or 0 (no integer: Lean's getD 0)
\                            at or past the end (IntList.get reads 0 there)
\   il-cells ( n1..nk k ar -- l o )  the list of the k cell values, n1 first
\   il-unit ( i ar -- l o )  Coeffs.set [] i 1: i zeros, then 1
\   il-combo ( a l1 b l2 ar -- l o )  IntList.combo: zipWithAll of
\                            a * x + b * y, a missing element 0 (the
\                            longer list's length)
\   il+ il- ( l1 l2 ar -- l o )  add, sub (zipWithAll)
\   il-negate ( l ar -- l' o ), il-smul ( l k ar -- l' o )  neg, smul
\                            (k * x), each of l's length
\   il-sdiv ( l g ar -- l' o )  sdiv: x / g (Int.ediv) for each x
\   il-gcd ( l ar -- g o )   IntList.gcd: the gcd of the natAbs values,
\                            0 for no nonzero element
\   il-leading ( l -- x | 0 )  leading: the first nonzero element, 0 none
\   il-unit-index ( l -- i | -1 )  findIdx? (natAbs = 1)
\   il-min-abs il-max-abs ( l ar -- i o )  minNatAbs (the least nonzero
\                            natAbs, 0 none) and maxNatAbs (0 for []), as
\                            integers
\   il-zero? ( l -- flag )   every element 0 (Coeffs.isZero)
\   il-fold ( acc l xt -- acc' )  xt ( x acc -- acc' ) on each element x,
\                            first to last (List.foldl)
\   il= ( l1 l2 -- flag )    equal lists: the same length, equal elements
\ Intervals (Lean's Constraint: a lower and an upper bound, each optional).
\ An interval is a list of two cells, its lower end and its upper end, 0
\ for none (no bound).
\   iv-new ( lo hi ar -- iv o )  lo, hi integers or 0
\   iv-lo iv-hi ( iv -- x | 0 )  its ends
\   iv-impossible? iv-exact? iv-trivial? ( iv -- flag )  isImpossible (both
\                            ends, hi < lo), isExact (both, lo = hi), no
\                            end at all
\   iv= ( iv1 iv2 -- flag )  equal intervals (Option Int equality)
\   iv-scale ( iv k ar -- iv' o )  Constraint.scale
\   iv-add ( iv1 iv2 ar -- iv o )  Constraint.add
\   iv-combine ( iv1 iv2 ar -- iv o )  Constraint.combine: the larger
\                            lower end, the smaller upper end
\   il-tidy ( iv l ar -- iv' l' changed? o )  tidy?: positivize (a leading
\                            coefficient below 0 negates both), then
\                            normalize (divide by the gcd, the ends
\                            tightened inward; gcd 0: trivial when 0
\                            fits, else impossible [1, 0]); changed?
\                            false when neither does anything (Lean's
\                            none: l and iv returned as given)
\ Building on these lists (front/std-hashmap.fs does): a step run by
\   il-try ( x1..xn ar n xt -- r o )  runs xt ( x1..xn -- r ) with ar as
\                            the arena of its steps: r and ok, or -1 and
\                            the outcome a step failed with (the n values
\                            dropped); the arena before is restored
\ makes its cells with il-claim ( n -- l ) (n cells, unset, in that
\ arena, il-len n), reads the arena with il-arena ( -- ar ), and fails
\ with il-fail ( outcome -- ) or il-ok ( x outcome -- x ) (x when ok).
\ Example: tidying -2x - 4y <= 6, the interval (-oo, 6] of [-2, -4],
\ gives [-3, oo) of [1, 2].
\   create ar /big-arena allot  65536 allocate throw 65536 ar big-arena-init
\   -2 -4 2 ar il-cells drop constant l
\   0 6 ar n>bigint drop ar iv-new drop l ar il-tidy drop drop
\   0 il@ ar bigint>decimal drop type space iv-lo ar bigint>decimal drop type
\   \ prints: 1 -3
\ Interface: lists il-cells il-unit il-len il@ il-fold il= il-zero?
\ il-leading il-unit-index il-combo il+ il- il-negate il-smul il-sdiv
\ il-gcd il-min-abs il-max-abs; intervals iv-new iv-lo iv-hi iv= iv-scale
\ iv-add iv-combine iv-impossible? iv-exact? iv-trivial? il-tidy; steps
\ il-try il-arena il-claim il-fail il-ok.
\
\ Outcomes (lib/outcome.fs): ok, or full when the arena has no room (the
\ result -1, the arena's top where an inner step left it: a caller frees
\ the arena, as by-omega does). Operands are trusted (made by these words
\ or by bigint.fs in the same arena). Every word costs one pass over its
\ lists and an integer operation per element; no recursion, no heap use.
\ State: the arena of the operation running, one cell of the checker
\ context (context.fs), so each context's operations are its own;
\ separate arenas are independent, one arena is single-threaded. Loads in
\ decimal whatever BASE is, then restores it. Requires portability.fs,
\ bignum.fs, bigint.fs, outcome.fs, find.fs, context.fs, macro.fs, texts.fs and
\ module.fs.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ./portability.fs
require ./bignum.fs
require ./bigint.fs
require ./outcome.fs
require ./find.fs
require ./context.fs
require ./module.fs

lf-lib-private module-open

\ ---- The operation's arena and its failures. A public word runs its
\ steps by il-try, which binds the arena for them; a step that gets no
\ room throws il-throw-base - outcome, and il-try gives the outcome, so
\ neither the arena nor an outcome is threaded through the steps by hand.
1 cells context-record: il-bound   \ the arena bound by il-try, or 0
-4170 constant il-throw-base
: il-thrown? ( code -- flag ) il-throw-base swap - dup outcome-ok <> swap outcome? and ;
: il-caught ( code -- outcome ) dup il-thrown? if il-throw-base swap - else throw then ;
: il-drops ( x1..xn y n -- y ) 0 ?do nip loop ;
: il-fails ( x1..xn n code -- -1 outcome ) il-caught swap il-drops no-result ;
: il-attempt ( x1..xn n xt -- r o )
  swap >r catch r> swap ?dup if il-fails else drop outcome-ok then ;
: il-bind ( ar -- ar' ) il-bound @ swap il-bound ! ;   \ ar' the arena before
lf-lib set-current
: il-arena ( -- ar ) il-bound @ ;
: il-fail ( outcome -- ) il-throw-base swap - throw ;
: il-ok ( x outcome -- x ) dup ok? if drop else il-fail then ;
: il-try ( x1..xn ar n xt -- r o )
  rot il-bind >r ['] il-attempt catch r> il-bound ! throw ;
: il-claim ( n -- l ) il-arena arena-claim 0= if outcome-full il-fail then ;
: il-len ( l -- n ) @ ;
lf-lib-private set-current
: il-cell ( l i -- addr ) 1+ cells + ;
lf-lib set-current
: il@ ( l i -- x | 0 ) 2dup swap il-len u< if il-cell @ else 2drop 0 then ;
lf-lib-private set-current

\ ---- Integers in the bound arena, and cells of lists.
: >int ( n -- i ) il-arena n>bigint il-ok ;
: int* ( x y -- z ) il-arena bigint* il-ok ;
: int+ ( x y -- z ) il-arena bigint+ il-ok ;
: int/ ( x y -- q ) il-arena bigint-ediv il-ok ;   \ Int.ediv
: int-negate ( x -- y ) il-arena bigint-negate il-ok ;
: int-abs ( x -- y ) dup bigint-sign 0< if int-negate then ;
: int-gcd ( x g -- g' ) il-arena bigint-gcd il-ok il-arena nat>bigint il-ok ;
: il-fill ( l x -- l ) over il-len 0 ?do 2dup swap i il-cell ! loop drop ;

\ ---- zipWithAll: a frame in the arena holds both lists, the factors a
\ and b, the step ( f i -- z ) that makes element i, the integer 0 that
\ stands for a missing element, and the list being made.
begin-structure /zf
  field: zf-count   \ il-claim's count cell
  field: zf-a  field: zf-l1  field: zf-b  field: zf-l2  field: zf-op  field: zf-zero
  field: zf-out
end-structure
: zf-new ( a l1 b l2 op -- f )
  /zf cell / 1- il-claim  tuck zf-op !  tuck zf-l2 !  tuck zf-b !
  tuck zf-l1 !  tuck zf-a ! ;
: zf-len ( f -- n ) dup zf-l1 @ il-len swap zf-l2 @ il-len max ;
: zf-ready ( f -- f ) 0 >int over zf-zero !  dup zf-len il-claim over zf-out ! ;
: zf-elem ( f l i -- x ) il@ ?dup if nip else zf-zero @ then ;
: zf-x ( f i -- x ) over zf-l1 @ swap zf-elem ;
: zf-y ( f i -- y ) over zf-l2 @ swap zf-elem ;
: zf-z ( f i -- z ) over zf-op @ execute ;
: zf-run ( f -- l )
  zf-ready dup zf-len 0 ?do dup i zf-z over zf-out @ i il-cell ! loop zf-out @ ;
\ The steps: a * x (smul), a * x + b * y (combo), x / a (sdiv).
: zf-ax ( f i -- z ) over swap zf-x swap zf-a @ int* ;
: zf-by ( f i -- z ) over swap zf-y swap zf-b @ int* ;
: zf-combo ( f i -- z ) 2dup zf-ax -rot zf-by int+ ;
: zf-sdiv ( f i -- z ) over swap zf-x swap zf-a @ int/ ;
: il-combo-in ( a l1 b l2 -- l ) ['] zf-combo zf-new zf-run ;
: il-map-in ( l k op -- l' ) >r swap 0 0 il-claim r> zf-new zf-run ;   \ a = k, no l2
: il-smul-in ( l k -- l' ) ['] zf-ax il-map-in ;
: il-negate-in ( l -- l' ) -1 >int il-smul-in ;
: il-sdiv-in ( l g -- l' ) ['] zf-sdiv il-map-in ;
: il-add-in ( l1 l2 -- l ) 1 >int -rot 1 >int swap il-combo-in ;
: il-sub-in ( l1 l2 -- l ) 1 >int -rot -1 >int swap il-combo-in ;

\ ---- Lists from cells, the unit list, folds and searches.
: il-cells-in ( n1..nk k -- l )
  dup il-claim swap ?dup if 1- 0 swap do swap >int over i il-cell ! -1 +loop then ;
: il-unit-in ( i -- l ) dup 1+ il-claim 0 >int il-fill tuck swap il-cell 1 >int swap ! ;
\ xt ( x acc -- acc' ) on each element, first to last (the outer loop
\ runs once, with xt as its index, as in find.fs).
lf-lib set-current
: il-fold ( acc l xt -- acc' )
  dup 1+ swap ?do dup il-len 0 ?do dup i il-cell @ rot j execute swap loop loop drop ;
lf-lib-private set-current
: il-mag< ( x y -- flag ) ['] bigint-magnitude 2each big-compare 0< ;   \ |x| < |y|
: int-max-abs ( x m -- m' ) 2dup il-mag< if nip else drop then ;
\ Whether x is a better least magnitude than m (m 0: none yet): nonzero
\ and below m, so the first of equals stays.
: il-less? ( x m -- flag ) dup if il-mag< else 2drop true then ;
: il-better? ( x m -- flag ) over bigint-sign if il-less? else 2drop false then ;
: int-min-abs ( x m -- m' ) 2dup il-better? if drop else nip then ;
: il-gcd-in ( l -- g ) 0 >int swap ['] int-gcd il-fold ;
: il-max-in ( l -- i ) 0 >int swap ['] int-max-abs il-fold int-abs ;
: il-min-in ( l -- i ) 0 swap ['] int-min-abs il-fold ?dup if int-abs else 0 >int then ;
\ Searches by find.fs's find-index.
: il-nonzero-at? ( l k -- l flag ) over swap il-cell @ bigint-sign 0<> ;
: il-nonzero ( l -- i true | false ) dup il-len ['] il-nonzero-at? find-index ;
: il-unit-at? ( l k -- l flag )
  over swap il-cell @ bigint-magnitude big>u if 1 = else false then ;
: il-differ-at? ( l1 l2 i -- flag ) tuck il-cell @ -rot il-cell @ bigint-compare 0<> ;
: il-same? ( l1 l2 -- flag )
  dup il-len 0 ?do 2dup i il-differ-at? if 2drop false unloop exit then loop 2drop true ;

lf-lib set-current
: il-cells ( n1..nk k ar -- l o ) over 1+ ['] il-cells-in il-try ;
: il-unit ( i ar -- l o ) 1 ['] il-unit-in il-try ;
: il-combo ( a l1 b l2 ar -- l o ) 4 ['] il-combo-in il-try ;
: il+ ( l1 l2 ar -- l o ) 2 ['] il-add-in il-try ;
: il- ( l1 l2 ar -- l o ) 2 ['] il-sub-in il-try ;
: il-negate ( l ar -- l' o ) 1 ['] il-negate-in il-try ;
: il-smul ( l k ar -- l' o ) 2 ['] il-smul-in il-try ;
: il-sdiv ( l g ar -- l' o ) 2 ['] il-sdiv-in il-try ;
: il-gcd ( l ar -- g o ) 1 ['] il-gcd-in il-try ;
: il-min-abs ( l ar -- i o ) 1 ['] il-min-in il-try ;
: il-max-abs ( l ar -- i o ) 1 ['] il-max-in il-try ;
: il-leading ( l -- x | 0 ) dup il-nonzero if il@ else drop 0 then ;
: il-unit-index ( l -- i | -1 ) dup il-len ['] il-unit-at? find-index 0= if -1 then ;
: il-zero? ( l -- flag ) il-nonzero dup if nip then 0= ;
: il= ( l1 l2 -- flag ) 2dup il-len swap il-len = if il-same? else 2drop false then ;
lf-lib-private set-current

\ ---- Intervals: a list of two cells, 0 for an end that is not there.
: iv-new-in ( lo hi -- iv ) 2 il-claim tuck 1 il-cell ! tuck 0 il-cell ! ;
lf-lib set-current
: iv-lo ( iv -- x | 0 ) 0 il@ ;
: iv-hi ( iv -- x | 0 ) 1 il@ ;
lf-lib-private set-current
: iv-ends ( iv -- lo hi ) dup iv-lo swap iv-hi ;
: iv-los ( a b -- lo1 lo2 ) ['] iv-lo 2each ;
: iv-his ( a b -- hi1 hi2 ) ['] iv-hi 2each ;
: iv-both? ( x y -- flag ) 0<> swap 0<> and ;
: iv-opt= ( x y -- flag ) 2dup iv-both? if bigint-compare 0= else = then ;
\ lo compared with hi (bigint-compare's -1, 0 or 1), when both are there.
: iv-order ( iv -- n true | false )
  iv-ends 2dup iv-both? if bigint-compare true else 2drop false then ;
lf-lib set-current
: iv-impossible? ( iv -- flag ) iv-order if 0> else false then ;
: iv-exact? ( iv -- flag ) iv-order if 0= else false then ;
: iv-trivial? ( iv -- flag ) iv-ends or 0= ;
: iv= ( iv1 iv2 -- flag ) 2dup iv-los iv-opt= -rot iv-his iv-opt= and ;
lf-lib-private set-current
\ scale: k = 0 gives [0, 0] (an impossible interval stays); k > 0 each
\ end times k; k < 0 the ends swapped (flip), then times k.
: iv-opt* ( x|0 k -- y|0 ) over if int* else drop then ;
: iv-ends* ( lo hi k -- lo' hi' ) tuck iv-opt* >r iv-opt* r> ;
: iv-ends-for ( iv k -- lo hi ) bigint-sign 0< if iv-ends swap else iv-ends then ;
: iv-zero-scale ( iv -- iv' ) dup iv-impossible? 0= if drop 0 >int dup iv-new-in then ;
: iv-scaled ( iv k -- iv' ) tuck iv-ends-for rot iv-ends* iv-new-in ;
: iv-scale-in ( iv k -- iv' ) dup bigint-sign if iv-scaled else drop iv-zero-scale then ;
\ add: each end the sum of both, none when either has none; combine: the
\ larger lower end and the smaller upper end, an end missing on one side
\ the other's (Option.merge).
: iv-opt+ ( x y -- z|0 ) 2dup iv-both? if int+ else 2drop 0 then ;
: iv-add-in ( a b -- iv ) 2dup iv-los iv-opt+ -rot iv-his iv-opt+ iv-new-in ;
: iv-max ( x y -- z ) 2dup bigint-compare 0< if nip else drop then ;
: iv-min ( x y -- z ) 2dup bigint-compare 0< if drop else nip then ;
: iv-lower ( x y -- z ) 2dup iv-both? if iv-max else or then ;
: iv-upper ( x y -- z ) 2dup iv-both? if iv-min else or then ;
: iv-combine-in ( a b -- iv ) 2dup iv-los iv-lower -rot iv-his iv-upper iv-new-in ;
\ neg: [-hi, -lo]; div by k > 0: [-((-lo) / k), hi / k] (inward).
: iv-opt-neg ( x|0 -- y|0 ) dup if int-negate then ;
: iv-neg-in ( iv -- iv' ) iv-ends iv-opt-neg swap iv-opt-neg iv-new-in ;
: iv-floor ( x|0 k -- y|0 ) over if int/ else drop then ;
: iv-ceil ( x|0 k -- y|0 ) over if swap int-negate swap int/ int-negate else drop then ;
: iv-ends/ ( lo hi k -- lo' hi' ) tuck iv-floor >r iv-ceil r> ;
: iv-div-in ( iv k -- iv' ) >r iv-ends r> iv-ends/ iv-new-in ;
\ tidy? (Constraint.lean): normalize? by the gcd g of the coefficients:
\ g = 0 the trivial interval when 0 lies in it, else impossible [1, 0];
\ g = 1 nothing; else both divided by g. positivize? first when the
\ leading coefficient is below 0 (both negated), then normalize.
: iv-lo-ok? ( lo|0 -- flag ) ?dup if bigint-sign 0> 0= else true then ;   \ lo <= 0
: iv-hi-ok? ( hi|0 -- flag ) ?dup if bigint-sign 0< 0= else true then ;   \ 0 <= hi
: iv-sat0? ( iv -- flag ) iv-ends iv-hi-ok? swap iv-lo-ok? and ;
: iv-of-zero ( iv -- iv' ) iv-sat0? if 0 0 else 1 >int 0 >int then iv-new-in ;
: il-gcd0 ( iv l -- iv' l true ) swap iv-of-zero swap true ;
: il-one? ( i -- flag ) bigint>n if 1 = else false then ;
: il-by-gcd ( iv l g -- iv' l' true ) tuck il-sdiv-in >r iv-div-in r> true ;
: il-scaled ( iv l g -- iv' l' changed? ) dup il-one? if drop false else il-by-gcd then ;
: il-normalize-in ( iv l -- iv' l' changed? )
  dup il-gcd-in dup bigint-sign if il-scaled else drop il-gcd0 then ;
: il-negative-lead? ( l -- flag ) il-leading dup if bigint-sign 0< then ;
: il-positive ( iv l -- iv' l' ) -1 >int il-smul-in swap iv-neg-in swap ;
: il-positivized ( iv l -- iv' l' true ) il-positive il-normalize-in drop true ;
: il-tidy-in ( iv l -- iv' l' changed? )
  dup il-negative-lead? if il-positivized else il-normalize-in then ;

lf-lib set-current
: iv-new ( lo hi ar -- iv o ) 2 ['] iv-new-in il-try ;
: iv-scale ( iv k ar -- iv' o ) 2 ['] iv-scale-in il-try ;
: iv-add ( iv1 iv2 ar -- iv o ) 2 ['] iv-add-in il-try ;
: iv-combine ( iv1 iv2 ar -- iv o ) 2 ['] iv-combine-in il-try ;
: il-tidy ( iv l ar -- iv' l' changed? o )
  2 ['] il-tidy-in il-try dup ok? 0= if -1 false rot then ;
lf-lib-private set-current

module-close
base !   \ the BASE this file was loaded with
