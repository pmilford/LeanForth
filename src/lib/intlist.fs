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
\                            a natural number (bignum.fs), 0 for no
\                            nonzero element
\   il-leading ( l -- x | 0 )  leading: the first nonzero element, 0 none
\   il-unit-index ( l -- i | -1 )  findIdx? (natAbs = 1)
\   il-min-abs il-max-abs ( l ar -- i o )  minNatAbs (the least nonzero
\                            natAbs, 0 none) and maxNatAbs (0 for []), as
\                            integers
\   il-zero? ( l -- flag )   every element 0 (Coeffs.isZero)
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
\ Example: tidying -2x - 4y <= 6, the interval (-oo, 6] of [-2, -4],
\ gives [-3, oo) of [1, 2].
\   create ar /big-arena allot  65536 allocate throw 65536 ar big-arena-init
\   -2 -4 2 ar il-cells drop constant l
\   0 6 ar n>bigint drop ar iv-new drop l ar il-tidy drop drop
\   0 il@ ar bigint>decimal drop type space iv-lo ar bigint>decimal drop type
\   \ prints: 1 -3
\ Outcomes (lib/outcome.fs): ok, or full when the arena has no room (the
\ result -1, the arena's top where an inner step left it: a caller frees
\ the arena, as by-omega does). Operands are trusted (made by these words
\ or by bigint.fs in the same arena). Every word costs one pass over its
\ lists and an integer operation per element; no recursion, no heap use.
\ State: none; separate arenas are independent, one arena is
\ single-threaded. Loads in decimal whatever BASE is, then restores it.
\ Requires bigint.fs, outcome.fs and module.fs.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ./bigint.fs
require ./outcome.fs
require ./find.fs
require ./module.fs

lf-lib-private module-open

\ ---- Failures: an inner step that gets no room throws il-throw-base -
\ outcome; each public word catches it and gives the outcome, so no
\ outcome is threaded through the steps by hand.
\ il-ok and il-try are public: a library built on these lists (front/
\ std-hashmap.fs) words its own steps the same way.
-4170 constant il-throw-base
: il-thrown? ( code -- flag ) il-throw-base swap - dup outcome-ok <> swap outcome? and ;
: il-caught ( code -- outcome ) dup il-thrown? if il-throw-base swap - else throw then ;
: il-drops ( x1..xn y n -- y ) 0 ?do nip loop ;
lf-lib set-current
: il-fail ( outcome -- ) il-throw-base swap - throw ;
: il-ok ( x outcome -- x ) dup ok? if drop else il-fail then ;
\ xt run on the n values below it: its result and ok, or -1 and the
\ outcome of the step that failed (the n values dropped).
: il-try ( x1..xn n xt -- r outcome )
  swap >r catch ?dup if il-caught r> il-drops no-result else r> drop outcome-ok then ;
lf-lib-private set-current

\ ---- Lists in the arena: arena-claim's counted cells.
lf-lib set-current
: il-claim ( n ar -- l ) arena-claim 0= if outcome-full il-fail then ;
lf-lib-private set-current
: il-cell ( l i -- addr ) 1+ cells + ;
: il-k ( n ar -- i ) n>bigint il-ok ;
: il-empty ( ar -- l ) 0 swap il-claim ;
\ Element i, or z at or past the end.
: il-at ( z l i -- x ) 2dup swap @ u< if il-cell @ nip else 2drop then ;
lf-lib set-current
: il-len ( l -- n ) @ ;
: il@ ( l i -- x | 0 ) 0 -rot il-at ;
lf-lib-private set-current

\ ---- zipWithAll: a frame in the arena holds the two lists, their
\ factors, the step ( x y frame -- z ) and the list being made.
begin-structure /zf
  field: zf-count   \ arena-claim's count cell
  field: zf-a  field: zf-l1  field: zf-b  field: zf-l2
  field: zf-op  field: zf-ar  field: zf-zero  field: zf-out
end-structure
: zf-new ( a l1 b l2 op ar -- f )
  /zf cell / 1- over il-claim tuck zf-ar ! tuck zf-op ! tuck zf-l2 ! tuck zf-b !
  tuck zf-l1 ! tuck zf-a ! ;
: zf-len ( f -- n ) dup zf-l1 @ il-len swap zf-l2 @ il-len max ;
: zf-ready ( f -- f )
  0 over zf-ar @ il-k over zf-zero !  dup zf-len over zf-ar @ il-claim over zf-out ! ;
: zf-x ( f i -- x ) over zf-zero @ rot zf-l1 @ rot il-at ;
: zf-y ( f i -- y ) over zf-zero @ rot zf-l2 @ rot il-at ;
: zf-z ( f i -- z ) 2dup zf-x -rot over swap zf-y swap dup zf-op @ execute ;
: zf-out! ( z f i -- ) swap zf-out @ swap il-cell ! ;
: zf-step ( f i -- f ) 2dup zf-z >r over swap r> -rot zf-out! ;
: zf-run ( f -- l ) zf-ready dup zf-len 0 ?do i zf-step loop zf-out @ ;
\ The steps.
: zf-mul ( x k f -- p ) zf-ar @ bigint* il-ok ;
: zf-combo ( x y f -- z )
  >r r@ zf-b @ r@ zf-mul swap r@ zf-a @ r@ zf-mul r> zf-ar @ bigint+ il-ok ;
: zf-sdiv ( x y f -- q ) nip dup zf-a @ swap zf-ar @ bigint-ediv il-ok ;
: il-combo-in ( a l1 b l2 ar -- l ) ['] zf-combo swap zf-new zf-run ;
: il-smul-in ( l k ar -- l' ) >r swap 0 r@ il-k r@ il-empty r> il-combo-in ;
: il-add-in ( l1 l2 ar -- l ) >r 1 r@ il-k -rot 1 r@ il-k swap r> il-combo-in ;
: il-sub-in ( l1 l2 ar -- l ) >r 1 r@ il-k -rot -1 r@ il-k swap r> il-combo-in ;
: il-negate-in ( l ar -- l' ) -1 over il-k swap il-smul-in ;
: il-sdiv-in ( l g ar -- l' ) >r swap 0 r@ il-empty ['] zf-sdiv r> zf-new zf-run ;

\ ---- Lists from cells and the unit list.
: il-cell-in ( n ar l i -- ar l ) >r rot 2 pick il-k over r> il-cell ! ;
: il-cells-in ( n1..nk k ar -- l )
  swap 2dup swap il-claim swap begin dup while 1- >r r@ il-cell-in r> repeat drop nip ;
: il-zeros-in ( z l n -- l ) 0 ?do 2dup i il-cell ! loop nip ;
: il-unit-in ( i ar -- l )
  2dup swap 1+ swap il-claim >r 1 over il-k r@ 3 pick il-cell ! 0 swap il-k r> rot il-zeros-in ;

\ ---- Folds: gcd, the least nonzero and the largest magnitude.
: il-gcd-of ( x g ar -- g' ) dup >r bigint-gcd il-ok r> nat>bigint il-ok ;
: il-gcd-at ( g ar l i -- g' ar l ) over swap il-cell @ 3 pick 3 pick il-gcd-of >r rot drop r> -rot ;
: il-gcd-in ( l ar -- g ) 0 over il-k -rot swap dup il-len 0 ?do i il-gcd-at loop 2drop ;
: il-mag< ( x y -- flag ) bigint-magnitude swap bigint-magnitude swap big-compare 0< ;   \ |x| < |y|
: il-max-at ( m l i -- m' l ) over swap il-cell @ rot 2dup il-mag< if nip else drop then swap ;
: il-min-better? ( x m -- flag ) dup 0= if 2drop true else il-mag< then ;   \ m 0: none yet
: il-min-at ( m l i -- m' l )
  over swap il-cell @ dup bigint-sign 0= if drop exit then
  rot 2dup il-min-better? if drop else nip then swap ;
: il-abs-in ( x|0 ar -- i )
  over 0= if nip 0 swap il-k exit then dup >r bigint-natAbs il-ok r> nat>bigint il-ok ;
: il-min-in ( l ar -- i ) >r 0 swap dup il-len 0 ?do i il-min-at loop drop r> il-abs-in ;
: il-max-in ( l ar -- i ) >r 0 r@ il-k swap dup il-len 0 ?do i il-max-at loop drop r> il-abs-in ;
\ Searches by find.fs's find-index.
: il-nonzero-at? ( l k -- l flag ) over swap il-cell @ bigint-sign 0<> ;
: il-unit-at? ( l k -- l flag )
  over swap il-cell @ bigint-magnitude big>u if 1 = else false then ;
: il-el= ( l1 l2 i -- flag ) tuck il-cell @ -rot il-cell @ bigint-compare 0= ;

lf-lib set-current
: il-cells ( n1..nk k ar -- l o ) over 2 + ['] il-cells-in il-try ;
: il-unit ( i ar -- l o ) 2 ['] il-unit-in il-try ;
: il-combo ( a l1 b l2 ar -- l o ) 5 ['] il-combo-in il-try ;
: il+ ( l1 l2 ar -- l o ) 3 ['] il-add-in il-try ;
: il- ( l1 l2 ar -- l o ) 3 ['] il-sub-in il-try ;
: il-negate ( l ar -- l' o ) 2 ['] il-negate-in il-try ;
: il-smul ( l k ar -- l' o ) 3 ['] il-smul-in il-try ;
: il-sdiv ( l g ar -- l' o ) 3 ['] il-sdiv-in il-try ;
: il-gcd ( l ar -- g o ) 2 ['] il-gcd-in il-try ;
: il-min-abs ( l ar -- i o ) 2 ['] il-min-in il-try ;
: il-max-abs ( l ar -- i o ) 2 ['] il-max-in il-try ;
: il-leading ( l -- x | 0 ) dup dup il-len ['] il-nonzero-at? find-index if il@ else drop 0 then ;
: il-unit-index ( l -- i | -1 ) dup il-len ['] il-unit-at? find-index 0= if -1 then ;
: il-zero? ( l -- flag ) dup il-len ['] il-nonzero-at? find-index dup if nip then 0= ;
: il= ( l1 l2 -- flag )
  2dup il-len swap il-len <> if 2drop false exit then
  dup il-len 0 ?do 2dup i il-el= 0= if 2drop false unloop exit then loop 2drop true ;
lf-lib-private set-current

\ ---- Intervals: a list of two cells, 0 for an end that is not there.
: iv-new-in ( lo hi ar -- iv ) 2 swap il-claim tuck 1 il-cell ! tuck 0 il-cell ! ;
: iv-both? ( a b -- flag ) 0<> swap 0<> and ;
: iv-opt= ( a b -- flag ) 2dup iv-both? if bigint-compare 0= else = then ;
lf-lib set-current
: iv-lo ( iv -- x | 0 ) 0 il@ ;
: iv-hi ( iv -- x | 0 ) 1 il@ ;
lf-lib-private set-current
: iv-ends ( iv -- lo hi ) dup iv-lo swap iv-hi ;
lf-lib set-current
: iv-impossible? ( iv -- flag ) iv-ends 2dup iv-both? if swap bigint-compare 0< else 2drop false then ;
: iv-exact? ( iv -- flag ) iv-ends 2dup iv-both? if bigint-compare 0= else 2drop false then ;
: iv-trivial? ( iv -- flag ) iv-ends or 0= ;
: iv= ( iv1 iv2 -- flag ) 2dup iv-lo swap iv-lo iv-opt= >r iv-hi swap iv-hi iv-opt= r> and ;
lf-lib-private set-current
\ scale: k = 0 gives [0, 0] (an impossible interval stays); k > 0 each
\ end times k; k < 0 the ends swapped (flip), then times k.
: iv-opt* ( x|0 k ar -- y|0 ) rot dup 0= if nip nip exit then -rot bigint* il-ok ;
: iv-ends* ( lo hi k ar -- lo' hi' ) 2>r swap 2r@ iv-opt* swap 2r> iv-opt* ;
: iv-ends-for ( iv k -- lo hi ) bigint-sign 0< if iv-ends swap else iv-ends then ;
: iv-zero-scale ( iv ar -- iv' ) over iv-impossible? if drop exit then nip 0 over il-k dup rot iv-new-in ;
: iv-scale-in ( iv k ar -- iv' )
  over bigint-sign 0= if nip iv-zero-scale exit then >r tuck iv-ends-for rot r@ iv-ends* r> iv-new-in ;
\ add: each end the sum of both, none when either has none; combine: the
\ larger lower end and the smaller upper end, an end missing on one side
\ the other's (Option.merge).
: iv-opt+ ( x y ar -- z|0 ) >r 2dup iv-both? if r> bigint+ il-ok else 2drop r> drop 0 then ;
: iv-add-in ( a b ar -- iv )
  >r 2dup iv-lo swap iv-lo r@ iv-opt+ -rot iv-hi swap iv-hi r@ iv-opt+ r> iv-new-in ;
: iv-merge-max ( x y -- z ) 2dup iv-both? if 2dup bigint-compare 0< if nip else drop then else or then ;
: iv-merge-min ( x y -- z ) 2dup iv-both? if 2dup bigint-compare 0< if drop else nip then else or then ;
: iv-combine-in ( a b ar -- iv )
  >r 2dup iv-lo swap iv-lo iv-merge-max -rot iv-hi swap iv-hi iv-merge-min r> iv-new-in ;
\ neg: [-hi, -lo]; div by k > 0: [-((-lo) / k), hi / k] (inward).
: iv-opt-neg ( x|0 ar -- y|0 ) over if bigint-negate il-ok else drop then ;
: iv-neg-in ( iv ar -- iv' ) >r iv-ends r@ iv-opt-neg swap r@ iv-opt-neg r> iv-new-in ;
: iv-opt-op ( x|0 k ar xt -- y|0 ) 3 pick if execute else drop 2drop then ;
: iv-floor ( x k ar -- y ) bigint-ediv il-ok ;
: iv-ceil ( x k ar -- y )
  >r swap r@ bigint-negate il-ok swap r@ bigint-ediv il-ok r> bigint-negate il-ok ;
: iv-ends/ ( lo hi k ar -- lo' hi' ) 2>r 2r@ ['] iv-floor iv-opt-op swap 2r> ['] iv-ceil iv-opt-op swap ;
: iv-div-in ( iv k ar -- iv' ) >r >r iv-ends r> r@ iv-ends/ r> iv-new-in ;
\ tidy? (Constraint.lean): normalize? by the gcd g of the coefficients:
\ g = 0 the trivial interval when 0 lies in it, else impossible [1, 0];
\ g = 1 nothing; else both divided by g. positivize? first when the
\ leading coefficient is below 0 (both negated), then normalize.
: iv-sat0? ( iv -- flag )
  iv-ends dup if bigint-sign 0< 0= else drop true then
  swap dup if bigint-sign 0> 0= else drop true then and ;
: iv-trivial-in ( ar -- iv ) 0 0 rot iv-new-in ;
: iv-impossible-in ( ar -- iv ) 1 over il-k 0 rot tuck il-k swap iv-new-in ;
: il-gcd0-in ( iv l ar -- iv' l true ) rot iv-sat0? if iv-trivial-in else iv-impossible-in then swap true ;
: il-one? ( i -- flag ) bigint>n if 1 = else false then ;
: il-by-gcd ( iv l ar g -- iv' l' true ) 2>r 2r@ swap il-sdiv-in swap 2r> swap iv-div-in swap true ;
: il-normalize-in ( iv l ar -- iv' l' changed? )
  2dup il-gcd-in dup bigint-sign 0= if drop il-gcd0-in exit then
  dup il-one? if 2drop false exit then il-by-gcd ;
: il-negative-lead? ( l -- flag ) il-leading dup if bigint-sign 0< then ;
: il-tidy-in ( iv l ar -- iv' l' changed? )
  over il-negative-lead? 0= if il-normalize-in exit then
  >r -1 r@ il-k r@ il-smul-in swap r@ iv-neg-in swap r> il-normalize-in drop true ;

lf-lib set-current
: iv-new ( lo hi ar -- iv o ) 3 ['] iv-new-in il-try ;
: iv-scale ( iv k ar -- iv' o ) 3 ['] iv-scale-in il-try ;
: iv-add ( iv1 iv2 ar -- iv o ) 3 ['] iv-add-in il-try ;
: iv-combine ( iv1 iv2 ar -- iv o ) 3 ['] iv-combine-in il-try ;
: il-tidy ( iv l ar -- iv' l' changed? o )
  ['] il-tidy-in catch ?dup if il-caught >r 2drop drop -1 -1 false r> else outcome-ok then ;
lf-lib-private set-current

module-close
base !   \ the BASE this file was loaded with
