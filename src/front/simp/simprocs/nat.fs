\ Lean 4.35.0's Nat simprocs on literals (simp group 4, pass 2;
\ src/lean/Lean/Meta/Tactic/Simp/BuiltinSimprocs/Nat.lean:28-104), ports
\ for simp/simprocs.fs over front/reduce-nat.fs's operations (core/
\ nat-ops.fs's table: add 0, sub 1, mul 2, pow 3, gcd 4, mod 5, div 6,
\ beq 7, ble 8, land 9, lor 10, xor 11, shiftLeft 12, shiftRight 13).
\ Each operand is read by fromExpr? (getNatValue?, LitValues.lean:37,
\ num/lit-values.fs's lf-nat-value?: a raw literal, or OfNat.ofNat T n _
\ with whnfD T an application of Nat and n a raw literal);
\ an operand with no value: continue.
\ - reduceUnary (28): Nat.reduceSucc, n + 1; done, no proof (a dsimproc).
\ - reduceBin (33): reduceAdd, reduceMul, reduceSub, reduceDiv,
\   reduceMod, reduceGcd, reduceAnd, reduceXor, reduceOr,
\   reduceShiftLeft, reduceShiftRight: the operation's literal (toExpr:
\   mkNatLit, nat-offset.fs's lf-meta-nat-of-lit); done, no proof.
\ - reducePow (73): the same, an exponent above exponentiation.threshold
\   (256, checkExponent, Util/SafeExponentiation.lean) continue.
\ - reduceBoolPred (46): reduceBEq, reduceBNe: Bool.true or Bool.false.
\ - reduceBinPred (40): reduceLT, reduceGT: evalPropStep
\   (simprocs.fs's lf-simp-eval-prop).
\ - reduceLeDiff (355, reduceLTLE 313) and reduceEqDiff (268,
\   reduceNatEqExpr 225): both sides NatOffsets (fromExpr? 168: a value,
\   or a base plus the values asOffset takes off, 135); two values
\   evalPropStep; else the case's Nat.Simproc lemma (add_le_le ..
\   add_eq_add_ge) on mkOfDecideEqTrue (app-builder.fs) of its side
\   condition, visit (reduceEqDiff's False: done); continue when the
\   environment has no such lemma (applySimprocConst, applyEqLemma).
\ Not ported (simprocs.fs's guards): reduceLog2, reducePowMod,
\ reduceDvd and reduceBeqDiff, reduceBneDiff and reduceSubDiff. Results
\ beyond core/nat-ops.fs's size limit are full (Lean's own limit is a
\ setting).
\ Untrusted: the kernel checks every proof. State: none of its own.
\ Loads in decimal whatever BASE is, then restores it.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ../../../lib/lib.fs
require ../../../core/terms.fs
require ../../../core/literals.fs
require ../../../core/nat-ops.fs
require ../../../core/levels.fs
require ../../../core/annotations.fs
require ../../../lib/bytes.fs
require ../../../author/declarations.fs
require ../../meta-must.fs
require ../../app-builder.fs
require ../../reduce-nat.fs
require ../../nat-offset.fs
require ../../num/lit-values.fs
require ../types.fs
require ../simprocs.fs

\ ---- Both operands' values (getNatValue?).
: sn-two ( a b -- v1 v2 true | false )
  swap lf-nat-value? 0= if drop false exit then
  swap lf-nat-value? if true else drop false then ;

\ ---- The results: a literal as mkNatLit's term, a Bool as it is.
: sn-expr ( node -- e ) dup lf-lit-leaf? if lf-meta-nat-of-lit lf-must then ;
: sn-done ( node -- e h step ) sn-expr lf-simp-none lf-simp-done ;
: sn-folded ( e v1 v2 i -- e' h step ) lf-meta-nat-fold lf-must nip sn-done ;
: sn-bin ( e i -- e' h step )
  over lf-meta-args2 sn-two if rot sn-folded else drop lf-simp-pass then ;
: sn-small? ( lit -- flag ) rn-threshold lf-lit-u> 0= ;   \ reduce-nat.fs's threshold
: sn-pow ( e i -- e' h step )
  drop dup lf-meta-args2 sn-two 0= if lf-simp-pass exit then
  dup sn-small? if lf-nat-op-pow sn-folded else 2drop lf-simp-pass then ;
: sn-succ ( e x -- e' h step )
  drop dup lf-term-second@ lf-nat-value?
  if nip lf-nat-lit-succ lf-must sn-done else lf-simp-pass then ;
: sn-not ( b -- b' ) s" Bool.false" lf-meta-const-named? sp-bool ;
: sn-bne ( e i -- e' h step ) sn-bin dup lf-simp-done = if 2drop sn-not sn-done then ;
\ n < m is m <= n false; n > m is n <= m false.
: sn-pred? ( v1 v2 i -- flag )
  lf-meta-nat-fold lf-must s" Bool.true" lf-meta-const-named? ;
: sn-ble? ( v1 v2 -- flag ) 8 sn-pred? ;
: sn-lt ( e x -- e' h step )
  drop dup lf-meta-args2 sn-two
  if swap sn-ble? 0= lf-simp-eval-prop else lf-simp-pass then ;
: sn-gt ( e x -- e' h step )
  drop dup lf-meta-args2 sn-two
  if sn-ble? 0= lf-simp-eval-prop else lf-simp-pass then ;

\ ---- NatOffset (Nat.lean:128-176). asOffset: e's base b and the value
\ n it adds: Nat.succ b, 1; Nat.add b o, and Add.add and HAdd.hAdd with
\ Nat's instance (matchesInstance, Offset.lean:72: isDefEq at instances
\ transparency one depth deeper; nat-offset.fs's lf-meta-offset-inst
\ gives the instance and Nat's), o a value (Nat.fromExpr?).
: sn-matches ( inst want -- flag ) ['] lf-defeq! lf-tr-instances lf-meta-at ;
: sn-inst-ok? ( e -- flag ) lf-meta-offset-inst lf-must ['] sn-matches lf-with-new-depth ;
: sn-sum? ( e -- flag )
  dup 2 s" Nat.add" lf-meta-app-of? if drop true exit then
  dup 4 s" Add.add" lf-meta-app-of? over 6 s" HAdd.hAdd" lf-meta-app-of? or
  if sn-inst-ok? else drop false then ;
: sn-lit ( u -- lit ) lf-nat-lit lf-must ;
: sn-addend ( b o -- n b true | false ) lf-nat-value? if swap true else drop false then ;
: sn-as-offset ( e -- n b true | false )
  dup lf-meta-succ? if lf-term-second@ 1 sn-lit swap true exit then
  dup sn-sum? if lf-meta-args2 sn-addend else drop false then ;
\ fromExprAux: the layers taken off, their values added (mdata consumed
\ at each, Lean's consumeMData); fromExpr?: a value (b -1), else the
\ base and the sum when it is not 0, else none.
: sn-plus ( n m -- n+m ) 0 lf-meta-nat-fold lf-must ;
: sn-layer ( n b -- n' b' more? )
  lf-annot-strip dup sn-as-offset 0= if false exit then >r nip sn-plus r> true ;
: sn-nonzero ( b n -- b n true | false ) dup 0 lf-lit-u> if true else 2drop false then ;
: sn-nat-offset ( e -- b n true | false )
  dup lf-nat-value? if nip -1 swap true exit then
  0 sn-lit swap begin sn-layer 0= until swap sn-nonzero ;

\ ---- Builders (Nat.lean:177-214): R.{0} Nat inst x y for LE.le and
\ LT.lt, Eq.{1} Nat x y, x + y (mkAddNat), Lean's terms as they are made.
: sn-of-nat ( c-addr u l -- f ) lf-mk-const1 s" Nat" lf-mk-const0 lf-mk-app ;
: sn-app2 ( x y f -- e ) 2 swap lf-mk-apply ;
: sn-rel ( x y c-addr u c-addr2 u2 -- p )
  2>r lf-level-zero-node sn-of-nat 2r> lf-mk-const0 lf-mk-app sn-app2 ;
: sn-mk-le ( x y -- p ) s" LE.le" s" instLENat" sn-rel ;
: sn-mk-lt ( x y -- p ) s" LT.lt" s" instLTNat" sn-rel ;
: sn-mk-eq ( x y -- p )
  s" Eq" lf-level-zero-node lf-level-succ room-result lf-must sn-of-nat sn-app2 ;
: sn-add ( x y -- e ) lf-meta-nat-add lf-must ;
: sn-sub ( n m -- n-m ) 1 lf-meta-nat-fold lf-must ;

\ ---- A side of the comparison, one term: a value as it is; an offset
\ as b + toExpr n (mkAddNat), its base b, its value term toExpr n and n
\ read back. A value's base and value term are the side itself.
: sn-side ( t -- side true | false )
  dup sn-nat-offset 0= if drop false exit then
  over 0< if 2drop true exit then rot drop sn-expr sn-add true ;
: sn-sides ( x y -- sx sy true | false )
  swap sn-side 0= if drop false exit then swap sn-side 0= if drop false exit then true ;
: sn-bn ( side -- b n ) lf-meta-args2 lf-nat-value? drop ;   \ an offset's
: sn-b ( side -- b ) lf-meta-args2 drop ;                      \ an offset's
: sn-v ( side -- v ) dup lf-nat-value? if drop else lf-meta-args2 nip then ;
: sn-n ( side -- n ) sn-v lf-nat-value? drop ;
: sn-off? ( side -- flag ) lf-nat-value? dup if nip then 0= ;
: sn-nn ( sx sy -- sx sy nx ny ) over sn-n over sn-n ;
: sn-vv ( sx sy -- sx sy vx vy ) over sn-v over sn-v ;
\ The case: k = 2 xoff + yoff (x a value 1, y a value 2, both offsets
\ 3), branch a when xn ≤ yn (reduceEqDiff's x a value: yn ≤ xn).
: sn-k ( sx sy -- sx sy k ) over sn-off? 2 and over sn-off? 1 and + ;
: sn-le-a? ( s k -- s k a? ) >r sn-nn sn-ble? r> swap ;
: sn-eq-a? ( s k -- s k a? ) >r sn-nn r@ 1 = if swap then sn-ble? r> swap ;

\ ---- A case's parts (Nat.lean:225-355). The side condition p: ≤ or <
\ of the value terms, vx vy or vy vx, made into mkOfDecideEqTrue.
: sn-le-xy ( s -- s p ) sn-vv sn-mk-le ;
: sn-le-yx ( s -- s p ) sn-vv swap sn-mk-le ;
: sn-lt-xy ( s -- s p ) sn-vv sn-mk-lt ;
: sn-lt-yx ( s -- s p ) sn-vv swap sn-mk-lt ;
\ The lemma's arguments before the proof: x a value: x, yb, yo; y a
\ value: xb, xo, y; both offsets: xb, yb, xo, yo.
: sn-args1 ( sx sy -- x yb yo 3 ) dup sn-b swap sn-v 3 ;
: sn-args2 ( sx sy -- xb xo y 3 ) swap dup sn-b swap sn-v rot 3 ;
: sn-args3 ( sx sy -- xb yb xo yo 4 ) over sn-b over sn-b 2swap sn-v swap sn-v swap 4 ;
\ The result: True or False; else each side less the other's value m:
\ a value's toExpr (n - m), an offset's base, plus toExpr (n - m) when
\ n is the larger (the cases' xb, toExpr (yn - xn), yb + toExpr (yn -
\ xn), ...), visit; reduceEqDiff's False done.
: sn-rest ( n m -- e ) sn-sub sn-expr ;
: sn-more ( b n m -- r ) 2dup sn-ble? if 2drop else sn-rest sn-add then ;
: sn-res ( side m -- r )
  over lf-nat-value? if swap sn-rest nip else swap sn-bn rot sn-more then ;
: sn-results ( sx sy -- rx ry ) sn-nn >r sn-res swap r> sn-res swap ;
: sn-r-le ( s -- e' step ) sn-results sn-mk-le lf-simp-visit ;
: sn-r-eq ( s -- e' step ) sn-results sn-mk-eq lf-simp-visit ;
: sn-r-eq-yx ( s -- e' step ) sn-results swap sn-mk-eq lf-simp-visit ;
: sn-r-const ( s c-addr u -- e' ) 2swap 2drop lf-mk-const0 ;
: sn-r-true ( s -- e' step ) s" True" sn-r-const lf-simp-visit ;
: sn-r-false ( s -- e' step ) s" False" sn-r-const lf-simp-visit ;
: sn-r-false-done ( s -- e' step ) s" False" sn-r-const lf-simp-done ;

\ ---- The cases, a row each: arguments, side condition, result and the
\ lemma's name; six a table, two by case k (branch a, b).
32 constant sn-name-room
begin-structure /snc
  field: snc-args  field: snc-p  field: snc-r  sn-name-room +field snc-name
end-structure
: sn-name, ( c-addr u -- ) dup sn-name-room < 0= abort" sn-case, name too long" counted, ;
\ A row laid at HERE in its fields' order, the name padded to its room.
: sn-case, ( args p r "name" -- )
  here >r rot , swap , , parse-name sn-name, r> /snc + here - allot ;
: sn-index ( k a? -- offset ) 0= 1 and swap 1- 2* + /snc * ;
align here   \ reduceLTLE (313)
' sn-args1 ' sn-le-xy ' sn-r-true sn-case, Nat.Simproc.le_add_le
' sn-args1 ' sn-le-yx ' sn-r-le sn-case, Nat.Simproc.le_add_ge
' sn-args2 ' sn-le-xy ' sn-r-le sn-case, Nat.Simproc.add_le_le
' sn-args2 ' sn-lt-yx ' sn-r-false sn-case, Nat.Simproc.add_le_gt
' sn-args3 ' sn-le-xy ' sn-r-le sn-case, Nat.Simproc.add_le_add_le
' sn-args3 ' sn-le-yx ' sn-r-le sn-case, Nat.Simproc.add_le_add_ge
constant sn-le-rows
align here   \ reduceNatEqExpr (225)
' sn-args1 ' sn-le-yx ' sn-r-eq-yx sn-case, Nat.Simproc.eq_add_le
' sn-args1 ' sn-lt-xy ' sn-r-false-done sn-case, Nat.Simproc.eq_add_gt
' sn-args2 ' sn-le-xy ' sn-r-eq sn-case, Nat.Simproc.add_eq_le
' sn-args2 ' sn-lt-yx ' sn-r-false-done sn-case, Nat.Simproc.add_eq_gt
' sn-args3 ' sn-le-xy ' sn-r-eq sn-case, Nat.Simproc.add_eq_add_le
' sn-args3 ' sn-le-yx ' sn-r-eq sn-case, Nat.Simproc.add_eq_add_ge
constant sn-eq-rows
: sn-le-row ( s -- s row ) sn-k sn-le-a? sn-index sn-le-rows + ;
: sn-eq-row ( s -- s row ) sn-k sn-eq-a? sn-index sn-eq-rows + ;

\ ---- The case's result and proof parts, as Lean makes them before
\ applySimprocConst (216) or applyEqLemma (226) looks for the lemma:
\ found, the lemma on the arguments and mkOfDecideEqTrue (app-builder.fs)
\ of p; else continue.
: sn-lemma ( c-addr u -- f true | false )
  lfa-intern dup lf-menv-find? if drop 0 lf-mk-const-id true else drop false then ;
: sn-proof ( a1..an n p f -- h ) >r lf-mk-of-decide-eq-true swap 1+ r> lf-mk-apply ;
: sn-parts ( sx sy row -- e' step a1..an n p )
  >r 2dup r@ snc-r @ execute 2swap r@ snc-p @ execute r> snc-args @ swap >r execute r> ;
: sn-dropped ( e' step a1..an n p -- false ) drop ndrop 2drop false ;
: sn-try ( sx sy row -- e' h step true | false )
  dup >r sn-parts r> snc-name count sn-lemma if sn-proof swap true else sn-dropped then ;
: sn-fired ( e e' h step -- e' h step ) 2>r nip 2r> ;
: sn-case ( e xt -- e' h step )   \ xt ( s -- s row )
  >r dup lf-meta-args2 sn-sides 0= if r> drop lf-simp-pass exit then
  r> execute sn-try if sn-fired else lf-simp-pass then ;

\ ---- reduceLeDiff (reduceLTLE, 313-355) and reduceEqDiff (268,
\ reduceNatEqExpr 225-285): two values evalPropStep (decide's terms),
\ else the case's row.
: sn-le-diff ( e x -- e' h step )
  drop dup lf-meta-args2 sn-two if sn-ble? lf-simp-eval-prop exit then
  ['] sn-le-row sn-case ;
: sn-eq-diff ( e x -- e' h step )
  drop dup lf-meta-args2 sn-two if 7 sn-pred? lf-simp-eval-prop exit then
  ['] sn-eq-row sn-case ;

' sn-succ 0 1 false true lf-simproc: Nat.succ Nat.reduceSucc
' sn-bin 0 6 false true lf-simproc: HAdd.hAdd Nat.reduceAdd
' sn-bin 2 6 false true lf-simproc: HMul.hMul Nat.reduceMul
' sn-bin 1 6 false true lf-simproc: HSub.hSub Nat.reduceSub
' sn-bin 6 6 false true lf-simproc: HDiv.hDiv Nat.reduceDiv
' sn-bin 5 6 false true lf-simproc: HMod.hMod Nat.reduceMod
' sn-pow 3 6 false true lf-simproc: HPow.hPow Nat.reducePow
' sn-bin 4 2 false true lf-simproc: Nat.gcd Nat.reduceGcd
' sn-bin 9 6 false true lf-simproc: HAnd.hAnd Nat.reduceAnd
' sn-bin 11 6 false true lf-simproc: HXor.hXor Nat.reduceXor
' sn-bin 10 6 false true lf-simproc: HOr.hOr Nat.reduceOr
' sn-bin 12 6 false true lf-simproc: HShiftLeft.hShiftLeft Nat.reduceShiftLeft
' sn-bin 13 6 false true lf-simproc: HShiftRight.hShiftRight Nat.reduceShiftRight
' sn-lt 0 4 false false lf-simproc: LT.lt Nat.reduceLT
' sn-gt 0 4 false false lf-simproc: GT.gt Nat.reduceGT
' sn-bin 7 4 false true lf-simproc: BEq.beq Nat.reduceBEq
' sn-bne 7 4 false true lf-simproc: bne Nat.reduceBNe
' sn-le-diff 0 4 false false lf-simproc: LE.le Nat.reduceLeDiff
' sn-eq-diff 0 3 false false lf-simproc: Eq Nat.reduceEqDiff

base !   \ the BASE this file was loaded with
