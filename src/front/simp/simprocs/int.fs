\ Lean 4.35.0's Int simprocs on literals (simp batch 3, task A2; src/
\ lean/Lean/Meta/Tactic/Simp/BuiltinSimprocs/Int.lean), laid on the Int
\ row of num/lit-values.fs's table by simprocs/fixed.fs's words: fromExpr?
\ is getIntValue?, toExpr Int's (an OfNat.ofNat, or the Neg.neg of one).
\ - reduceNeg (58), reduceAdd, reduceMul, reduceSub, reduceDiv, reduceMod
\   (74-82: /, % are Int.ediv, Int.emod), reduceLT ... reduceNe (106-116,
\   evalPropStep), reduceBEq, reduceBNe (118-120): fixed.fs's members.
\ - reduceBmod (94, reduceBinIntNatOp): Int.bmod x m, x an Int value, m a
\   Nat value (getNatValue?).
\ - reducePow (97): a ^ b, a an Int value, b a Nat value at most
\   exponentiation.threshold (256, checkExponent; front/reduce-nat.fs's
\   rn-threshold), else continue.
\ - reduceAbs, reduceToNat (128-130, reduceNatCore): mkNatLit of natAbs
\   or toNat; reduceNegSucc (133): -(a + 1); reduceOfNat (139): a, both
\   of a Nat value (getNatValue?).
\ Not ported (simprocs/guards.fs's rows): reduceTDiv, reduceTMod,
\ reduceFDiv, reduceFMod, reduceBdiv (lib/bigint.fs has no tdiv, fdiv or
\ bdiv), reduceDvd (matchesInstance), reduceNatCast and reduceNatCast'
\ (the instance test). Untrusted, as fixed.fs; no state but its rows.
\ Loads in decimal whatever BASE is, then restores it.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ../../../lib/lib.fs
require ../../../lib/bigint.fs
require ../../reduce-nat.fs
require ../../num/lit-values.fs
require ../types.fs
require ./fixed.fs

\ ---- Operations (the second value a Nat's, a bignum to bigint.fs).
: si-bmod ( i j arena -- k outcome ) >r bigint-magnitude r> bigint-bmod ;
: si-pow ( i j arena -- k outcome ) >r bigint-magnitude r> bigint-pow ;
: si-neg-succ ( i arena -- k outcome ) >r -1 r@ n>bigint lf-must swap r> bigint- ;
\ checkExponent: an exponent at most the threshold.
: si-small? ( j -- flag ) bigint>n if rn-threshold > 0= else false then ;
: si-pow? ( e rec arena -- i j true | false )
  sf-int-nat? dup if drop dup si-small? dup 0= if nip nip then then ;

align here
' si-bmod 0 0 ' sf-run ' sf-int-nat? ' sf-op-done 2 true sf-e: .bmod .reduceBmod
' si-pow 0 0 ' sf-run ' si-pow? ' sf-op-done 6 true sf-e: HPow.hPow .reducePow
' sf-same 0 0 ' sf-run ' sf-arg? ' sf-nat-done 1 true sf-e: .natAbs .reduceAbs
' sf-clamp 0 0 ' sf-run ' sf-arg? ' sf-nat-done 1 true sf-e: .toNat .reduceToNat
' si-neg-succ 0 0 ' sf-run ' sf-nat-arg? ' sf-op-done 1 true
sf-e: .negSucc .reduceNegSucc
sf-end constant si-int
sf-int-row sf-common sf-shared sf-euclid sf-shared sf-negation sf-shared
sf-of-nat sf-shared si-int sf-declare

base !   \ the BASE this file was loaded with
