\ Unit tests of src/rt/math.fs (group 9 of the runtime): Nat.powMod, Float.toString
\ (printf's "%f", ties to even), frexp, scaleB (subnormal rounding, big Ints), the math
\ functions made here (ceil, round, exp2, log2, cbrt) and the canonical NaN of to-bits.
include ../support/tester.fs
include ../support/checks.fs
require ../../src/rt/math.fs
lf-rt order+ lf-rt-private order+

: f# ( F: r -- ) ( -- u ) float-put ;
: text= ( s addr u -- flag ) rot dup >r string-text compare 0= r> dec ;
: tos ( u -- s ) float-to-string ;
: big ( -- x ) 2 box 70 box nat-pow ;

\ ---- Nat.powMod: m 0 is b ^ e, m 1 gives 0, a big exponent and modulus; all borrowed.
T{ 3 box 200 box 1000 box nat-powmod 2 box 10 box 0 box nat-powmod 5 box 3 box 1 box nat-powmod
   -> 1 box 1024 box 0 box }T
T{ 7 box 0 box 13 box nat-powmod 0 box 5 box 13 box nat-powmod -> 1 box 0 box }T
\ 3 ^ (2^70) mod (10^9 + 7), by Fermat: 3 ^ (2^70 mod (10^9 + 6)).
: fermat ( -- x ) big 1000000006 box nat-mod 3 box swap 1000000007 box nat-powmod ;
T{ 3 box big 1000000007 box nat-powmod fermat nat-eq -> true }T
: borrowed ( -- rc rc ) big big 2dup 3 box -rot nat-powmod drop rc@ swap rc@ ;
T{ borrowed -> 1 1 }T
T{ 2 box 100 box 2 box 200 box nat-pow nat-powmod 2 box 100 box nat-pow nat-eq -> true }T   \ below m
T{ big 1 box 7 box nat-powmod 2 box 70 box 7 box nat-powmod -> 2 box 2 box }T

\ ---- Float.toString: six decimals, half to even from the exact value, BASE ignored.
T{ 2.5e f# tos s" 2.500000" text= -1.5e f# tos s" -1.500000" text= -> true true }T
T{ 1e 128e f/ f# tos s" 0.007812" text= 3e 128e f/ f# tos s" 0.023438" text= -> true true }T
T{ 1e-7 f# tos s" 0.000000" text= -0e f# tos s" -0.000000" text= 0 tos s" 0.000000" text=
   -> true true true }T
T{ 1e 0e f/ f# tos s" inf" text= -1e 0e f/ f# tos s" -inf" text= -> true true }T
T{ 0e 0e f/ f# tos s" NaN" text= $7ff0 48 lshift 1+ tos s" NaN" text= -> true true }T
T{ 1e22 f# tos s" 10000000000000000000000.000000" text= -> true }T
T{ 1e300 f# tos dup string-len swap dec 1 tos s" 0.000000" text= -> 308 true }T
: hex-tos ( -- flag ) base @ hex 2.5e f# tos s" 2.500000" text= swap base ! ;
T{ hex-tos 1.5e f# float-to-float32 float32-to-string s" 1.500000" text= -> true true }T

\ ---- frexp: (m, e) with m in [0.5, 1) and a's sign; 0, infinities and NaN with e 0.
: parts ( p -- m e ) dup 0 ctor-get unbox-float over 1 ctor-get int-unbox rot dec ;
T{ 5e f# float-frexp parts -> 0.625e f# 3 }T
T{ -0.75e f# float-frexp parts 1 float-frexp parts -> -0.75e f# 0 0.5e f# -1073 }T
T{ -0e f# float-frexp parts 1e 0e f/ f# float-frexp parts -> -0e f# 0 1e 0e f/ f# 0 }T
T{ 5e f# float-to-float32 float32-frexp parts -> 0.625e f# float-to-float32 3 }T

\ ---- scaleB: exact, one rounding of a subnormal (half to even), big Ints.
T{ 1.5e f# 3 cell-to-int float-scaleb 1.5e f# -1 cell-to-int float-scaleb -> 12e f# 0.75e f# }T
T{ 3e f# -1075 cell-to-int float-scaleb 5e f# -1075 cell-to-int float-scaleb 7e f# -1075 cell-to-int
   float-scaleb -> 2 2 4 }T                           \ 1.5, 2.5, 3.5 smallest steps
T{ 1e f# -1074 cell-to-int float-scaleb 1e f# -1076 cell-to-int float-scaleb -> 1 0 }T
T{ 1e f# 1024 cell-to-int float-scaleb -1e f# 5000 cell-to-int float-scaleb
   -> 1e 0e f/ f# -1e 0e f/ f# }T
T{ -1.5e f# big nat-to-int float-scaleb 1.5e f# big nat-to-int int-neg float-scaleb
   0 big nat-to-int float-scaleb -> -1e 0e f/ f# 0 0 }T
T{ 0e 0e f/ f# big nat-to-int float-scaleb float-to-bits -> $7ff8 48 lshift }T
T{ 1.5e f# float-to-float32 2 cell-to-int float32-scaleb -> 6e f# float-to-float32 }T

\ ---- The math functions made here, and two of Gforth's.
T{ -0.5e f# ceil 0.5e f# ceil 2.5e f# round -2.5e f# round 0.49999999999999994e f# round
   -> -0e f# 1e f# 3e f# -3e f# 0 }T
T{ 8e f# log2 0.25e f# log2 -1e f# log2 float-to-bits 10e f# exp2 -> 3e f# -2e f# $7ff8 48 lshift
   1024e f# }T
T{ 27e f# cbrt -8e f# cbrt 0 cbrt -0e f# cbrt -> 3e f# -2e f# 0 -0e f# }T
T{ -0e f# fabs 1.7e f# floor 1e f# 0e f# atan2 2e f# 10e f# pow -> 0 1e f# pi 2e f/ f# 1024e f# }T
T{ -1.5e f# float-to-float32 floorf -> -2e f# float-to-float32 }T

\ ---- to-bits and of-bits: every NaN as the one quiet NaN.
T{ 0e 0e f/ f# float-to-bits $7ff0 48 lshift 5 + float-of-bits -> $7ff8 48 lshift $7ff8 48 lshift }T
T{ $ffc00001 float32-of-bits $7f800000 float32-of-bits -> $7fc00000 $7f800000 }T
\ Interfaces: the return stack stays balanced.
T{ 2.5e f# ' float-to-string rs-checked s" 2.500000" text= -> true }T
cr .( src/rt/math.fs: all tests passed) cr
bye
