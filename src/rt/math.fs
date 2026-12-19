\ The runtime's number gaps (lean.h of Lean 4.35.0, 1807 and 3076-3085; src/runtime/
\ object.cpp 1629-1641 and 1922-2010; Init/Data/Float.lean, Float32.lean): Nat.powMod,
\ Float.toString, frexp, scaleB and the C math functions Float's operations are bound to.
\ Group 9 of the runtime (docs/development/RUNTIME.md). Untrusted.
\
\ nat-powmod is lean_nat_powmod: b ^ e % m by squaring (b ^ e when m is 0, as nat-pow).
\ float-to-string is std::to_string, printf's "%f" (not the shortest round trip): six
\ decimals, rounded half to even from the exact binary value ("0.007812" for 1/128),
\ "inf", "-inf", "NaN" for every NaN, "-0.000000". float-frexp gives Lean's pair
\ (Float x Int), the exponent 0 for zero, infinities and NaN; float-scaleb is scalbn,
\ exact up to its one rounding of a subnormal result (a big Int: 0, or a times infinity).
\ Float32's: through Float, which holds every Float32 exactly. The C functions (sin, cos,
\ ..., pow, atan2; the f-suffixed Float32 ones) take their Lean extern names and compute
\ with Gforth's float words, which call the C library for most of them; ceil, round,
\ exp2, log2 and cbrt, which Gforth lacks, are made of others here, and can differ from
\ C's in the last bit. Not here: fma and fmaf (Gforth has no fused multiply-add);
\ Int's bit operations and Float.ofScientific are Lean code (part P2) on these words.
\
\ State: none beyond Gforth's pictured-number buffer. Requires nat.fs, ctor.fs, float.fs
\ and string.fs; cells of 64 bits. Example: 3 ^ 200 % 1000, Float.toString of 2.5.
\   3 box 200 box 1000 box nat-powmod unbox .   \ prints: 1
\   2.5e float-put float-to-string string-text type   \ prints: 2.500000

base @ decimal
require ./nat.fs
require ./ctor.fs
require ./float.fs
require ./string.fs

rt-open
\ ---- Nat.powMod: square and multiply over e's bits, every step's old values freed. The
\ state is ( r base m e ): the result, b squared at each bit, the modulus, e shifted down.
: mulmod ( x y m -- z ) >r nat-mul dup r> nat-mod swap dec ;
: times-base ( r base m -- r' base m ) >r 2dup r@ mulmod rot dec swap r> ;
: square-base ( base m -- base' m ) >r dup dup r@ mulmod swap dec r> ;
: halve ( e -- e' ) dup 1 box nat-shiftr swap dec ;
: powmod-step ( r base m e -- r' base' m e' )
  >r r@ nat-low-bits 1 and if times-base then square-base r> halve ;
\ r = 1 mod m and base = b mod m; e counted up, as each step counts its old e down.
: powmod-start ( b e m -- r base m e )
  rot over nat-mod >r 1 box over nat-mod r> 2swap swap dup inc ;
lf-rt set-current
\ lean_nat_powmod (borrows b, e, m).
: nat-powmod ( b e m -- r )
  dup 0 box = if drop nat-pow exit then
  powmod-start begin dup 0 box <> while powmod-step repeat 2drop dec ;

lf-rt-private set-current
\ ---- A Float's parts: |x| = m * 2^e with m below 2^53 (e -1074 for a subnormal).
1 52 lshift constant hidden-bit
hidden-bit 1- constant frac-mask
1 63 lshift constant sign-mask
: biased ( bits -- n ) 52 rshift 2047 and ;
: float-split ( bits -- m e )
  dup biased swap frac-mask and swap
  ?dup if 1075 - swap hidden-bit or swap else -1074 then ;
: finite-nonzero? ( bits -- flag ) dup biased 2047 <> swap sign-mask invert and 0<> and ;
: normalize ( m e -- m' e' ) begin over hidden-bit and 0= while 1- swap 2* swap repeat ;
\ A double-cell shifted right k places, rounded half to even: b the last bit shifted out,
\ s whether any bit below it was set (the double-cells here stay below 2^127).
: shift-out ( s b ud -- s' b' ud' ) 2swap or 2 pick 1 and 2swap d2/ ;
: round-even ( s b ud -- ud' ) 2swap swap 3 pick 1 and or and if 1 0 d+ then ;
: ud-round-shift ( ud k -- ud' ) >r 0 0 2swap r> 0 ?do shift-out loop round-even ;

\ ---- scalbn: m * 2^e put together again, rounded once when the result is subnormal.
: subnormal ( m be -- bits ) 1 swap - 55 min 0 swap ud-round-shift drop ;
: compose ( sign m e -- bits )
  normalize 1075 + dup 2047 >= if 2drop 2047 52 lshift or exit then
  dup 1 < if subnormal or exit then 52 lshift swap frac-mask and or or ;
: scalbn ( bits n -- bits' )
  over finite-nonzero? 0= if drop exit then
  >r dup sign-mask and swap float-split r> + compose ;
lf-rt set-current
\ lean_float_scaleb (borrows the Int b) and lean_float32_scaleb.
: float-scaleb ( a b -- c )
  dup scalar? if int-unbox scalbn exit then
  dup 0 box int-lt 2 pick float-get 0e f= or if 2drop 0 exit then
  drop float-get 1e 0e f/ f* float-put ;
: float32-scaleb ( a b -- c ) swap float32-to-float swap float-scaleb float-to-float32 ;

\ lean_float_frexp: (mantissa in [0.5, 1) with a's sign, exponent), as a pair.
lf-rt-private set-current
: frexp-parts ( bits -- bits' e )
  dup sign-mask and swap float-split normalize 53 + >r
  frac-mask and or 1022 52 lshift or r> ;
: pair ( a b -- p ) 0 ctor-2 ;
lf-rt set-current
: float-frexp ( a -- p )
  dup finite-nonzero? if frexp-parts else 0 then cell-to-int swap box-float swap pair ;
: float32-frexp ( a -- p )
  float32-to-float float-frexp dup 0 ctor-get dup unbox-float float-to-float32 box-float32
  swap dec over 0 rot ctor-set ;

\ ---- Float.toString: std::to_string, "%f".
lf-rt-private set-current
: append-text ( s addr u -- s' ) mk-ascii-string-unchecked tuck string-append swap dec ;
: sign-string ( bits -- s ) 0< if s" -" else s" " then mk-ascii-string-unchecked ;
\ An integer x (e >= 0): its digits and ".000000".
: integer-text ( s m e -- s' )
  swap cell-to-nat tuck swap box nat-shiftl swap dec
  dup nat>decimal 2>r swap 2r> append-text swap dec s" .000000" append-text ;
\ A fraction (e < 0): round(m * 10^6 / 2^-e), then six digits after the point.
\ The digits of ud with a point before the last six, in decimal whatever BASE is.
: point-six ( ud -- addr u )
  base @ >r decimal <# 6 0 do # loop [char] . hold #s #> r> base ! ;
: fraction-text ( s m e -- s' )
  negate >r 1000000 um* r> ud-round-shift point-six append-text ;
: finite-string ( bits -- s )
  dup sign-string swap sign-mask invert and float-split
  dup 0< if fraction-text else integer-text then ;
lf-rt set-current
: float-to-string ( a -- s )
  dup biased 2047 <> if finite-string exit then
  dup frac-mask and if drop s" NaN" else 0< if s" -inf" else s" inf" then then
  mk-ascii-string-unchecked ;
: float32-to-string ( a -- s ) float32-to-float float-to-string ;

\ ---- The C math functions (Float.sin is extern "sin", Float32.sin "sinf", ...).
lf-rt-private set-current
: ceil-r ( F: r -- r' ) fnegate floor fnegate ;
\ C's round: half away from zero (Gforth's fround is half to even).
: round-r ( F: r -- r' )
  fdup ftrunc fswap fover f- fdup fabs 0.5e f< if fdrop exit then
  f0< if 1e f- else 1e f+ then ;
: exp2-r ( F: r -- r' ) 2e fswap f** ;
\ log2 of x = f * 2^k (f in [1, 2)): k + ln f / ln 2, exact at powers of two.
: log2-r ( F: r -- r' )
  fdup float-put dup finite-nonzero? over 0> and 0= if drop fln 2e fln f/ exit then
  fdrop frexp-parts 1- s>f frac-mask and 1023 52 lshift or float-get fln 2e fln f/ f+ ;
\ cbrt: pow's estimate, one Newton step; 0, infinities and NaN as they are.
: newton ( F: x y -- y' ) fdup fdup f* fover f* frot f- fover fdup f* 3e f* f/ f- ;
: cbrt-r ( F: r -- r' )
  fdup fdup f- 0e f= fdup 0e f= 0= and 0= if exit then
  fdup f0< fabs fdup 1e 3e f/ f** fover fswap newton fswap fdrop if fnegate then ;
\ NAME on Float and NAMEf on Float32, computed by the float word WORD.
\ NAMEf first: NAME may be the float word's own name (floor, fabs).
: unary ( name u word u -- )
  gen-names s" : ~f ( a -- b ) float32-get ^ float32-put ;" gen
  s" : ~ ( a -- b ) float-get ^ float-put ;" gen ;
: binary ( name u word u -- )
  gen-names s" : ~f ( a b -- c ) swap float32-get float32-get ^ float32-put ;" gen
  s" : ~ ( a b -- c ) swap float-get float-get ^ float-put ;" gen ;
lf-rt set-current
s" sin" s" fsin" unary  s" cos" s" fcos" unary  s" tan" s" ftan" unary
s" asin" s" fasin" unary  s" acos" s" facos" unary  s" atan" s" fatan" unary
s" sinh" s" fsinh" unary  s" cosh" s" fcosh" unary  s" tanh" s" ftanh" unary
s" asinh" s" fasinh" unary  s" acosh" s" facosh" unary  s" atanh" s" fatanh" unary
s" exp" s" fexp" unary  s" exp2" s" exp2-r" unary  s" log" s" fln" unary
s" log2" s" log2-r" unary  s" log10" s" flog" unary  s" sqrt" s" fsqrt" unary
s" cbrt" s" cbrt-r" unary  s" ceil" s" ceil-r" unary  s" round" s" round-r" unary
s" atan2" s" fatan2" binary  s" pow" s" f**" binary
\ Last: these two names are Gforth's float words too, which the definitions above use.
s" floor" s" floor" unary  s" fabs" s" fabs" unary

rt-close
base !
