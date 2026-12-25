\ Unit tests of src/rt/nat.fs (group 4 of the runtime): Nat and Int, their fast paths and
\ inline forms, the big paths and their normalised results, Lean's edge cases (sub, / 0,
\ % 0, shifts, pow, log2), the panics, decimal text in and out, conversions, counts and
\ heartbeats, the arena's growth. tests/rt/lean-values.txt holds pinned Lean's own values.
include ../support/tester.fs
include ../support/checks.fs
require ../support/capture.fs
require ../../src/rt/nat.fs
lf-rt order+ lf-rt-private order+

\ A Nat or Int from decimal text, and whether x's decimal text is the given one.
: n# ( "digits" -- x ) parse-name cstr-to-nat ;
: i# ( "digits" -- x ) parse-name cstr-to-int ;
: nat? ( x "digits" -- flag ) nat>decimal parse-name compare 0= ;
: int? ( x "digits" -- flag ) int>decimal parse-name compare 0= ;
: big? ( x -- flag ) scalar? 0= ;
\ The THROW code of a two-argument word that must refuse; CATCH leaves two cells behind.
: refused ( x y xt -- code ) catch >r 2drop r> ;

\ ---- Nat: the fast paths, their edges, and the switch to mpz objects.
T{ 3 box 4 box nat-add 10 box 4 box nat-sub 3 box 4 box nat-sub -> 7 box 6 box 0 box }T
T{ max-small box 0 box nat-add max-small box = -> true }T
T{ max-small box 1 box nat-add dup big? swap nat? 9223372036854775808 -> true true }T
T{ max-small box dup nat-add nat? 18446744073709551614 -> true }T
\ The fast paths' own edges: the last sum that is a scalar and the first that is not, a
\ difference of 0 and of 1, one below 0.
T{ max-small 1- box 1 box nat-add max-small box = max-small 1- box 2 box nat-add scalar?
   -> true false }T
T{ 1 box max-small box nat-add nat? 9223372036854775808 0 box dup nat-add -> true 0 box }T
T{ max-small box dup nat-sub max-small box max-small 1- box nat-sub -> 0 box 1 box }T
T{ max-small box 0 box nat-sub 0 box max-small box nat-sub -> max-small box 0 box }T
T{ 6 box 7 box nat-mul 1 32 lshift box dup nat-mul nat? 18446744073709551616 -> 42 box true }T
T{ 1 31 lshift box 1 32 lshift box nat-mul dup big? swap nat? 9223372036854775808 -> true true }T
T{ 1 30 lshift box 1 32 lshift box nat-mul dup big? swap unbox -> false 1 62 lshift }T
T{ 17 box 5 box nat-div 17 box 5 box nat-mod 17 box 0 box nat-div 17 box 0 box nat-mod
   -> 3 box 2 box 0 box 17 box }T
T{ 5 box nat-succ 5 box nat-pred 0 box nat-pred -> 6 box 4 box 0 box }T
\ The big paths: results that fit again are scalars (normalised).
n# 18446744073709551616 constant two64
T{ two64 two64 nat-sub two64 1 box nat-sub dup big? swap nat-low-bits -> 0 box true -1 }T
T{ two64 two64 nat-mul nat? 340282366920938463463374607431768211456 -> true }T
T{ two64 two64 nat-mul two64 nat-div two64 nat-dec-eq -> 1 }T
T{ two64 3 box nat-mod two64 0 box nat-mod two64 nat-dec-eq two64 0 box nat-div -> 1 box 1 0 box }T
T{ 7 box two64 nat-sub 7 box two64 nat-div 7 box two64 nat-mod -> 0 box 0 box 7 box }T
\ Comparisons: u8 results, every order of scalar and mpz.
T{ 3 box 4 box nat-dec-lt 4 box 3 box nat-dec-lt 4 box 4 box nat-dec-le 5 box 4 box nat-dec-le
   -> 1 0 1 0 }T
T{ 3 box two64 nat-dec-lt two64 3 box nat-dec-lt two64 two64 nat-dec-le two64 3 box nat-dec-eq
   -> 1 0 1 0 }T
T{ two64 two64 nat-eq two64 3 box nat-ne 3 box 3 box nat-lt 3 box 3 box nat-le -> true true false true }T
T{ 4 box 4 box nat-deceq 4 box 5 box nat-declt -> 1 1 }T
\ Bit operations, small and big.
T{ 12 box 10 box nat-land 12 box 10 box nat-lor 12 box 10 box nat-lxor -> 8 box 14 box 6 box }T
T{ two64 1 box nat-lor nat? 18446744073709551617 two64 1 box nat-land two64 two64 nat-lxor
   -> true 0 box 0 box }T
\ Shifts: below and above 64 on scalars, into and out of mpz objects; 0 shifted left is 0.
T{ 1 box 3 box nat-shiftl 40 box 3 box nat-shiftr 40 box 64 box nat-shiftr 40 box 200 box nat-shiftr
   -> 8 box 5 box 0 box 0 box }T
T{ 1 box 64 box nat-shiftl two64 nat-dec-eq two64 64 box nat-shiftr two64 65 box nat-shiftr
   -> 1 1 box 0 box }T
T{ 0 box two64 nat-shiftl two64 two64 nat-shiftr -> 0 box 0 box }T
\ An exponent above 2^32-1: Lean panics, except where the result is 0 or 1.
: big-shift ( -- x ) 1 32 lshift box ;
T{ two64 big-shift nat-shiftr 1 box big-shift nat-shiftr -> 0 box 0 box }T
T{ 1 box big-shift ' nat-shiftl refused 1 box two64 ' nat-shiftl refused
   -> rt-internal-panic rt-internal-panic }T
T{ 0 box two64 nat-pow 1 box two64 nat-pow 0 box big-shift nat-pow -> 0 box 1 box 0 box }T
T{ 2 box big-shift ' nat-pow refused 2 box two64 ' nat-pow refused
   -> rt-internal-panic rt-internal-panic }T
T{ 2 box 10 box nat-pow 0 box 0 box nat-pow 2 box 64 box nat-pow two64 nat-dec-eq -> 1024 box 1 box 1 }T
T{ 3 box 100 box nat-pow nat? 515377520732011331036461129765621272702107522001 -> true }T
\ log2 and gcd, with gcd(0, 0) = 0 and gcd(a, 0) = a.
T{ 0 box nat-log2 1 box nat-log2 1024 box nat-log2 1023 box nat-log2 two64 nat-log2
   -> 0 box 0 box 10 box 9 box 64 box }T
T{ 12 box 18 box nat-gcd 0 box 0 box nat-gcd 7 box 0 box nat-gcd two64 6 box nat-gcd
   -> 6 box 0 box 7 box 2 box }T
\ Decimal text in and out, leading zeros, and text that is not digits.
T{ s" 000123" cstr-to-nat s" 0" cstr-to-nat 0 box nat? 0 -> 123 box 0 box true }T
T{ s" 12a" ' cstr-to-nat refused s" -3" ' cstr-to-nat refused -> rt-arena-fault rt-arena-fault }T
T{ max-small box nat? 9223372036854775807 n# 9223372036854775808 big? -> true true }T
T{ -1 cell-to-nat nat? 18446744073709551615 -1 cell-to-nat nat-low-bits -> true -1 }T
\ A Nat of its limbs, the lowest first: none, one that is boxed or not, two and three.
create limbs 7 , 5 , 1 ,
T{ limbs 0 limbs>nat limbs 1 limbs>nat -> 0 box 7 box }T
T{ limbs 2 limbs>nat nat? 92233720368547758087 limbs 3 limbs>nat nat? 340282366920938463555608327800315969543 -> true true }T
T{ -1 limbs ! limbs 1 limbs>nat nat? 18446744073709551615 -> true }T

\ ---- Int: the scalar range, its edges, T-division and Euclidean division.
T{ 5 cell-to-int -5 cell-to-int int-add 2147483647 cell-to-int dup scalar? swap int? 2147483647
   -> 0 cell-to-int true true }T
T{ 2147483647 cell-to-int 1 cell-to-int int-add dup big? swap int? 2147483648 -> true true }T
T{ -2147483648 cell-to-int dup scalar? swap int-neg dup big? swap int? 2147483648
   -> true true true }T
T{ -2147483648 cell-to-int -1 cell-to-int int-sub int? -2147483647 -> true }T
T{ 65536 cell-to-int dup int-mul int? 4294967296 -> true }T
\ Int.div, Int.mod: toward zero; by 0, 0 and the dividend.
: ii ( a b -- x y ) cell-to-int swap cell-to-int swap ;
: dm ( a b -- q r ) ii 2dup int-div int-unbox >r int-mod int-unbox r> swap ;
T{ 7 2 dm -7 2 dm 7 -2 dm -7 -2 dm -> 3 1 -3 -1 -3 1 3 -1 }T
T{ 7 0 dm -2147483648 -1 ii int-div int? 2147483648 -> 0 7 true }T
\ Int.ediv, Int.emod: the remainder never negative.
: em ( a b -- q r ) ii 2dup int-ediv int-unbox >r int-emod int-unbox r> swap ;
T{ 7 2 em -7 2 em 7 -2 em -7 -2 em -> 3 1 -4 1 -3 1 4 1 }T
T{ -7 0 em -6 3 em -6 -3 em -> 0 -7 -2 0 2 0 }T
\ The same on mpz objects (bigint.fs).
T{ i# -123456789012345678901234567890 dup 7 cell-to-int int-emod swap 7 cell-to-int int-mod
   int-unbox swap int-unbox -> 0 0 }T
T{ i# -18446744073709551617 i# 18446744073709551616 2dup int-div int-unbox -rot int-mod int-unbox
   -> -1 -1 }T
T{ i# -18446744073709551617 i# 18446744073709551616 2dup int-ediv int-unbox -rot int-emod
   int? 18446744073709551615 -> -2 true }T
T{ i# -18446744073709551617 0 cell-to-int 2dup int-div -rot int-mod
   int? -18446744073709551617 -> 0 cell-to-int true }T
\ Comparisons across scalars and mpz objects, signs included.
T{ -3 4 ii int-lt -3 4 ii int-le 4 -3 ii int-lt -3 -3 ii int-eq -> true true false true }T
T{ i# -99999999999999999999 -5 cell-to-int int-dec-lt i# 99999999999999999999 dup int-dec-le
   -> 1 1 }T
T{ -1 cell-to-int int-dec-nonneg 0 cell-to-int int-dec-nonneg i# -99999999999999999999
   int-dec-nonneg i# 99999999999999999999 int-dec-nonneg -> 0 1 0 1 }T
T{ 3 4 ii int-ne 3 3 ii int-dec-eq -> true 1 }T
\ Conversions: Nat to Int and back, |i|, -(n+1); 0 for a negative Int.
T{ 5 box nat-to-int int-unbox 2147483648 box nat-to-int dup big? swap int? 2147483648 -> 5 true true }T
T{ two64 dup inc nat-to-int int-to-nat nat? 18446744073709551616 -5 cell-to-int int-to-nat -> true 0 box }T
T{ i# 9223372036854775807 int-to-nat max-small box = -> true }T
T{ -7 cell-to-int nat-abs i# -18446744073709551616 nat-abs nat? 18446744073709551616 -> 7 box true }T
T{ 4 box int-neg-succ-of-nat int-unbox 2147483647 box int-neg-succ-of-nat int? -2147483648 -> -5 true }T
T{ s" -0" cstr-to-int s" 1x" ' cstr-to-int refused int-to-int int-unbox -> 0 cell-to-int rt-arena-fault }T

\ ---- Objects: each mpz result is a new small object, one heartbeat, freed by dec.
T{ heartbeats@ two64 two64 nat-add heartbeats@ rot - swap dup rc@ swap dec -> 1 1 }T
T{ heartbeats@ 3 box 4 box nat-add drop heartbeats@ swap - -> 0 }T
T{ two64 dup ptr-tag swap mpz-sign @ i# -18446744073709551616 mpz-sign @ -> tag-mpz 1 -1 }T
\ The arena grows for a result beyond its 1 MiB, and stays usable.
T{ 3 box 2000000 box nat-pow dec arena-bytes @ 1 20 lshift u> 3 box 4 box nat-big-add -> true 7 box }T
T{ 7 box nat-log2 3 box 2000000 box nat-pow nat-log2 -> 2 box 3169925 box }T

\ ---- Inline forms equal their reference definitions (tests/rt/inline.fs covers every one).
: add-inline ( x y -- z ) [ lf-rt-inline order+ ] nat-add [ order- ] ;
T{ max-small box 1 box add-inline nat? 9223372036854775808 3 box 4 box add-inline -> true 7 box }T
\ Checking variant off: rt-checking is false here (tests/rt/checking.fs loads it on).
T{ rt-checking -> false }T
\ Interfaces: the return stack stays balanced.
T{ two64 two64 ' nat-add rs-checked nat? 36893488147419103232 -> true }T

\ ---- Branch coverage round (S1c): limbs, exact division, huge right shifts, decimal text and a small arena.
\ nat-limbs: a scalar is one limb; 2^64 and 2^128 are two and three.
T{ 5 box nat-limbs two64 nat-limbs two64 two64 nat-mul nat-limbs -> 1 2 3 }T
\ lean_nat_div_exact and lean_int_div_exact: the quotient of a multiple (scalars and mpz objects).
T{ 12 box 4 box nat-div-exact two64 two64 nat-mul two64 nat-div-exact two64 nat-dec-eq -> 3 box 1 }T
T{ -12 4 ii int-div-exact int-unbox i# -340282366920938463463374607431768211456 i# 18446744073709551616
   int-div-exact int? -18446744073709551616 -> -3 true }T
\ A big Nat shifted right by a scalar above 2^32-1 (2^33 here) is 0; shifting 0 left is 0 whatever the shift.
T{ two64 1 33 lshift box nat-shiftr 0 box two64 nat-shiftl -> 0 box 0 box }T
\ Shifting a scalar left by 1 and a big one by 3: the fall-through of the huge test.
T{ 5 box 1 box nat-shiftl two64 3 box nat-shiftl nat? 147573952589676412928 -> 10 box true }T
\ Decimal text through an arena too small for it: every conversion asks for room and runs again.
: tiny-arena ( -- ) arena-free 16 arena-new ;
tiny-arena
T{ n# 123456789012345678901234567890123456789012345678901234567890 dup nat>decimal nip swap dec -> 60 }T
tiny-arena
T{ i# -123456789012345678901234567890123456789012345678901234567890 dup int>decimal nip swap dec -> 61 }T
tiny-arena
T{ n# 123456789012345678901234567890123456789012345678901234567890 nat? 123456789012345678901234567890123456789012345678901234567890 -> true }T
tiny-arena
T{ i# -123456789012345678901234567890123456789012345678901234567890 int? -123456789012345678901234567890123456789012345678901234567890 -> true }T
tiny-arena
T{ two64 two64 nat-mul nat-limbs -> 3 }T
\ .nat prints the decimal text and a space.
: printed ( x -- addr u ) ['] .nat >string-execute ;
T{ two64 printed s" 18446744073709551616 " compare 7 box printed s" 7 " compare -> 0 0 }T
cr .( src/rt/nat.fs: all tests passed) cr
bye
