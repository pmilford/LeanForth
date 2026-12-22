\ Unit tests of src/rt/fixed.fs and src/rt/float.fs (group 5 of the runtime): the ten
\ integer families of one table, their wrapping, division, shifts, comparisons and
\ conversions, Bool and Char, Float and Float32 with their saturating conversions.
\ tests/rt/lean-values.txt holds pinned Lean's own values of many of them.
include ../support/tester.fs
include ../support/checks.fs
require ../support/capture.fs
require ../../src/rt/float.fs
lf-rt order+ lf-rt-private order+

\ ---- Every family: constants, wrapping at its width.
T{ uint8-bits uint16-bits uint32-bits uint64-bits usize-bits -> 8 16 32 64 64 }T
T{ int8-bits int16-bits int32-bits int64-bits isize-bits -> 8 16 32 64 64 }T
T{ uint8-mask uint16-mask uint32-mask uint64-mask int8-bias int64-bias
   -> 255 65535 1 32 lshift 1- -1 128 1 63 lshift }T
T{ 255 1 uint8-add 65535 1 uint16-add uint32-mask 1 uint32-add -1 1 uint64-add -1 1 usize-add
   -> 0 0 0 0 0 }T
T{ 0 1 uint8-sub 0 1 uint16-sub 0 1 uint32-sub 0 1 uint64-sub -> 255 65535 uint32-mask -1 }T
T{ 16 16 uint8-mul 256 256 uint16-mul 65536 65536 uint32-mul 1 32 lshift dup uint64-mul
   -> 0 0 0 0 }T
T{ 127 1 int8-add 32767 1 int16-add int32-bias 1- 1 int32-add -> 128 32768 int32-bias }T
T{ 0 1 int8-sub 0 1 int16-sub 0 1 int32-sub 0 1 int64-sub 0 1 isize-sub
   -> 255 65535 uint32-mask -1 -1 }T
\ Division: x / 0 = 0, x % 0 = x; signed toward zero; MIN / -1 = MIN, MIN % -1 = 0.
T{ 7 0 uint8-div 7 0 uint8-mod 200 7 uint8-div 200 7 uint8-mod -1 0 uint64-mod -> 0 7 28 4 -1 }T
T{ -7 int8-wrap 2 int8-div int8-sext -7 int8-wrap 2 int8-mod int8-sext 7 0 int8-div 7 0 int8-mod
   -> -3 -1 0 7 }T
T{ 128 255 int8-div 128 255 int8-mod int64-bias -1 int64-div int64-bias -1 int64-mod
   -> 128 0 int64-bias 0 }T
T{ int32-bias -1 uint32-mask and int32-div 7 int32-wrap -2 int32-wrap int32-div int32-sext
   -> int32-bias -3 }T
T{ -9 isize-wrap 4 isize-div -9 isize-wrap 4 isize-mod -> -2 -1 }T
\ Shifts: the amount mod the width; signed right shifts are arithmetic.
T{ 1 9 uint8-shift-left 128 9 uint8-shift-right 1 65 uint64-shift-left 1 64 uint64-shift-left
   -> 2 64 2 1 }T
T{ 128 1 int8-shift-right 128 7 int8-shift-right 64 1 int8-shift-right 1 255 int8-shift-left
   -> 192 255 32 128 }T
T{ -8 1 int64-shift-right -1 63 int64-shift-left -> -4 int64-bias }T
\ Bit operations, complement, neg, abs, log2.
T{ $f0 $3c uint8-land $f0 $3c uint8-lor $f0 $3c uint8-xor 0 uint8-complement 1 uint16-neg
   -> $30 $fc $cc 255 65535 }T
T{ 0 int8-complement 128 int8-abs 255 int8-abs 5 int8-abs 0 int32-neg -> 255 128 1 5 0 }T
T{ 0 uint8-log2 1 uint8-log2 255 uint8-log2 -1 uint64-log2 1000 uint16-log2 -> 0 0 7 63 9 }T
\ Comparisons: 0 or 1; signed by value, unsigned by pattern.
T{ 1 255 uint8-dec-lt 255 1 int8-dec-lt 1 255 int8-dec-lt 5 5 int8-dec-le 128 127 int8-dec-le
   -> 1 1 0 1 1 }T
T{ 3 3 uint32-dec-eq 3 4 int16-dec-eq -1 0 uint64-dec-le -1 0 int64-dec-le -> 1 0 0 1 }T
\ Conversions between widths: zero- or sign-extended, truncated.
T{ 255 uint8-to-uint16 65535 uint16-to-uint8 -1 uint64-to-uint32 -1 usize-to-uint8 7 uint8-to-usize
   -> 255 255 uint32-mask 255 7 }T
T{ 128 int8-to-int16 128 int8-to-int64 $1234 int16-to-int8 -1 int64-to-int32 255 int8-to-isize
   -> $ff80 -128 $34 uint32-mask -1 }T
\ To and from Nat and Int: low bits in, values out.
T{ 300 box uint8-of-nat s" 18446744073709551617" cstr-to-nat dup uint64-of-nat swap uint8-of-nat
   -> 44 1 1 }T
T{ -1 uint64-to-nat nat>decimal s" 18446744073709551615" compare 255 uint8-to-nat -> 0 255 box }T
T{ 255 int8-to-int int>decimal s" -1" compare int64-bias int64-to-int int>decimal
   s" -9223372036854775808" compare -> 0 0 }T
T{ -1 cell-to-int int8-of-int s" -18446744073709551615" cstr-to-int int16-of-int 300 box int8-of-nat
   -> 255 1 44 }T
T{ s" 18446744073709551617" cstr-to-nat dup inc dup uint8-of-nat-mk swap rc@ -> 1 1 }T
\ Bool to every width: 0 and 1 kept.
T{ 1 bool-to-uint8 1 bool-to-int64 0 bool-to-usize 1 bool-to-isize -> 1 1 0 1 }T
\ Char: the scalar values, an invalid or big Nat is 0.
T{ $41 box char-of-nat $d800 box char-of-nat $e000 box char-of-nat $10ffff box char-of-nat
   -> $41 0 $e000 $10ffff }T
T{ $110000 box char-of-nat s" 18446744073709551616" cstr-to-nat char-of-nat $d7ff char-is-valid
   $dfff char-is-valid -> 0 0 1 0 }T
\ rt.fs's names.
T{ -1 2 u64-add 7 3 u64-mul 7 3 u64-mod 8 65 u64-shr 3 3 u64-decle 3 4 u64-deceq -> 1 21 1 4 1 0 }T

\ ---- Float and Float32.
: f# ( F: r -- ) ( -- u ) float-put ;
: s# ( F: r -- ) ( -- u ) float32-put ;
T{ 1.5e f# 2.25e f# float-add 2.25e f# 1.5e f# float-sub 3e f# 0.5e f# float-mul -> 3.75e f# 0.75e f# 1.5e f# }T
T{ 1e f# 4e f# float-div 1.5e f# float-negate 1e f# float-to-bits -> 0.25e f# -1.5e f# $3ff 52 lshift }T
T{ 1e f# 2e f# float-decLt 2e f# 2e f# float-decLe 2e f# 1e f# float-decLe 2e f# 2e f# float-beq
   -> 1 1 0 1 }T
: qnan ( -- u ) 0e 0e f/ f# ;
: pinf ( -- u ) 1e 0e f/ f# ;
T{ qnan qnan float-beq qnan 1e f# float-decLt qnan float-isnan pinf float-isinf 1e f# float-isfinite
   -> 0 0 1 1 1 }T
T{ pinf float-isfinite qnan float-isinf qnan float-isfinite 1e f# float-isnan -> 0 0 0 0 }T
\ Saturation: below 0 and NaN give 0 unsigned; the signed bounds; truncation toward zero.
T{ -1e f# float-to-uint8 256e f# float-to-uint8 255.9e f# float-to-uint8 qnan float-to-uint64 1e300 f# float-to-uint64
   -> 0 255 255 0 -1 }T
T{ -129e f# float-to-int8 -128.9e f# float-to-int8 127.9e f# float-to-int8 128e f# float-to-int8 qnan float-to-int8
   -> 128 128 127 127 0 }T
T{ -3.7e f# float-to-int32 int32-sext -1e300 f# float-to-int64 1e300 f# float-to-isize -> -3 int64-bias int64-bias 1- }T
\ From the integer families, unsigned and signed.
T{ -1 uint64-to-float 255 int8-to-float 7 uint8-to-float -> 18446744073709551616e f# -1e f# 7e f# }T
\ Float32: rounded once to binary32, its own bit patterns.
T{ 1.5e s# 1e s# float32-to-bits 1e s# 3e s# float32-div -> $3fc00000 $3f800000 $3eaaaaab }T
T{ 1e f# 3e f# float-div float-to-float32 1e s# float32-to-float 300e s# float32-to-uint8 -> $3eaaaaab 1e f# 255 }T
T{ 0e 0e f/ s# float32-isnan -1 uint32-mask and int32-to-float32 -> 1 -1e s# }T

\ Interfaces: the return stack stays balanced through a template's inline form.
: add8 ( a b -- c ) [ lf-rt-inline order+ ] uint8-add [ order- ] ;
T{ 200 100 add8 200 100 ' uint8-add rs-checked -> 44 44 }T
\ .u64 prints an unsigned 64-bit pattern in decimal and a space (-1 is 2^64-1).
: printed ( u -- addr u ) ['] .u64 >string-execute ;
T{ -1 printed s" 18446744073709551615 " compare 0 printed s" 0 " compare -> 0 0 }T
cr .( src/rt/fixed.fs and src/rt/float.fs: all tests passed) cr
bye
