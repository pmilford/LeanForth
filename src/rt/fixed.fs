\ Lean's fixed-width integers, Bool and Char (lean.h of Lean 4.35.0, lines 2136-3075):
\ group 5 of the runtime (docs/development/RUNTIME.md). Untrusted.
\
\ Ten families, one table: UInt8, UInt16, UInt32, UInt64, USize, Int8, Int16, Int32, Int64
\ and ISize (USize and ISize are 64 bits: the runtime needs 64-bit cells). A value is held
\ unboxed in a cell as lean.h holds it in its C type: the low bits of the width, zero
\ above; a signed value as its bit pattern (lean_int8_add takes uint8_t), so the bit
\ operations, add, sub, mul and neg are the same for both signs. Every operation wraps to
\ its width; x / 0 = 0 and x % 0 = x; shift amounts are taken mod the width (smod for
\ the signed, the same low bits); MIN / -1 = MIN and MIN % -1 = 0 (lean.h 2840-2856).
\ Results of the dec- words are 0 or 1. The words are lean.h's names without lean_, with
\ - for _: uint8-add, int16-dec-lt, uint32-to-uint64, int8-to-int, bool-to-usize.
\
\ Each word is an entry of the inline table (words.fs), made from a template of the table
\ below by gen-macro: ~ stands for the family, ^ for the other one of a conversion. Per
\ family F: the constants F-bits, F-mask, F-bias (2^(bits-1)) and the inline words F-wrap
\ (to the width) and F-sext (a signed value from its pattern); then the operations.
\ Also: Char's validity, Char.ofNat; and il-speed-kept/rt.fs's u64- names.
\
\ State: none. Requires words.fs, nat.fs (to and from Nat and Int), ucell.fs (u/?, umod?)
\ and texts.fs (the tables).
\ Example: 200 + 100 as a UInt8, and -128 / -1 as an Int8.
\   200 100 uint8-add .  128 255 int8-div .   \ prints: 44 128

base @ decimal
require ./words.fs
require ./nat.fs
require ../lib/ucell.fs
require ../lib/texts.fs

rt-open
lf-rt set-current

\ ---- Helpers the templates use (public: inline forms compile them where they are used)
\ Signed division and remainder on sign-extended cells, as lean.h's (0 and the -1 case).
: fixed-sdiv ( n d -- q )
  dup -1 = if drop negate exit then ?dup if >r s>d r> sm/rem nip else drop 0 then ;
: fixed-smod ( n d -- r )
  dup -1 = if 2drop 0 exit then ?dup if >r s>d r> sm/rem drop then ;
\ An arithmetic shift right of a sign-extended cell.
: fixed-ashift ( n u -- n' ) over 0< if swap invert swap rshift invert else rshift then ;
\ The low 64 bits of an Int's two's complement (lean_int64_of_int and the narrower ones).
: int-low-bits ( i -- u )
  dup scalar? if unbox int-bias xor int-bias - exit then
  dup mpz-count cell+ @ swap mpz-sign @ 0< if negate then ;

lf-rt-private set-current
\ ---- The table: a family's constants and operations, then the conversions.
: family-constants ( bits -- )
  dup s" constant ~-bits" gen -1 64 rot - rshift dup s" constant ~-mask" gen
  1 rshift 1+ s" constant ~-bias" gen ;
texts-begin
  s" ~-wrap ( n -- u ) ~-mask and" text,
  s" ~-sext ( u -- n ) ~-bias xor ~-bias -" text,
  s" ~-add ( a b -- c ) + ~-wrap" text,
  s" ~-sub ( a b -- c ) - ~-wrap" text,
  s" ~-mul ( a b -- c ) * ~-wrap" text,
  s" ~-land ( a b -- c ) and" text,
  s" ~-lor ( a b -- c ) or" text,
  s" ~-xor ( a b -- c ) xor" text,
  s" ~-shift-left ( a b -- c ) ~-bits 1- and lshift ~-wrap" text,
  s" ~-complement ( a -- b ) invert ~-wrap" text,
  s" ~-neg ( a -- b ) negate ~-wrap" text,
  s" ~-dec-eq ( a b -- u8 ) = 1 and" text,
  s" ~-of-nat ( x -- u ) nat-low-bits ~-wrap" text,
  s" ~-of-nat-mk ( x -- u ) dup nat-low-bits ~-wrap swap dec" text,
  s" bool-to-~ ( b -- u ) ~-wrap" text,
texts-end constant both-ops
texts-begin
  s" ~-div ( a b -- c ) u/? drop" text,
  s" ~-mod ( a b -- c ) umod? drop" text,
  s" ~-shift-right ( a b -- c ) ~-bits 1- and rshift" text,
  s" ~-log2 ( a -- b ) bit-length 1- 0 max" text,
  s" ~-dec-lt ( a b -- u8 ) u< 1 and" text,
  s" ~-dec-le ( a b -- u8 ) u> 0= 1 and" text,
  s" ~-to-nat ( u -- x ) cell-to-nat" text,
texts-end constant unsigned-ops
texts-begin
  s" ~-div ( a b -- c ) ~-sext swap ~-sext swap fixed-sdiv ~-wrap" text,
  s" ~-mod ( a b -- c ) ~-sext swap ~-sext swap fixed-smod ~-wrap" text,
  s" ~-shift-right ( a b -- c ) ~-bits 1- and swap ~-sext swap fixed-ashift ~-wrap"
  text,
  s" ~-abs ( a -- b ) dup ~-sext 0< if negate then ~-wrap" text,
  s" ~-dec-lt ( a b -- u8 ) ~-sext swap ~-sext swap < 1 and" text,
  s" ~-dec-le ( a b -- u8 ) ~-sext swap ~-sext swap > 0= 1 and" text,
  s" ~-of-int ( i -- u ) int-low-bits ~-wrap" text,
  s" ~-to-int ( u -- i ) ~-sext cell-to-int" text,
texts-end constant signed-ops
\ The families: bits, whether signed, name.
: family ( bits signed? addr u -- )
  2dup gen-names swap family-constants both-ops gen-table
  if signed-ops else unsigned-ops then gen-table ;
: unsigned-families ( xt -- )
  >r 8 s" uint8" r@ execute 16 s" uint16" r@ execute 32 s" uint32" r@ execute
  64 s" uint64" r@ execute 64 s" usize" r> execute ;
: signed-families ( xt -- )
  >r 8 s" int8" r@ execute 16 s" int16" r@ execute 32 s" int32" r@ execute
  64 s" int64" r@ execute 64 s" isize" r> execute ;
: unsigned-family ( bits addr u -- ) false -rot family ;
: signed-family ( bits addr u -- ) true -rot family ;
\ Conversions between the widths of one sign: from each family of families-xt to each
\ other, by one template (~ the family from, ^ the family to); load-time state.
2variable from
2variable conversion
: to-family ( bits addr u -- )
  rot drop 2dup from 2@ compare 0= if 2drop exit then
  from 2@ 2swap gen-names conversion 2@ gen-macro ;
: from-family ( families-xt bits addr u -- families-xt )
  from 2! drop ['] to-family over execute ;
: conversions ( families-xt addr u -- ) conversion 2! ['] from-family over execute drop ;

\ Generate every word, in lf-rt.
lf-rt set-current
' unsigned-family unsigned-families
' signed-family signed-families
' unsigned-families s" ~-to-^ ( a -- b ) ^-wrap" conversions
' signed-families s" ~-to-^ ( a -- b ) ~-sext ^-wrap" conversions

\ ---- Char (Init/Prelude.lean, Char.ofNat, Nat.isValidChar): a UInt32 scalar value.
: char-is-valid ( u -- u8 ) dup $d800 u< swap $e000 $110000 within or 1 and ;
\ lean_uint32_of_nat after the check: an invalid or big Nat is '\0'.
: char-of-nat ( x -- c )
  dup scalar? if unbox dup char-is-valid if exit then then drop 0 ;
\ rt.fs's names (.claude/work/il-speed-kept).
: u64-add ( a b -- c ) uint64-add ;
: u64-mul ( a b -- c ) uint64-mul ;
: u64-mod ( a b -- c ) uint64-mod ;
: u64-shr ( a b -- c ) uint64-shift-right ;
: u64-decle ( a b -- u8 ) uint64-dec-le ;
: u64-deceq ( a b -- u8 ) uint64-dec-eq ;
: .u64 ( u -- ) 0 ud. ;

rt-close
base !
