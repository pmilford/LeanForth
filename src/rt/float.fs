\ Lean's Float and Float32 (lean.h of Lean 4.35.0, lines 3076-3416): the rest of group 5
\ of the runtime (docs/development/RUNTIME.md). Untrusted.
\
\ A Float is held unboxed as its IEEE 754 binary64 bit pattern in a cell, a Float32 as its
\ binary32 pattern (lean_float_to_bits is the identity on it); each operation moves the
\ pattern through the data stack's top cell onto Gforth's float stack, computes and stores
\ the result back.
\ Float32 arithmetic is done in binary64 and rounded once to binary32, which gives the
\ binary32 result for + - * / (binary64 has more than 2*24+2 bits). Conversions to the
\ integer widths saturate as lean.h's do (NaN gives 0; lean_float_to_int8 and the others).
\ Comparisons give 0 or 1 and are false for NaN, as C's. Names: lean.h's without lean_
\ (float-add, float-decLt, float32-to-bits, uint64-to-float, float-to-int16, ...).
\ float-to-bits and float-of-bits give every NaN as the one quiet NaN (0x7ff8000000000000,
\ Float32's 0x7fc00000), as object.cpp's do. Float.toString, frexp, scaleB and the math
\ functions are in math.fs; FloatArray in array.fs.
\
\ Each word is an entry of the inline table, from the templates below (words.fs gen-macro:
\ ^ is float or float32, ~ an integer family of fixed.fs).
\
\ State: none. Requires words.fs and fixed.fs, Gforth's floating-point word set and sp@;
\ Float32's moves assume little-endian cells.
\ Example: 1.5 + 2.25 as Floats, its bits, and 1e300 saturated to a UInt8.
\   1.5e float-put 2.25e float-put float-add float-get f.   \ prints: 3.75
\   1e300 float-put float-to-uint8 .                         \ prints: 255

base @ decimal
require ./words.fs
require ./fixed.fs

rt-open
lf-rt set-current
\ A pattern onto the float stack and back, through the data stack's own top cell (sp@ is
\ its address, cell aligned, so dfaligned): no scratch memory. A Float32 is the low four
\ bytes of its cell (little-endian, which object.fs checks).
: float-get ( u -- ) ( F: -- r ) sp@ df@ drop ;
: float-put ( F: r -- ) ( -- u ) 0 sp@ df! ;
: float32-get ( u -- ) ( F: -- r ) sp@ sf@ drop ;
: float32-put ( F: r -- ) ( -- u ) 0 sp@ sf! ;
\ 2^n as a float, exactly.
: float-2^ ( n -- ) ( F: -- r ) 1e 0 ?do 2e f* loop ;
\ The saturating conversions of lean.h to an unsigned or signed width of bits.
: float-sat-u ( bits -- u ) ( F: r -- )
  0e fover f<= 0= if fdrop drop 0 exit then
  fdup dup float-2^ f< if drop f>d drop else fdrop -1 64 rot - rshift then ;
: float-sat-s ( bits -- u ) ( F: r -- )
  fdup fdup f= 0= if fdrop drop 0 exit then
  1- dup float-2^ fnegate 1e f- fover f< 0= if fdrop 1 swap lshift negate exit then
  fdup dup float-2^ f< if drop f>d drop else fdrop 1 swap lshift 1- then ;
\ Every NaN as the one quiet NaN lean_float_to_bits and lean_float_of_bits give.
: float-canonical ( u -- u' )
  dup 1 63 lshift invert and $7ff 52 lshift u> if drop $7ff8 48 lshift then ;
: float32-canonical ( u -- u' ) dup $7fffffff and $7f800000 u> if drop $7fc00000 then ;
lf-rt-private set-current

texts-begin
  s" ^-add ( a b -- c ) swap ^-get ^-get f+ ^-put" text,
  s" ^-sub ( a b -- c ) swap ^-get ^-get f- ^-put" text,
  s" ^-mul ( a b -- c ) swap ^-get ^-get f* ^-put" text,
  s" ^-div ( a b -- c ) swap ^-get ^-get f/ ^-put" text,
  s" ^-negate ( a -- b ) ^-get fnegate ^-put" text,
  s" ^-beq ( a b -- u8 ) swap ^-get ^-get f= 1 and" text,
  s" ^-decLt ( a b -- u8 ) swap ^-get ^-get f< 1 and" text,
  s" ^-decLe ( a b -- u8 ) swap ^-get ^-get f<= 1 and" text,
  s" ^-isnan ( a -- u8 ) ^-get fdup f= 0= 1 and" text,
  s" ^-isfinite ( a -- u8 ) ^-get fdup f- 0e f= 1 and" text,
  s" ^-isinf ( a -- u8 ) ^-get fdup fdup f- 0e f= 0= fdup f= and 1 and" text,
  s" ^-to-bits ( a -- u ) ^-canonical" text,
  s" ^-of-bits ( u -- a ) ^-canonical" text,
texts-end constant float-ops
: unsigned-to ( bits family u kind u -- )
  gen-names drop
  s" ~-to-^ ( u -- a ) 0 d>f ^-put" gen-macro
  s" ^-to-~ ( a -- u ) ^-get ~-bits float-sat-u" gen-macro ;
: signed-to ( bits family u kind u -- )
  gen-names drop
  s" ~-to-^ ( u -- a ) ~-sext s>f ^-put" gen-macro
  s" ^-to-~ ( a -- u ) ^-get ~-bits float-sat-s ~-wrap" gen-macro ;
2variable kind
: unsigned-kind ( bits addr u -- ) kind 2@ unsigned-to ;
: signed-kind ( bits addr u -- ) kind 2@ signed-to ;
: float-kind ( addr u -- )
  2dup kind 2! 2dup gen-names float-ops gen-table
  ['] unsigned-kind unsigned-families ['] signed-kind signed-families ;

lf-rt set-current
s" float" float-kind
s" float32" float-kind
\ lean_float_to_float32, lean_float32_to_float.
: float-to-float32 ( a -- b ) float-get float32-put ;
: float32-to-float ( a -- b ) float32-get float-put ;

rt-close
base !
