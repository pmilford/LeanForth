\ Lean's Nat and Int (lean.h of Lean 4.35.0, lines 1615-2135; src/runtime/object.cpp
\ 1393-1800): group 4 of the runtime (docs/development/RUNTIME.md). Untrusted.
\
\ A Nat is a scalar n*2+1 for n up to 2^63-1 (LEAN_MAX_SMALL_NAT), else an mpz object; an
\ Int a scalar holding its 32-bit two's complement pattern for -2^31 .. 2^31-1
\ (lean_int_to_int), else an mpz object. Values are normalised as Lean's are: a number
\ that fits the scalar form is never an mpz. The mpz object (tag 250) is its header, a
\ sign cell (-1, 0 or 1) and a number of src/lib/bignum.fs (its count of limbs, then the
\ limbs), so the sign cell's address is an integer of src/lib/bigint.fs; it is a small
\ object, one heartbeat, as Lean's mpz_object is. Every operation borrows its arguments
\ (b_lean_obj_arg) unless its comment says it consumes. The dec- words give 0 or 1 (IR's
\ u8), nat-eq, nat-lt, nat-le and the int- ones Forth flags (lean.h's bool).
\
\ Fast paths as lean.h's, inline forms of the table of words.fs: both arguments scalars
\ and the result in range. The big paths (lean_nat_big_add ...) run bignum.fs and
\ bigint.fs in one scratch arena, doubled and the operation run again whenever it is full,
\ and copy the result into an mpz object or box it. Semantics: Nat.sub truncates, n / 0 =
\ 0, n % 0 = n, gcd(0, 0) = 0; Int.div and Int.mod truncate (lean_int_div, T-division),
\ Int.ediv and Int.emod are Euclidean; shifts and powers refuse an exponent above 2^32-1
\ as Lean does, by an internal panic (Lean's message on stderr, THROW rt-internal-panic)
\ unless the result is 0 or 1. Not here yet: Nat.powMod (lean_nat_powmod), Int's bit
\ operations.
\
\ State: the scratch arena, a field of the current task's record (heap.fs); its memory, 1
\ MiB in a new context, grows to the largest operation seen and is freed with the context.
\ Requires object.fs, bignum.fs, bigint.fs, bits.fs, outcome.fs and ucell.fs. Example:
\ (2^64 + 1)^2, then mod 7.
\   2 box 64 box nat-pow 1 box nat-add dup nat-mul dup nat>decimal type
\   7 box nat-mod unbox .   \ prints: 340282366920938463500268095579187314689 2

base @ decimal
require ./object.fs
require ../lib/bignum.fs
require ../lib/bigint.fs
require ../lib/bits.fs
require ../lib/outcome.fs
require ../lib/ucell.fs

rt-open

\ ---- The scratch arena (arena, arena-mem, arena-bytes: heap.fs)
: arena-reset ( -- )
  arena-mem @ arena-bytes @ arena big-arena-init big-max-limit arena big-limit! ;
: arena-new ( bytes -- ) dup allocate throw arena-mem ! arena-bytes ! arena-reset ;
: arena-setup ( -- ) 1 20 lshift arena-new ;
' arena-setup context-setup
: arena-free ( -- ) arena-mem @ ?dup if free drop then 0 arena-mem ! 0 arena-bytes ! ;
' arena-free context-teardown
\ Twice the room; the old memory is freed only once the new is had.
: grow ( -- ) arena-mem @ arena-bytes @ 2* arena-new free throw ;
\ A full arena grown (the caller runs its operation again).
: full? ( outcome -- outcome flag ) dup outcome-full = dup if grow then ;

lf-rt set-current
-4311 constant rt-arena-fault    \ bignum.fs refused an operation as malformed
-1 1 rshift constant max-small          \ LEAN_MAX_SMALL_NAT
1 31 lshift constant int-bias           \ 2^31: LEAN_MAX_SMALL_INT is int-bias - 1
\ A number argument checked in the checking variant: a scalar or a live mpz object.
: ck-num ( x -- x )
  dup scalar? if exit then ck-live dup ptr-tag tag-mpz <> rt-bad-tag and throw ;
\ Both arguments scalars: the fast paths' test.
rt-macro: both-small? ( x y -- x y flag ) 2dup and 1 and 0<> ;macro
rt-macro: unbox2 ( x y -- a b ) unbox swap unbox swap ;macro
lf-rt-private set-current
: ok! ( outcome -- ) ok? 0= rt-arena-fault and throw ;
1 32 lshift 1- constant u32-mask

\ ---- Nat operands and results
: nat-limbs ( x -- n ) dup scalar? if drop 1 else mpz-count @ then ;
\ A Nat as a number of bignum.fs: a scalar made in the arena, an mpz object's own.
: >big ( x -- big ) ?ck ck-num dup scalar? if unbox arena u>big ok! else mpz-count then ;
: >bigs ( x y -- a b ) swap >big swap >big ;
\ An mpz object of sign s and the n limbs at addr (one heartbeat), or of magnitude big.
\ (No size in the header, as in Lean's heap: only a module file's number has one, by which
\ lean_sharecommon_eq tells them apart: share.fs.)
: mpz-of ( s addr n -- o )
  dup cells /mpz +  1 add-heartbeats  tag-mpz 0 rot alloc-object {: s a n o :}
  n o mpz-count !  a o mpz-count cell+ n cells move  s o mpz-sign !  o ;
: mpz-from ( s big -- o ) dup cell+ swap @ mpz-of ;
\ A result of bignum.fs as a Nat: boxed when it fits, else an mpz object.
: >nat ( big -- x )
  dup big>u if dup max-small u> if drop 1 swap mpz-from else nip box then
  else 1 swap mpz-from then ;
: nat-result ( big outcome -- x ) ok! >nat ;
\ The big paths' one loop. A kind is two words: its operands' converter ( x y -- a b ) and
\ its result's ( c outcome -- z ). Run op ( a b arena -- c outcome ) of bignum.fs or
\ bigint.fs on x and y once, then as often as the arena is full, each time grown.
: arena-try ( x y op kind -- x y op kind c outcome )
  2over 2over @ swap >r execute arena r> execute ;
: arena-binary ( x y op kind -- z )
  begin arena-reset arena-try full? while 2drop repeat
  2>r nip nip nip cell+ @ 2r> rot execute ;
create nat-kind ' >bigs , ' nat-result ,
: big-binary ( x y op -- z ) nat-kind arena-binary ;
\ The product of two scalars when it is one too.
: small-mul ( x y -- x y z true | x y false )
  2dup unbox2 u*? over max-small u> 0= and if box true else drop false then ;

lf-rt set-current
\ ---- Nat's big paths (object.cpp 1413-1570): any arguments, the result normalised.
: nat-big-add ( x y -- z ) ['] big+ big-binary ;
: nat-big-sub ( x y -- z ) ['] big- big-binary ;
: nat-big-mul ( x y -- z ) ['] big* big-binary ;
: nat-big-div ( x y -- z ) ['] big/ big-binary ;
: nat-big-mod ( x y -- z ) ['] big-mod big-binary ;
: nat-big-land ( x y -- z ) ['] big-and big-binary ;
: nat-big-lor ( x y -- z ) ['] big-or big-binary ;
: nat-big-xor ( x y -- z ) ['] big-xor big-binary ;
\ Comparisons: a scalar is below every mpz (normalised values).
: nat-big-compare ( x y -- n ) arena-reset >bigs big-compare ;
\ An unsigned cell as a Nat (fixed.fs's usize-to-nat, uint64-to-nat ... are made from it).
: cell-to-nat ( u -- x )
  dup max-small u> if arena-reset arena u>big ok! >nat else box then ;
\ The Nat of n limbs, the lowest first, the top one not 0 (none for 0).
: limbs>nat ( addr n -- x ) {: a n :}
  n 2 < if n if a @ cell-to-nat else 0 box then else 1 a n mpz-of then ;

\ ---- Nat (lean.h 1615-1825): the fast paths inline.
\ (2a+1) + (2b+1) - 1 is 2(a+b)+1, a scalar unless it carries: then nat-carry has y again.
lf-rt-private set-current
: nat-carry ( x x+y-1 -- z ) over - 1+ nat-big-add ;
lf-rt set-current
rt-macro: nat-add ( x y -- z )
  both-small? if over + 1- 2dup u> if nat-carry else nip then else nat-big-add then ;macro
rt-macro: nat-sub ( x y -- z )
  both-small? if 2dup u< if 2drop 1 else - 1+ then else nat-big-sub then ;macro
rt-macro: nat-dec-eq ( x y -- u8 )
  both-small? if = else nat-big-compare 0= then 1 and ;macro
rt-macro: nat-dec-lt ( x y -- u8 )
  both-small? if u< else nat-big-compare 0< then 1 and ;macro
rt-macro: nat-dec-le ( x y -- u8 )
  both-small? if u> 0= else nat-big-compare 1 < then 1 and ;macro
: nat-mul ( x y -- z ) both-small? if small-mul if nip nip exit then then nat-big-mul ;
: nat-div ( x y -- z ) both-small? if unbox2 u/? drop box exit then nat-big-div ;
: nat-mod ( x y -- z ) both-small? if unbox2 umod? drop box exit then nat-big-mod ;
: nat-div-exact ( x y -- z ) nat-div ;
: nat-succ ( x -- y ) 1 box nat-add ;
: nat-pred ( x -- y ) 1 box nat-sub ;
: nat-eq ( x y -- flag ) nat-dec-eq 0<> ;
: nat-lt ( x y -- flag ) nat-dec-lt 0<> ;
: nat-le ( x y -- flag ) nat-dec-le 0<> ;
: nat-ne ( x y -- flag ) nat-eq 0= ;
\ The bit operations on scalars work on the boxed forms: (2a+1) and (2b+1) is 2(a and
\ b)+1.
: nat-land ( x y -- z ) both-small? if and exit then nat-big-land ;
: nat-lor ( x y -- z ) both-small? if or exit then nat-big-lor ;
: nat-lxor ( x y -- z ) both-small? if xor 1 or exit then nat-big-xor ;
lf-rt-private set-current
\ An exponent or shift Lean refuses: an mpz, or a scalar above 2^32-1.
: huge? ( x -- flag ) dup scalar? if unbox u32-mask u> else drop true then ;
: nat-bits ( x -- n ) dup scalar? if unbox bit-length else mpz-count big-bits then ;
: too-big ( x s addr u -- ) 2swap 2drop internal-panic ;
\ Shifts right by a scalar s above 2^32-1: 0 when x has fewer bits, else Lean panics.
: far-shiftr ( x s -- z )
  unbox swap nat-bits u< 0= if 0 box exit then
  0 0 s" Nat.shiftr exponent is too big" too-big ;
\ x^e for an exponent above 2^32-1: 0^e = 0, 1^e = 1, else Lean panics.
: huge-pow ( x e -- z )
  over 0 box = if 2drop 0 box exit then over 1 box = if 2drop 1 box exit then
  s" Nat.pow exponent is too big" too-big ;
lf-rt set-current
: nat-log2 ( x -- y ) nat-bits 1- 0 max box ;
: nat-shiftl ( x s -- z )
  over 0 box = if drop exit then dup huge? if s" Nat.shiftl exponent is too big" too-big
  then ['] big-lshift big-binary ;
: nat-big-shiftr ( x s -- z )
  dup scalar? 0= if 2drop 0 box exit then dup huge? if far-shiftr exit then
  ['] big-rshift big-binary ;
: nat-shiftr ( x s -- z )
  both-small? if unbox2 dup 64 u< if rshift else 2drop 0 then box exit then
  nat-big-shiftr ;
: nat-pow ( x e -- z ) dup huge? if huge-pow exit then ['] big-pow big-binary ;
: nat-gcd ( x y -- z )
  both-small? if unbox2 cell-gcd box exit then ['] big-gcd big-binary ;
\ A Nat's low 64 bits (fixed.fs's usize-of-nat, uint8-of-nat ... are made from it).
: nat-low-bits ( x -- u ) dup scalar? if unbox else mpz-count cell+ @ then ;
\ lean_cstr_to_nat (digits only; THROW rt-arena-fault on other text).
: cstr-to-nat ( addr u -- x )
  begin arena-reset 2dup arena decimal>big full? while 2drop repeat 2swap 2drop
  nat-result ;
\ A Nat's decimal text, in the arena: valid until the next operation of this group.
: nat>decimal ( x -- addr u )
  begin arena-reset dup >big arena big>decimal full? while drop 2drop repeat ok!
  rot drop ;

lf-rt-private set-current
\ ---- Int operands and results
: int-unbox ( x -- n ) unbox int-bias xor int-bias - ;
: int-box ( n -- x ) u32-mask and box ;
: small-int? ( n -- flag ) int-bias + 1 32 lshift u< ;
: >bigint ( x -- i )
  ?ck ck-num dup scalar? if int-unbox arena n>bigint ok! else mpz-sign then ;
: >bigints ( x y -- a b ) swap >bigint swap >bigint ;
\ A result of bigint.fs as an Int: boxed when it fits, else an mpz object.
: >int ( i -- x )
  dup bigint>n if dup small-int? if nip int-box exit then drop then
  dup bigint-sign swap bigint-magnitude mpz-from ;
: int-result ( i outcome -- x ) ok! >int ;
create int-kind ' >bigints , ' int-result ,
: int-binary ( x y op -- z ) int-kind arena-binary ;
: int-unbox2 ( x y -- a b ) int-unbox swap int-unbox swap ;
: trunc ( a b -- rem quot ) >r s>d r> sm/rem ;
\ Euclidean quotient and remainder from the truncated ones (lean_int_ediv, lean_int_emod).
: ediv-fix ( rem quot d -- q ) rot 0< if 0> if 1- else 1+ then else drop then ;
: emod-fix ( rem d -- r ) over 0< if abs + else drop then ;
lf-rt set-current
\ ---- Int (lean.h 1826-2135, object.cpp 1692-1800)
\ A signed cell as an Int (fixed.fs's cell-to-int ... are made from it).
: cell-to-int ( n -- x )
  dup small-int? if int-box exit then arena-reset arena n>bigint int-result ;
: int-to-int ( n -- x ) int-box ;
\ The big paths, any arguments.
: int-big-add ( x y -- z ) ['] bigint+ int-binary ;
: int-big-sub ( x y -- z ) ['] bigint- int-binary ;
: int-big-mul ( x y -- z ) ['] bigint* int-binary ;
: int-big-div ( x y -- z ) ['] bigint-tdiv int-binary ;
: int-big-mod ( x y -- z ) ['] bigint-tmod int-binary ;
: int-big-ediv ( x y -- z ) ['] bigint-ediv int-binary ;
: int-big-emod ( x y -- z ) ['] bigint-emod int-binary ;
: int-big-compare ( x y -- n ) arena-reset >bigints bigint-compare ;
: int-neg ( x -- y )
  dup scalar? if int-unbox negate cell-to-int exit then 0 int-box swap int-big-sub ;
: int-add ( x y -- z ) both-small? if int-unbox2 + cell-to-int exit then int-big-add ;
: int-sub ( x y -- z ) both-small? if int-unbox2 - cell-to-int exit then int-big-sub ;
: int-mul ( x y -- z ) both-small? if int-unbox2 * cell-to-int exit then int-big-mul ;
\ Int.div and Int.mod (lean_int_div, lean_int_mod): T-division; x / 0 = 0, x % 0 = x.
: int-div ( x y -- z )
  both-small? if int-unbox2 ?dup if trunc nip else drop 0 then cell-to-int exit then
  int-big-div ;
: int-mod ( x y -- z )
  both-small? if int-unbox2 ?dup if trunc drop then cell-to-int exit then int-big-mod ;
: int-div-exact ( x y -- z ) int-div ;
\ Int.ediv and Int.emod (/ and %): Euclidean; x / 0 = 0, x % 0 = x.
: int-ediv ( x y -- z )
  both-small? if int-unbox2 ?dup if tuck trunc rot ediv-fix else drop 0 then cell-to-int
  exit then int-big-ediv ;
: int-emod ( x y -- z )
  both-small? if int-unbox2 ?dup if tuck trunc drop swap emod-fix then cell-to-int exit
  then int-big-emod ;
: int-eq ( x y -- flag ) both-small? if = exit then int-big-compare 0= ;
: int-lt ( x y -- flag ) both-small? if int-unbox2 < exit then int-big-compare 0< ;
: int-le ( x y -- flag ) both-small? if int-unbox2 > 0= exit then int-big-compare 1 < ;
: int-ne ( x y -- flag ) int-eq 0= ;
: int-dec-eq ( x y -- u8 ) int-eq 1 and ;
: int-dec-lt ( x y -- u8 ) int-lt 1 and ;
: int-dec-le ( x y -- u8 ) int-le 1 and ;
: int-dec-nonneg ( x -- u8 )
  dup scalar? if int-unbox 0< 0= else mpz-sign @ 0> then 1 and ;
\ An unsigned cell as an Int; lean_nat_to_int (consumes x): an mpz Nat is already an Int.
: cell-to-int-u ( u -- x )
  dup int-bias u< if int-box exit then arena-reset arena u>big ok! 1 swap mpz-from ;
: nat-to-int ( x -- i ) dup scalar? if unbox cell-to-int-u then ;
\ lean_int_to_nat (consumes i): 0 for a negative i.
: int-to-nat ( i -- x )
  dup int-dec-nonneg 0= if dec 0 box exit then dup scalar? if int-unbox box exit then
  dup mpz-count >nat swap dec ;
\ lean_nat_abs (borrows i), lean_int_neg_succ_of_nat (consumes x): -(x + 1).
: nat-abs ( i -- x ) dup int-dec-nonneg if dup inc else int-neg then int-to-nat ;
: int-neg-succ-of-nat ( x -- i ) dup nat-succ swap dec nat-to-int dup int-neg swap dec ;
\ lean_cstr_to_int (an optional - and digits), and an Int's decimal text in the arena.
: cstr-to-int ( addr u -- x )
  begin arena-reset 2dup arena decimal>bigint full? while 2drop repeat 2swap 2drop
  int-result ;
: int>decimal ( x -- addr u )
  begin arena-reset dup >bigint arena bigint>decimal full? while drop 2drop repeat ok!
  rot drop ;
\ rt.fs's names (.claude/work/il-speed-kept): IR's Nat.decLt and Nat.decEq.
: nat-declt ( x y -- u8 ) nat-dec-lt ;
: nat-deceq ( x y -- u8 ) nat-dec-eq ;
: .nat ( x -- ) nat>decimal type space ;

rt-close
base !
