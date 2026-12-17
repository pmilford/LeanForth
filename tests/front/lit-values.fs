\ Unit tests of the numerals library's literal values (src/front/num/
\ lit-values.fs; simp batch 3, task A1), over the simp slice, by the
\ classes of docs/development/TEST_COVERAGE_REVIEW.md:
\ 1. interfaces: each reader on a raw literal, an annotated one, an
\    OfNat.ofNat of its type, of a type that whnfD makes its type, of
\    another type, a Neg.neg, a variable; the table's rows;
\ 2. outcomes: fromExpr of each kind of row (wrap, sign, two's
\    complement at the bounds), toExpr's terms node for node as Lean's
\    ToExpr instances make them, and the round trip;
\ 3. boundaries: bit lengths and v < 2^n at 0, a limb, two limbs;
\ 4. resources: every arena size until the answer (full or the
\    answer), the heap allocations (none of its own), every term store
\    room.
\ Nothing here accepts a theorem: only the kernel's check does.
include ../support/heap-watch.fs
require ../support/tester.fs
include ../support/meta-sweeps.fs
require ../../src/load/checker.fs
require ../../src/load/front.fs
require ../../src/cli/check-lf.fs
require ../../src/front/num/lit-values.fs
decimal

4000000 lf-term-capacity! drop  100000 lf-cref-capacity! drop
T{ s" tests/front/simp-slice.ndjson" true lfc-library-open -> outcome-ok }T
lf-author-begin
T{ s" tests/front/simp-slice.elab.ndjson" lfc-elab-file! lfc-elab-read lfc-rooms
   -> outcome-ok outcome-ok }T
: made ( x outcome -- x ) ok? 0= abort" lit-values: not made" ;
: c0 ( c-addr u -- e ) lf-mk-const0 ;
: nat ( -- t ) s" Nat" c0 ;
: binder ( type c-addr u -- fvar )
  lfa-intern swap lf-lctx-local made tuck swap 0 lf-local-new made
  lf-mctx-view swap lf-view-push made lf-mctx-view! ;
nat s" x" binder constant x0
: raw ( u -- e ) lf-nat-lit made ;
: big ( c-addr u -- e ) lf-hterm-decimal lf-made-term made ;
: annot ( e -- e' ) lf-annot-match lf-annot made ;
: cell? ( lit true | false -- u | -1 ) if lf-lit-cell else -1 then ;
\ Hand-made terms of a type ty, its instOfNat inst and its instNeg negi.
variable ty  variable inst  variable negi
: typed ( c-addr u c-addr2 u2 c-addr3 u3 -- ) c0 negi ! c0 inst ! c0 ty ! ;
: ofn-of ( r -- e )
  s" OfNat.ofNat" 0 1 lf-mk-const ty @ lf-mk-app over lf-mk-app inst @ rot lf-mk-app lf-mk-app ;
: ofn ( u -- e ) raw ofn-of ;
: neg ( e -- e' ) s" Neg.neg" 0 1 lf-mk-const ty @ lf-mk-app negi @ lf-mk-app swap lf-mk-app ;
: nat-typed ( -- ) s" Nat" s" instOfNatNat" s" Nat.instNeg" typed ;
: int-typed ( -- ) s" Int" s" instOfNat" s" Int.instNegInt" typed ;
: i8-typed ( -- ) s" Int8" s" Int8.instOfNat" s" Int8.instNeg" typed ;
: u8-typed ( -- ) s" UInt8" s" UInt8.instOfNat" s" -" typed ;
: isize-typed ( -- ) s" ISize" s" ISize.instOfNat" s" ISize.instNeg" typed ;

\ ---- 1. getRawNatValue?: a raw literal, annotated too; nothing else.
T{ 5 raw lf-raw-nat-value? cell? 5 raw annot annot lf-raw-nat-value? cell? -> 5 5 }T
T{ x0 lf-raw-nat-value? nat-typed 5 ofn lf-raw-nat-value? -> false false }T
\ getOfNatValue?: OfNat.ofNat T n _ with whnfD T headed by the name and
\ n raw (annotated: its annotations off, as e's own).
T{ nat-typed 7 ofn s" Nat" lf-of-nat-value? cell? 7 ofn annot s" Nat" lf-of-nat-value? cell?
   -> 7 7 }T
T{ nat-typed 7 raw annot ofn-of s" Nat" lf-of-nat-value? cell? -> 7 }T
\ A type that whnfD makes Nat: (fun x => Nat) x.
create x-cell x0 ,
: alias-nat ( -- t ) nat x-cell 1 lf-mk-lambda-fvars x0 lf-mk-app ;
T{ alias-nat ty ! 9 ofn s" Nat" lf-of-nat-value? cell? -> 9 }T
\ Another type, an operand that is no raw literal, another head.
T{ nat-typed 7 ofn s" Int" lf-of-nat-value? x0 ofn-of s" Nat" lf-of-nat-value?
   x0 s" Nat" lf-of-nat-value? -> false false false }T
\ getNatValue?: raw or Nat's OfNat; another type's OfNat or a variable none.
T{ 4 raw lf-nat-value? cell? nat-typed 4 ofn lf-nat-value? cell? 4 raw annot lf-nat-value? cell?
   -> 4 4 4 }T
T{ int-typed 4 ofn lf-nat-value? x0 lf-nat-value? -> false false }T
\ getIntValue?: Int's OfNat (not negative), its Neg.neg (negative); a
\ Neg.neg of another type's OfNat, of a variable, none.
: int? ( e -- lit-cell neg? | -1 0 ) lf-int-value? if swap lf-lit-cell swap else -1 0 then ;
T{ int-typed 5 ofn int? 5 ofn neg int? 5 ofn neg annot int? -> 5 false 5 true 5 true }T
T{ nat-typed 5 ofn neg int? int-typed x0 neg int? 5 raw int? -> -1 0 -1 0 -1 0 }T
\ getFinValue?: Fin 5's 7 is (5, 2); Fin 0 and Fin x (no value) none; a
\ Nat value none.
: fin-of ( m -- ) s" Fin" c0 swap lf-mk-app ty ! s" Fin.instOfNat" c0 inst ! ;
: fin? ( e -- n v | -1 -1 ) lf-fin-value? if lf-lit-cell >r lf-lit-cell r> else -1 -1 then ;
T{ 5 raw fin-of 7 ofn fin? 5 raw fin-of 3 ofn fin? -> 5 2 5 3 }T
T{ 0 raw fin-of 7 ofn fin? x0 fin-of 7 ofn fin? nat-typed 7 ofn fin? -> -1 -1 -1 -1 -1 -1 }T
T{ 5 raw fin-of x0 ofn-of fin? -> -1 -1 }T
\ The negative half for another type (ISize: the guard's reader).
T{ isize-typed 3 ofn neg s" ISize" lf-neg-of-nat-value? cell? 3 ofn s" ISize" lf-neg-of-nat-value?
   -> 3 false }T

\ ---- 3. Bit lengths and v < 2^n at the limits.
s" 18446744073709551616" big constant 2^64   \ two limbs
T{ 0 raw lf-lit-bits 1 raw lf-lit-bits 255 raw lf-lit-bits 256 raw lf-lit-bits 2^64 lf-lit-bits
   -> 0 1 8 9 65 }T
: below? ( v n -- flag ) >r raw r> raw lf-lit-below-pow2? ;
T{ 255 8 below? 256 8 below? 0 0 below? 1 0 below? -> true false true false }T
T{ 2^64 64 raw lf-lit-below-pow2? 2^64 65 raw lf-lit-below-pow2? 5 raw 2^64 lf-lit-below-pow2?
   -> false true true }T

\ ---- 1. The table: each row's width and signedness; no row for USize,
\ ISize or Nat.
: row ( c-addr u -- width signed? ) lf-lit-type dup lf-lit-type-width swap lf-lit-type-signed? ;
T{ s" Int" row s" UInt8" row s" UInt64" row s" Int8" row s" Int64" row
   -> 0 true 8 false 64 false 8 true 64 true }T
T{ s" UInt16" row s" UInt32" row s" Int16" row s" Int32" row -> 16 false 32 false 16 true 32 true }T
T{ s" USize" lf-lit-type s" ISize" lf-lit-type s" Nat" lf-lit-type -> 0 0 0 }T
T{ s" Int16" lf-lit-type lf-lit-type-name s" Int16" compare -> 0 }T
s" Int" lf-lit-type constant t-int   s" UInt8" lf-lit-type constant t-u8
s" Int8" lf-lit-type constant t-i8   s" UInt64" lf-lit-type constant t-u64
s" Int64" lf-lit-type constant t-i64

\ ---- 2. fromExpr: the value as T.toInt (T.toNat unsigned).
4096 lf-lit-arena made value ar
ar big-mark constant ar0
: n? ( i -- n ) bigint>n 0= abort" lit-values: not a cell" ;
: from ( e type -- n | -999 ) ar lf-lit-from-expr? if n? else -999 then ;
\ UInt8: n mod 256; a Neg.neg is no UInt8 literal (UInt.lean:25-27).
T{ u8-typed 300 ofn t-u8 from 255 ofn t-u8 from 5 ofn neg t-u8 from -> 44 255 -999 }T
\ Int8: two's complement; Neg.neg of n is T.ofInt (-n) (SInt.lean:23-28).
T{ i8-typed 127 ofn t-i8 from 128 ofn t-i8 from 200 ofn t-i8 from 255 ofn t-i8 from
   -> 127 -128 -56 -1 }T
T{ i8-typed 128 ofn neg t-i8 from 129 ofn neg t-i8 from 200 ofn neg t-i8 from 0 ofn neg t-i8 from
   -> -128 127 56 0 }T
\ Int: getIntValue?, unbounded; -0 is 0 (sign 0).
T{ int-typed 300 ofn t-int from 300 ofn neg t-int from 0 ofn neg t-int from -> 300 -300 0 }T
T{ int-typed 0 ofn neg t-int ar lf-lit-from-expr? drop bigint-sign -> 0 }T
\ Another type's literal, a variable: none.
T{ u8-typed 5 ofn t-i8 from i8-typed x0 ofn-of t-i8 from int-typed 5 raw t-int from
   -> -999 -999 -999 }T
\ 64 bits: 2^64 + 5 is 5 in UInt64; 2^63 is Int64's least.
s" 18446744073709551621" big constant 2^64+5
s" 9223372036854775808" big constant 2^63
T{ s" UInt64" s" UInt64.instOfNat" s" -" typed 2^64+5 ofn-of t-u64 from -> 5 }T
T{ s" Int64" s" Int64.instOfNat" s" Int64.instNeg" typed 2^63 ofn-of t-i64 ar lf-lit-from-expr?
   drop ar bigint>decimal drop s" -9223372036854775808" compare -> 0 }T
T{ 2^63 ofn-of neg t-i64 ar lf-lit-from-expr? drop ar bigint>decimal drop
   s" -9223372036854775808" compare -> 0 }T
ar0 ar big-release drop

\ ---- 2. toExpr: Lean's terms node for node (ToExpr.lean:39-135), T.ofInt
\ of the value; a negative value Neg.neg T T.instNeg of -i's numeral.
: int ( n -- i ) ar n>bigint made ;
: as-expr ( n type -- e ) >r int r> ar lf-lit-to-expr ;
: same? ( e e' -- flag ) lf-meta-eqv drop ;
T{ u8-typed 200 t-u8 as-expr 200 ofn same? 300 t-u8 as-expr 44 ofn same? -1 t-u8 as-expr 255 ofn same?
   -> true true true }T
T{ i8-typed 5 t-i8 as-expr 5 ofn same? -5 t-i8 as-expr 5 ofn neg same? 200 t-i8 as-expr 56 ofn neg same?
   -128 t-i8 as-expr 128 ofn neg same? -> true true true true }T
T{ int-typed 7 t-int as-expr 7 ofn same? -7 t-int as-expr 7 ofn neg same? 0 t-int as-expr 0 ofn same?
   -> true true true }T
\ Nat's mkNatLit.
T{ 12 int lf-lit-nat-expr 12 lf-meta-nat-lit made same? -> true }T
\ The round trip: toExpr then fromExpr gives T.ofInt of the value.
: trip ( n type -- n2 ) tuck as-expr swap from ;
T{ -1 t-u8 trip 255 t-i8 trip -129 t-i8 trip 40000 t-int trip -40000 t-int trip
   -> 255 -1 127 40000 -40000 }T
ar0 ar big-release drop

\ ---- 4. Resources. Every arena of 0 cells up: full or the answer, never
\ another (Int8's 200 read and written back).
: pass-200 ( e -- e2 ) t-i8 ar lf-lit-from-expr? 0= abort" lit-values: no value" t-i8 ar lf-lit-to-expr ;
: try-pass ( e -- e' outcome )   \ the arena given back after each run
  ar big-mark >r ['] pass-200 catch r> ar big-release drop ?dup 0= if outcome-ok exit then
  nip -1 swap dup lf-meta-thrown? 0= if throw then lf-meta-outcome ;
i8-typed 200 ofn constant e200
e200 try-pass made constant answer
T{ answer 56 ofn neg same? -> true }T
variable small  variable fulls  variable bad
: in-small ( e -- e' outcome )
  ar >r small @ to ar try-pass r> to ar ;
: arena-run ( j -- done? )
  lf-lit-arena made small !  e200 in-small
  small @ lf-lit-arena-free
  dup outcome-full = if 2drop 1 fulls +! false exit then
  outcome-ok <> if drop 1 bad +! true exit then answer same? 0= if 1 bad +! then true ;
: arena-runs ( -- ) 0 fulls ! 0 bad ! -1 begin 1+ dup arena-run until drop ;
T{ arena-runs fulls @ 0> bad @ -> true 0 }T
\ No heap allocation of its own (the arena is the caller's): the heap
\ sweep refuses none. Every term store room: full or the answer.
T{ e200 ' try-pass heap-sweep e200 ' try-pass room-sweep swept? -> 0 0 true }T

\ A throw out of xt (review M3 of simp batch 3): lf-lit-with-arena frees
\ the arena, then passes the throw on; the heap's blocks balance.
: boom ( arena -- ) drop 77 throw ;
T{ live-blocks @ ' boom 64 ' lf-lit-with-arena catch nip nip live-blocks @ rot - -> 77 0 }T

\ ---- 5. Sealed (review B3), last, as a context made seals the table:
\ a row then aborts before it writes, data space and the table unchanged.
: late-type ( -- ior ) s" 8 lv-unsigned: Late8 Late8.instOfNat" ['] evaluate catch
  dup if nip nip then ;
context-new throw constant sealed-context
T{ context-sealed? here late-type here rot = s" Late8" lf-lit-type -> true -2 true 0 }T

.( lit-values.fs: all tests passed) cr
bye
