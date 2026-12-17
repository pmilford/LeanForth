\ Literal values: the first file of the numerals library (docs/design/
\ LF_LIBRARIES.md, library 3; simp batch 3, task A1). Ports of Lean
\ 4.35.0's readers of literal values (src/lean/Lean/Meta/LitValues.lean:
\ 23-52) and, from one table, of the fixed-width integer types' fromExpr
\ (Meta/Tactic/Simp/BuiltinSimprocs/UInt.lean:25-27, SInt.lean:23-28)
\ and toExpr (Lean/ToExpr.lean:39-135).
\ - lf-raw-nat-value? ( e -- lit true | false ): getRawNatValue?: e, its
\   annotations taken off (consumeMData), a raw literal leaf.
\ - lf-of-nat-value? ( e c-addr u -- lit true | false ): getOfNatValue?:
\   e (its annotations off, as let_expr) is OfNat.ofNat T n _, whnfD T
\   headed by the constant named c-addr u and n (its annotations off) a
\   raw literal: n. (Lean also gives whnfD T, which no caller reads yet.)
\ - lf-neg-of-nat-value? ( e c-addr u -- lit true | false ): Neg.neg _ _ a
\   with a such an OfNat.ofNat (getIntValue?'s and SInt's second case).
\ - lf-nat-value? ( e -- lit true | false ): getNatValue?: a raw literal
\   or an OfNat.ofNat of Nat.
\ - lf-int-value? ( e -- lit neg? true | false ): getIntValue?: an
\   OfNat.ofNat of Int (neg? false) or the Neg.neg of one (true): lit or
\   -lit.
\ - lf-fin-value? ( e -- n v true | false ): getFinValue?: an
\   OfNat.ofNat of Fin m whose m through whnfD is a Nat value n above 0:
\   n and the raw literal's value mod n (Fin.ofNat), both literals.
\ - lf-lit-below-pow2? ( v n -- flag ): v < 2^n, for literals v and n
\   (by core/literals.fs's lf-lit-bits, the bit length).
\ - lf-int-pow ( i j arena -- k outcome ): Int's i ^ j with j a natural
\   number given as an integer (bigint.fs's bigint-pow of its magnitude).
\ The table: a row per type of Lean's two macros, unsigned UInt8-64
\ (declare_uint_simprocs, UInt.lean:94-100) and signed Int8-64
\ (declare_sint_simprocs, SInt.lean:120-126), and Int (no width, signed),
\ each with the instOfNat and instNeg its ToExpr instance names. USize
\ and ISize (System.Platform.numBits wide) have none: Lean has no
\ fromExpr for them; their simprocs (UInt.lean:102-120, SInt.lean:
\ 131-168) read getOfNatValue? directly.
\ - lf-lit-type ( c-addr u -- type | 0 ): the row of a type's name;
\   lf-lit-type-name ( type -- c-addr u ), lf-lit-type-width ( type -- n )
\   (bits, 0 for Int), lf-lit-type-signed? ( type -- flag ).
\ - lf-lit-from-expr? ( e type arena -- i true | false ): its fromExpr:
\   OfNat.ofNat T n _ is T.ofNat n, and for a signed type Neg.neg _ _ of
\   one T.ofInt (-n) (Int's is getIntValue?); i the value T.toInt (T.toNat
\   unsigned): n mod 2^w unsigned, Int.bmod by 2^w signed (two's
\   complement), unbounded for Int.
\ - lf-lit-wrap ( i type arena -- i' ): T.ofInt i read back so.
\ - lf-lit-to-expr ( i type arena -- e ): toExpr (T.ofInt i):
\   OfNat.ofNat.{0} T r (T.instOfNat r) for a value r >= 0, below 0
\   Neg.neg.{0} T T.instNeg of that term of -r (r a raw literal).
\ - lf-lit-nat-expr ( i -- e ): Nat's toExpr (mkNatLit) of an i >= 0;
\   lf-lit-raw ( i -- r ) the raw literal of an i >= 0 (Expr.lit).
\ - lf-lit-int ( lit arena -- i ): a literal's value, Int.ofNat of it.
\ - lf-lit-with-arena ( i*x xt cells -- j*x ): xt ( i*x arena -- j*x )
\   run on a fresh arena of cells, freed after it, after a throw too
\   (full when no heap is left for it).
\ Values are lib/bigint.fs's integers, made in the caller's arena
\ (core/literals.fs's lf-lit-arena and lf-lit-arena-free); a value lives
\ as long as the arena's part above it. Example: Int8's 200 is -56.
\   64 lf-lit-arena drop constant ar   s" Int8" lf-lit-type constant t8
\   200 ar n>bigint drop t8 ar lf-lit-wrap ar bigint>decimal drop type
\   ar lf-lit-arena-free   \ prints -56
\ Throws as meta-must.fs's words do: full when the arena or a store has
\ no room. Untrusted: a caller proposes terms the kernel checks. State:
\ none; the table is laid while loading (a row after a context is made
\ aborts) and only read after. Loads in
\ decimal whatever BASE is, then restores it.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ../../lib/lib.fs
require ../../lib/bytes.fs
require ../../lib/name-table.fs
require ../../lib/context.fs
require ../../lib/bigint.fs
require ../../core/terms.fs
require ../../core/literals.fs
require ../../core/nat-ops.fs
require ../../core/annotations.fs
require ../../core/generation-handles.fs
require ../term-eqv.fs
require ../meta-must.fs
require ../app-builder.fs
require ../nat-offset.fs

\ ---- LitValues.lean's readers.
: lf-raw-nat-value? ( e -- lit true | false )
  lf-annot-strip dup lf-lit-leaf? if true else drop false then ;
\ OfNat.ofNat T n _, its annotations off (as let_expr): T and n.
: lv-parts ( e -- t n true | false )
  lf-meta-cleanup-annotations dup 3 s" OfNat.ofNat" lf-meta-app-of?
  if dup 0 3 lf-meta-nth-arg swap 1 3 lf-meta-nth-arg true else drop false then ;
: lv-type? ( t c-addr u -- flag ) 2>r lf-whnf-d! lf-meta-head 2r> lf-meta-const-named? ;
: lf-lit-raw-if ( n flag -- lit true | false ) if lf-raw-nat-value? else drop false then ;
: lf-of-nat-value? ( e c-addr u -- lit true | false )
  2>r lv-parts if swap 2r> lv-type? lf-lit-raw-if else 2r> 2drop false then ;
: lv-neg-arg ( e -- a true | false )
  lf-meta-cleanup-annotations dup 3 s" Neg.neg" lf-meta-app-of?
  if 2 3 lf-meta-nth-arg true else drop false then ;
: lf-neg-of-nat-value? ( e c-addr u -- lit true | false )
  rot lv-neg-arg if -rot lf-of-nat-value? else 2drop false then ;
: lf-nat-value? ( e -- lit true | false )
  lf-annot-strip dup lf-raw-nat-value? if nip true else s" Nat" lf-of-nat-value? then ;
\ An OfNat.ofNat of the type named by the counted string cs (neg?
\ false), or the Neg.neg of one (true).
: lv-signed-value? ( e cs -- lit neg? true | false )
  2dup count lf-of-nat-value? if nip nip false true exit then
  count lf-neg-of-nat-value? if true true else false then ;
: lf-int-value? ( e -- lit neg? true | false ) c" Int" lv-signed-value? ;
\ Fin m's m, through whnfD a Nat value above 0.
: lv-fin-bound ( t -- n true | false )
  lf-whnf-d! dup lf-meta-head s" Fin" lf-meta-const-named? 0= if drop false exit then
  lf-term-second@ lf-whnf-d! lf-nat-value? 0= if false exit then
  dup 0 lf-lit-u> dup 0= if nip then ;
: lf-fin-value? ( e -- n v true | false )
  lv-parts 0= if false exit then swap lv-fin-bound 0= if drop false exit then
  swap lf-raw-nat-value? 0= if drop false exit then over 5 lf-nat-lit-op lf-must true ;

\ ---- v < 2^n (core/literals.fs's lf-lit-bits); a width of more than
\ one limb is beyond any literal's length.
: lf-lit-below-pow2? ( v n -- flag )
  dup lf-lit-small? if lf-lit-cell swap lf-lit-bits u< 0= else 2drop true then ;

\ ---- The table: a type's width (0 none) and signedness, then its
\ instOfNat and instNeg names (counted; instNeg empty for unsigned).
begin-structure /lv-row
  field: lv-width   field: lv-signed
end-structure
align here 0 , 0 , constant lv-types   \ a name table (lib/name-table.fs)
\ Rows are laid only while loading: one after a context is made (lib/
\ context.fs's context-sealed?) aborts before it writes (review B3).
: lv-open ( -- ) context-sealed? abort" lit-values: a type after context-new" ;
: lv-row ( width signed? "type" "instOfNat" -- )
  lv-open parse-name lv-types name-entry align swap , , parse-name counted, ;
: lv-unsigned: ( width "type" "instOfNat" -- ) false lv-row s" " counted, ;
: lv-signed: ( width "type" "instOfNat" "instNeg" -- ) true lv-row parse-name counted, ;
0  lv-signed:   Int    instOfNat       Int.instNegInt
8  lv-unsigned: UInt8  UInt8.instOfNat
16 lv-unsigned: UInt16 UInt16.instOfNat
32 lv-unsigned: UInt32 UInt32.instOfNat
64 lv-unsigned: UInt64 UInt64.instOfNat
8  lv-signed:   Int8   Int8.instOfNat  Int8.instNeg
16 lv-signed:   Int16  Int16.instOfNat Int16.instNeg
32 lv-signed:   Int32  Int32.instOfNat Int32.instNeg
64 lv-signed:   Int64  Int64.instOfNat Int64.instNeg
: lf-lit-type ( c-addr u -- type | 0 ) lv-types name-table-find ;
: lf-lit-type-name ( type -- c-addr u ) name-entry-name ;
: lf-lit-type-width ( type -- n ) name-entry-data lv-width @ ;
: lf-lit-type-signed? ( type -- flag ) name-entry-data lv-signed @ ;
: lv-cs ( type -- cs ) cell+ ;   \ its counted name (name-table.fs's entry layout)
: lv-names ( type -- c-addr ) name-entry-data /lv-row + ;
: lv-inst-of-nat ( type -- c-addr u ) lv-names count ;
: lv-inst-neg ( type -- c-addr u ) lv-names counted-next count ;

\ ---- Values in the arena: T.ofInt, then fromExpr.
: lv-modulus ( type arena -- m )   \ 2^w
  swap lf-lit-type-width over u>big lf-must 2 2 pick n>bigint lf-must
  swap rot bigint-pow lf-must ;
: lv-mod ( i type arena -- i' )
  over lf-lit-type-signed? >r tuck lv-modulus swap r>
  if swap bigint-magnitude swap bigint-bmod else bigint-emod then lf-must ;
: lf-lit-wrap ( i type arena -- i' ) over lf-lit-type-width if lv-mod else 2drop then ;
: lv-big ( lit arena -- i arena ) tuck lf-lit>big lf-must over nat>bigint lf-must swap ;
: lf-lit-int ( lit arena -- i ) lv-big drop ;
: lv-int ( lit neg? arena -- i )
  swap >r lv-big r> if bigint-negate lf-must else drop then ;
: lv-value? ( e type -- lit neg? true | false )
  dup lf-lit-type-signed? if lv-cs lv-signed-value? exit then
  lf-lit-type-name lf-of-nat-value? if false true else false then ;
: lv-from ( lit neg? type arena -- i ) tuck 2>r lv-int 2r> lf-lit-wrap ;
: lf-lit-from-expr? ( e type arena -- i true | false )
  >r tuck lv-value? if rot r> lv-from true else drop r> drop false then ;

\ Int's i ^ j (HPow Int Nat Int, Int.pow): j a natural number as an
\ integer, by its magnitude (simp's Int.reducePow, omega's groundInt?).
: lf-int-pow ( i j arena -- k outcome ) >r bigint-magnitude r> bigint-pow ;

\ ---- toExpr.
: lv-const ( c-addr u -- e ) lf-level-zero-node lf-mk-const1 ;   \ c.{0}
: lf-lit-raw ( i -- r ) bigint-magnitude lf-hterm-big lf-made-term lf-must ;
: lf-lit-nat-expr ( i -- e ) lf-lit-raw lf-meta-nat-of-lit! ;
: lv-type-const ( type -- t ) lf-lit-type-name lf-mk-const0 ;
: lv-inst ( r type -- e ) lv-inst-of-nat lf-mk-const0 swap lf-mk-app ;
: lv-applied ( f type -- f' ) lv-type-const lf-mk-app ;   \ f T
: lv-numeral ( r type -- e )   \ OfNat.ofNat.{0} T r (T.instOfNat r)
  2dup lv-inst >r s" OfNat.ofNat" lv-const swap lv-applied swap lf-mk-app r> lf-mk-app ;
: lv-neg-head ( type -- f )   \ Neg.neg.{0} T T.instNeg
  s" Neg.neg" lv-const over lv-applied swap lv-inst-neg lf-mk-const0 lf-mk-app ;
: lv-negative ( e type -- e' ) lv-neg-head swap lf-mk-app ;
: lv-expr ( i type -- e )
  swap dup bigint-sign 0< >r lf-lit-raw over lv-numeral swap
  r> if lv-negative else drop then ;
: lf-lit-to-expr ( i type arena -- e ) over >r lf-lit-wrap r> lv-expr ;

\ ---- Scratch arenas.
: lv-run ( i*x xt arena -- j*x ) dup >r swap catch r> lf-lit-arena-free throw ;
: lf-lit-with-arena ( i*x xt cells -- j*x ) lf-lit-arena lf-must lv-run ;

base !   \ the BASE this file was loaded with
