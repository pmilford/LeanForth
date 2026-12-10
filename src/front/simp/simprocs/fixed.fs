\ Lean 4.35.0's simprocs of the fixed-width integer types (simp batch 3,
\ task A2), ports for simp/simprocs.fs from one table: the members of
\ Lean's two macros, declare_uint_simprocs (src/lean/Lean/Meta/Tactic/
\ Simp/BuiltinSimprocs/UInt.lean:18-87, for UInt8-64) and
\ declare_sint_simprocs (SInt.lean:18-113, for Int8-64), laid for each
\ type of num/lit-values.fs's table, and USize's and ISize's own
\ (UInt.lean:113-120, SInt.lean:135-168). simprocs/int.fs lays Int's
\ (Int.lean) from the same words.
\ - A body reads its operands by fromExpr (lit-values.fs's
\   lf-lit-from-expr?: getOfNatValue?, for a signed type also the
\   Neg.neg of one; Int's is getIntValue?) or Nat.fromExpr?
\   (getNatValue?), computes on the values (lib/bigint.fs) and answers:
\   reduceBin (Add, Mul, Sub; Div and Mod, Euclid's, of UInt and Int):
\   done with toExpr of the result (T.ofInt: wrapped), no proof;
\   reduceBinPred (LT, LE, GT, GE, Eq, Ne): evalPropStep (simprocs.fs's
\   lf-simp-eval-prop); reduceBoolPred (BEq, BNe): Bool.true or
\   Bool.false; reduceNeg: e itself when its operand is an OfNat.ofNat
\   with three arguments (Lean keeps Neg.neg), else toExpr of -v;
\   reduceOfNat, reduceOfNatLT, reduceOfInt, reduceOfIntLE: toExpr of
\   T.ofNat or T.ofInt of the Nat or Int value; reduceToInt: Int's
\   toExpr; reduceToNat, reduceToNatClampNeg: mkNatLit. An operand with
\   no value: continue.
\ - ISize.reduceToInt, ISize.reduceToNatClampNeg, USize.reduceToNat:
\   OfNat.ofNat T n _ with n below the bound (2^31; USize 2^32, UInt32.
\   size), or (ISize) Neg.neg _ _ of one with n at most 2^31: done with
\   Int's toExpr of n or -n, mkNatLit of n (of 0 for the Neg.neg), by
\   the lemma T.f_ofNat_of_lt or T.f_neg_ofNat_of_le applied to mkNatLit
\   n and mkDecideProof of n < bound or n <= bound (mkLT, mkLE: LT.lt or
\   LE.le of Nat with instLTNat or instLENat); else continue.
\ Not ported (simprocs/guards.fs's rows): the signed types' reduceDiv and
\ reduceMod (BitVec.sdiv and srem: Int.tdiv and tmod, which lib/
\ bigint.fs lacks). Every computation runs in a scratch arena of
\ sf-cells cells (lit-values.fs's lf-lit-with-arena), freed after it: a
\ value beyond it is full, never an answer. Throws as meta-must.fs's
\ words do. Untrusted: a simproc only proposes a step; the kernel checks
\ every term and proof. State: none; the entries, records, names and
\ rows are laid while loading (a row after a context is made aborts) and
\ only read after.
\ Loads in decimal whatever BASE is, then restores it.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ../../../lib/lib.fs
require ../../../lib/bytes.fs
require ../../../lib/bounds.fs
require ../../../lib/bigint.fs
require ../../../core/terms.fs
require ../../../core/literals.fs
require ../../../core/nat-ops.fs
require ../../nat-offset.fs
require ../../app-builder.fs
require ../../num/lit-values.fs
require ../types.fs
require ../simprocs.fs

4096 constant sf-cells   \ a body's scratch arena
s" Int" lf-lit-type constant sf-int-row

\ ---- A row's record (its x): the reader and the maker of its body, the
\ type its operands are read as, the type of its result, its operation.
begin-structure /sf
  field: sf-read   field: sf-make   field: sf-type   field: sf-out   field: sf-op
end-structure
: sf-made ( e values rec arena -- e' h step ) over sf-make @ execute ;
: sf-body ( e rec arena -- e' h step ) 2>r dup 2r@ over sf-read @ execute
  if 2r> sf-made else 2r> 2drop lf-simp-pass then ;
: sf-run ( e rec -- e' h step ) ['] sf-body sf-cells lf-lit-with-arena ;
: sf-ofnat? ( a -- flag ) 3 s" OfNat.ofNat" lf-meta-app-of? ;
: sf-neg-run ( e rec -- e' h step )
  over lf-term-second@ sf-ofnat? if drop lf-simp-none lf-simp-done else sf-run then ;

\ ---- Readers ( e rec arena -- values true | false ).
: sf-of ( a rec arena -- i true | false ) swap sf-type @ swap lf-lit-from-expr? ;
: sf-nat-of ( a arena -- i true | false )
  swap lf-nat-value? if swap lf-lit-int true else drop false then ;
: sf-arg? ( e rec arena -- i true | false ) rot lf-term-second@ -rot sf-of ;
: sf-first? ( e rec arena -- i true | false ) rot 0 lf-meta-app-arg -rot sf-of ;
: sf-nat-arg? ( e rec arena -- i true | false ) nip swap lf-term-second@ swap sf-nat-of ;
: sf-nat-first? ( e rec arena -- i true | false )
  nip swap 0 lf-meta-app-arg swap sf-nat-of ;
\ Two operands (appFn!.appArg!, appArg!), the second read by xt.
: sf-second ( i b rec arena -- i j true | false ) sf-of dup 0= if nip then ;
: sf-nat-second ( i b rec arena -- i j true | false ) nip sf-nat-of dup 0= if nip then ;
: sf-pair ( e rec arena xt -- i j true | false ) >r 2>r lf-meta-args2 swap 2r@ sf-of
  if swap 2r> r> execute else drop 2r> 2drop r> drop false then ;
: sf-two? ( e rec arena -- i j true | false ) ['] sf-second sf-pair ;
: sf-int-nat? ( e rec arena -- i j true | false ) ['] sf-nat-second sf-pair ;

\ ---- Makers ( e values rec arena -- e' h step ); an operation takes
\ the values and the arena and gives the result and an outcome.
: sf-apply ( i*x rec arena -- k ) swap sf-op @ execute lf-must ;
: sf-dsimp ( e e' -- e' h step ) nip lf-simp-none lf-simp-done ;
: sf-done ( e i rec arena -- e' h step ) swap sf-out @ swap lf-lit-to-expr sf-dsimp ;
: sf-op-done ( e i*x rec arena -- e' h step ) 2dup 2>r sf-apply 2r> sf-done ;
: sf-nat-done ( e i rec arena -- e' h step ) sf-apply lf-lit-nat-expr sf-dsimp ;
: sf-holds ( i j rec -- flag ) sf-op @ >r bigint-compare r> execute ;
: sf-pred ( e i j rec arena -- e' h step ) drop sf-holds lf-simp-eval-prop ;
: sf-bool ( e i j rec arena -- e' h step ) drop sf-holds sp-bool sf-dsimp ;
\ Operations: the value itself, Int.toNat's clamp, compare's tests.
: sf-same ( i arena -- i outcome ) drop outcome-ok ;
: sf-clamp ( i arena -- i' outcome )
  over bigint-sign 0< if nip 0 swap n>bigint else drop outcome-ok then ;
: sf-le ( n -- flag ) 1 < ;
: sf-ge ( n -- flag ) -1 > ;

\ ---- A macro's members: entries, each its operation, the types read
\ and made (0: the row's own), body, reader, maker, arity and kind (all
\ post), then its declaration (a leading . for T.) and its name's tail;
\ a list of them ends with sf-end.
begin-structure /sfe
  field: sfe-dsimp  field: sfe-n  field: sfe-make  field: sfe-read
  field: sfe-body   field: sfe-out  field: sfe-in  field: sfe-op
end-structure
: sf-e: ( op in out body read make n dsimproc? "decl" "tail" -- )
  align 8 0 do , loop parse-name counted, parse-name counted, ;
: sf-end ( -- ) align 5 0 do 0 , loop ;
: sf-bin: ( op "decl" "tail" -- )
  0 0 ['] sf-run ['] sf-two? ['] sf-op-done 6 true sf-e: ;
: sf-pred: ( op n "decl" "tail" -- )
  >r 0 0 ['] sf-run ['] sf-two? ['] sf-pred r> false sf-e: ;
: sf-bpred: ( op "decl" "tail" -- ) 0 0 ['] sf-run ['] sf-two? ['] sf-bool 4 true sf-e: ;
: sfe-decl ( entry -- c-addr ) /sfe + ;
: sfe-tail ( entry -- c-addr ) sfe-decl counted-next ;
: sfe-next ( entry -- entry' ) sfe-tail counted-next ;
: sfe-kind ( entry -- n pre? dsimproc? ) dup sfe-n @ false rot sfe-dsimp @ ;

\ ---- Laying a type's rows: the record, then the row (simprocs.fs's
\ lf-simproc-row) named T.tail; the names T.tail and T.decl joined in
\ data space (no buffer: review B3), only while loading - a row after a
\ context is made aborts first (simprocs.fs's sp-open).
: sf-dotted, ( c-addr u type -- c-addr' u' )
  here >r lf-lit-type-name bytes, bytes, r> here over - ;
: sf-dotted? ( c-addr u -- flag ) 1 min s" ." compare 0= ;
: sf-decl ( c-addr u type -- c-addr' u' )
  >r 2dup sf-dotted? r> swap if sf-dotted, else drop then ;
: sf-names ( entry type -- c-addr u c-addr2 u2 )
  over sfe-decl count 2 pick sf-decl 2swap swap sfe-tail count rot sf-dotted, ;
: sf-in-out ( entry type -- )   \ the entry's types, 0 the row's own
  over sfe-in @ over first-nonzero , swap sfe-out @ swap first-nonzero , ;
: sf-rec, ( entry type -- rec ) align here >r over sfe-read @ , over sfe-make @ ,
  over >r sf-in-out r> sfe-op @ , r> ;
: sf-row ( entry type -- ) sp-open 2dup sf-names 2>r 2>r over sfe-body @ -rot
  over >r sf-rec, r> sfe-kind 2r> 2r> lf-simproc-row ;
: sf-declare ( type list -- )
  begin dup sfe-body @ while 2dup swap sf-row sfe-next repeat 2drop ;

\ ---- The members (UInt.lean:48-79, SInt.lean:53-105, Int.lean).
align here
' bigint+ sf-bin: HAdd.hAdd .reduceAdd
' bigint* sf-bin: HMul.hMul .reduceMul
' bigint- sf-bin: HSub.hSub .reduceSub
' 0< 4 sf-pred: LT.lt .reduceLT
' sf-le 4 sf-pred: LE.le .reduceLE
' 0> 4 sf-pred: GT.gt .reduceGT
' sf-ge 4 sf-pred: GE.ge .reduceGE
' 0= 3 sf-pred: Eq .reduceEq
' 0<> 3 sf-pred: Ne .reduceNe
' 0= sf-bpred: BEq.beq .reduceBEq
' 0<> sf-bpred: bne .reduceBNe
sf-end constant sf-common
align here   \ UInt's and Int's: Nat's division, Int.ediv and emod
' bigint-ediv sf-bin: HDiv.hDiv .reduceDiv
' bigint-emod sf-bin: HMod.hMod .reduceMod
sf-end constant sf-euclid
align here
' bigint-negate 0 0 ' sf-neg-run ' sf-arg? ' sf-op-done 3 true
sf-e: Neg.neg .reduceNeg
sf-end constant sf-negation
align here
' sf-same 0 0 ' sf-run ' sf-nat-arg? ' sf-op-done 1 true sf-e: .ofNat .reduceOfNat
sf-end constant sf-of-nat
align here
' sf-same 0 0 ' sf-run ' sf-nat-first? ' sf-op-done 2 true
sf-e: .ofNatLT .reduceOfNatLT
' sf-same 0 0 ' sf-run ' sf-arg? ' sf-nat-done 1 true sf-e: .toNat .reduceToNat
sf-end constant sf-unsigned
align here
' sf-same sf-int-row 0 ' sf-run ' sf-first? ' sf-op-done 3 true
sf-e: .ofIntLE .reduceOfIntLE
' sf-same sf-int-row 0 ' sf-run ' sf-arg? ' sf-op-done 1 true
sf-e: .ofInt .reduceOfInt
' sf-same 0 sf-int-row ' sf-run ' sf-arg? ' sf-op-done 1 true
sf-e: .toInt .reduceToInt
' sf-clamp 0 0 ' sf-run ' sf-arg? ' sf-nat-done 1 true
sf-e: .toNatClampNeg .reduceToNatClampNeg
sf-end constant sf-signed
: sf-shared ( type list -- type ) over swap sf-declare ;
\ A type's rows: the common members, list, OfNat's, then list2.
: sf-family ( c-addr u list list2 -- ) 2swap lf-lit-type sf-common sf-shared
  rot sf-shared sf-of-nat sf-shared swap sf-declare ;
: sf-uint ( c-addr u -- ) sf-euclid sf-unsigned sf-family ;
: sf-sint ( c-addr u -- ) sf-negation sf-signed sf-family ;
s" UInt8" sf-uint  s" UInt16" sf-uint  s" UInt32" sf-uint  s" UInt64" sf-uint
s" Int8" sf-sint   s" Int16" sf-sint   s" Int32" sf-sint   s" Int64" sf-sint

\ ---- ISize and USize: a record of the bound, the result's maker, the
\ type's name and the two lemmas (the second - : no Neg.neg case).
begin-structure /sz
  field: sz-bound   field: sz-result
end-structure
: sz: ( bound result "type" "lemma" "lemma2" -- sz ) align here >r swap , ,
  parse-name counted, parse-name counted, parse-name counted, r> ;
: sz-type ( sz -- c-addr u ) /sz + count ;
: sz-lemma ( neg? sz -- c-addr u ) /sz + counted-next swap if counted-next then count ;
: sz-signed? ( sz -- flag ) true swap sz-lemma s" -" compare 0<> ;
\ The reading: n false (n < bound) or n true (a Neg.neg, n <= bound).
: sz-at-most ( lit u -- lit true | false )
  over swap lf-lit-u> if drop false else true then ;
: sz-pos ( lit sz -- lit false true | false )
  sz-bound @ 1- sz-at-most dup if false swap then ;
: sz-neg ( a sz -- lit true true | false ) tuck sz-type lf-neg-of-nat-value?
  if swap sz-bound @ sz-at-most dup if true swap then else drop false then ;
: sz-read ( a sz -- lit neg? true | false ) 2dup sz-type lf-of-nat-value?
  if -rot nip sz-pos exit then dup sz-signed? if sz-neg else 2drop false then ;
\ The proof: lemma ne (mkDecideProof (rel ne (mkNatLit bound))).
: sz-ne ( lit -- ne ) lf-meta-nat-of-lit lf-must ;
: sz-bound-e ( sz -- e ) sz-bound @ lf-nat-lit lf-must sz-ne ;
: sz-rel-names ( neg? -- c-addr u c-addr2 u2 )
  if s" LE.le" s" instLENat" else s" LT.lt" s" instLTNat" then ;
: sz-rel-of ( c-addr u -- f )
  lf-level-zero-node lf-mk-const1 s" Nat" lf-mk-const0 lf-mk-app ;
: sz-rel-head ( neg? -- f )   \ rel.{0} Nat inst
  sz-rel-names 2>r sz-rel-of 2r> lf-mk-const0 lf-mk-app ;
: sz-rel ( a b neg? -- p ) sz-rel-head -rot 2 lf-mk-app-n ;
: sz-decided ( ne neg? sz -- ne h ) >r over r> sz-bound-e rot sz-rel lf-mk-decide-proof ;
: sz-proof ( lit neg? sz -- h ) 2dup sz-lemma lf-mk-const0 >r rot sz-ne -rot sz-decided
  r> -rot 2 lf-mk-app-n ;
\ The results ( lit neg? -- e ): Int's toExpr of n or -n; mkNatLit of n or 0.
: sz-int-in ( lit neg? arena -- e ) >r swap r@ lf-lit-int swap
  if r@ bigint-negate lf-must then sf-int-row r> lf-lit-to-expr ;
: sz-int ( lit neg? -- e ) ['] sz-int-in sf-cells lf-lit-with-arena ;
: sz-nat ( lit neg? -- e ) if drop 0 lf-nat-lit lf-must then sz-ne ;
: sz-made ( lit neg? sz -- e' h step ) >r 2dup r@ sz-result @ execute -rot
  r> sz-proof lf-simp-done ;
: sf-size ( e sz -- e' h step )
  over lf-term-second@ over sz-read if 2swap nip sz-made else drop lf-simp-pass then ;
\ The bounds as cells: 64-bit cells assumed (the project's Gforth hosts;
\ review m5): 1 32 LSHIFT is ambiguous on 32-bit cells, where 2^32 would
\ need a bignum literal.
1 31 lshift constant sf-2^31   1 32 lshift constant sf-2^32
sf-2^31 ' sz-int sz: ISize ISize.toInt_ofNat_of_lt ISize.toInt_neg_ofNat_of_le
' sf-size swap 1 false false lf-simproc: ISize.toInt ISize.reduceToInt
sf-2^31 ' sz-nat
sz: ISize ISize.toNatClampNeg_ofNat_of_lt ISize.toNatClampNeg_neg_ofNat_of_le
' sf-size swap 1 false false lf-simproc: ISize.toNatClampNeg ISize.reduceToNatClampNeg
sf-2^32 ' sz-nat sz: USize USize.toNat_ofNat_of_lt_32 -
' sf-size swap 1 false false lf-simproc: USize.toNat USize.reduceToNat

base !   \ the BASE this file was loaded with
