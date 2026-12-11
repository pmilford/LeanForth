\ Unit tests of the fixed-width integer and Int simprocs (simp batch 3,
\ task A2: src/front/simp/simprocs/fixed.fs, int.fs) and app-builder.fs's
\ lf-mk-decide-proof, over the simp slice with hand-made terms, by the
\ classes of docs/development/TEST_COVERAGE_REVIEW.md:
\ 1. interfaces: each family's rows, their declarations, arities and
\    kinds; the guards left (signed Div and Mod);
\ 2. outcomes: each body's done and continue; wrap and sign at 127/-128,
\    255, 2^63, 2^64; reduceNeg keeping an OfNat.ofNat's Neg.neg; USize's
\    bound 2^32 (continue at 2^32), ISize's < and <= at 2^31; the proofs'
\    terms; evalPropStep's True and False;
\ 3. resources: every heap allocation (the scratch arena) and every term
\    store room refused in turn: full or the answer.
\ Nothing here accepts a theorem: only the kernel's check does.
include ../../../support/heap-watch.fs
require ../../../support/tester.fs
include ../../../support/meta-sweeps.fs
require ../../../../src/load/checker.fs
require ../../../../src/load/front.fs
require ../../../../src/cli/check-lf.fs
decimal

4000000 lf-term-capacity! drop  100000 lf-cref-capacity! drop
T{ s" tests/front/simp-slice.ndjson" true lfc-library-open -> outcome-ok }T
lf-author-begin
T{ s" tests/front/simp-slice.elab.ndjson" lfc-elab-file! lfc-elab-read lfc-rooms
   -> outcome-ok outcome-ok }T
: made ( x outcome -- x ) ok? 0= abort" simp-fixed: not made" ;
: c0 ( c-addr u -- e ) lf-mk-const0 ;
: binder ( type c-addr u -- fvar )
  lfa-intern swap lf-lctx-local made tuck swap 0 lf-local-new made
  lf-mctx-view swap lf-view-push made lf-mctx-view! ;
s" Int8" c0 s" x" binder constant x0
: raw ( u -- e ) lf-nat-lit made ;
: big ( c-addr u -- e ) lf-hterm-decimal lf-made-term made ;
: same? ( e e' -- flag ) lf-meta-eqv drop ;
: head? ( e c-addr u -- flag ) rot lf-meta-head -rot lf-meta-const-named? ;
\ Terms of a type: its name, instOfNat and instNeg.
variable ty  variable inst  variable negi
: typed ( c-addr u c-addr2 u2 c-addr3 u3 -- ) c0 negi ! c0 inst ! c0 ty ! ;
: i8 ( -- ) s" Int8" s" Int8.instOfNat" s" Int8.instNeg" typed ;
: u8 ( -- ) s" UInt8" s" UInt8.instOfNat" s" -" typed ;
: i64 ( -- ) s" Int64" s" Int64.instOfNat" s" Int64.instNeg" typed ;
: u64 ( -- ) s" UInt64" s" UInt64.instOfNat" s" -" typed ;
: int ( -- ) s" Int" s" instOfNat" s" Int.instNegInt" typed ;
: isize ( -- ) s" ISize" s" ISize.instOfNat" s" ISize.instNeg" typed ;
: usize ( -- ) s" USize" s" USize.instOfNat" s" -" typed ;
: ofn-of ( r -- e )
  s" OfNat.ofNat" 0 1 lf-mk-const ty @ lf-mk-app over lf-mk-app inst @ rot lf-mk-app lf-mk-app ;
: ofn ( u -- e ) raw ofn-of ;
: neg ( e -- e' ) s" Neg.neg" 0 1 lf-mk-const ty @ lf-mk-app negi @ lf-mk-app swap lf-mk-app ;
: nat# ( u -- e ) raw lf-meta-nat-of-lit made ;
\ HOp.hOp T T T i a b (the instance not read), Rel T i a b, Eq T a b.
: bin ( a b c-addr u -- e ) 0 0 0 3 lf-mk-const ty @ dup dup 3 lf-mk-app-n ty @ lf-mk-app -rot 2 lf-mk-app-n ;
: rel ( a b c-addr u -- e ) 0 1 lf-mk-const ty @ lf-mk-app ty @ lf-mk-app -rot 2 lf-mk-app-n ;
: eq ( a b -- e ) s" Eq" 0 1 lf-mk-const ty @ lf-mk-app -rot 2 lf-mk-app-n ;
: un ( a c-addr u -- e ) c0 swap lf-mk-app ;
: entry ( c-addr u -- entry ) sp-ports name-table-find ;
: on ( e c-addr u -- e' h step ) entry sp-call ;
: dval ( e' h step -- e' ) lf-simp-done <> abort" not done" lf-simp-none? 0= abort" a proof" ;
: passed? ( e e' h step -- flag ) lf-simp-continue = swap lf-simp-none? and -rot = and ;
: cont? ( e c-addr u -- flag ) 2>r dup 2r> on passed? ;
: caught ( e xt -- e' outcome )
  catch ?dup if nip -1 swap dup lf-meta-thrown? 0= if throw then lf-meta-outcome else outcome-ok then ;

\ ---- 1. Interfaces: every member a row of its body; the declarations
\ T.f made from the type's name; arities and kinds as Lean declares them.
: row-xt ( c-addr u -- xt ) entry sp-data sp-xt @ ;
T{ s" Int8.reduceAdd" row-xt s" UInt64.reduceDiv" row-xt s" Int.reduceBmod" row-xt
   -> ' sf-run dup dup }T
T{ s" Int8.reduceNeg" row-xt s" Int.reduceNeg" row-xt s" ISize.reduceToInt" row-xt
   s" ISize.reduceToNatClampNeg" row-xt s" USize.reduceToNat" row-xt
   -> ' sf-neg-run dup ' sf-size dup dup }T
T{ s" Int8.reduceDiv" row-xt s" Int32.reduceMod" row-xt s" Int.reduceTDiv" row-xt
   -> ' sp-lit-port dup dup }T
: decl ( c-addr u -- c-addr2 u2 n ) entry dup sp-decl rot sp-data sp-n @ ;
T{ s" UInt16.reduceOfNatLT" decl -rot s" UInt16.ofNatLT" compare s" Int64.reduceOfIntLE" decl
   -rot s" Int64.ofIntLE" compare -> 2 0 3 0 }T
T{ s" Int32.reduceToNatClampNeg" decl -rot s" Int32.toNatClampNeg" compare s" Int.reduceAbs" decl
   -rot s" Int.natAbs" compare -> 1 0 1 0 }T
: kind ( c-addr u -- pre? dsimproc? ) entry sp-data dup sp-pre @ swap sp-dsimp @ ;
T{ s" Int8.reduceAdd" kind s" UInt8.reduceLT" kind s" UInt8.reduceBEq" kind s" USize.reduceToNat" kind
   -> false true false false false true false false }T

\ ---- 2. reduceBin: toExpr of the operation, wrapped (T.ofInt); an
\ operand with no value continue.
: r-add ( a b -- e' ) s" HAdd.hAdd" bin s" Int8.reduceAdd" on dval ;
T{ i8 100 ofn 50 ofn r-add 106 ofn neg same? 127 ofn 1 ofn r-add 128 ofn neg same? -> true true }T
T{ i8 200 ofn 0 ofn r-add 56 ofn neg same? 1 ofn neg 1 ofn r-add 0 ofn same? -> true true }T
T{ i8 x0 1 ofn s" HAdd.hAdd" bin s" Int8.reduceAdd" cont? 1 ofn x0 s" HAdd.hAdd" bin
   s" Int8.reduceAdd" cont? -> true true }T
T{ i8 0 ofn 1 ofn s" HSub.hSub" bin s" Int8.reduceSub" on dval 1 ofn neg same?
   16 ofn 16 ofn s" HMul.hMul" bin s" Int8.reduceMul" on dval 0 ofn same? -> true true }T
T{ u8 255 ofn 1 ofn s" HAdd.hAdd" bin s" UInt8.reduceAdd" on dval 0 ofn same?
   0 ofn 1 ofn s" HSub.hSub" bin s" UInt8.reduceSub" on dval 255 ofn same? -> true true }T
: u8-op ( u1 u2 c-addr u c-addr2 u2 -- e' ) 2>r 2>r ofn swap ofn swap 2r> bin 2r> on dval ;
T{ u8 7 2 s" HDiv.hDiv" s" UInt8.reduceDiv" u8-op 3 ofn same?
   7 0 s" HDiv.hDiv" s" UInt8.reduceDiv" u8-op 0 ofn same? -> true true }T
T{ u8 7 0 s" HMod.hMod" s" UInt8.reduceMod" u8-op 7 ofn same?
   7 2 s" HMod.hMod" s" UInt8.reduceMod" u8-op 1 ofn same? -> true true }T
\ 2^63 and 2^64: Int64's 2^63 - 1 + 1 is -2^63; UInt64's 2^64 - 1 + 1 is 0.
: 2^63 ( -- e ) s" 9223372036854775808" big ;
T{ i64 s" 9223372036854775807" big ofn-of 1 ofn s" HAdd.hAdd" bin s" Int64.reduceAdd" on dval
   2^63 ofn-of neg same? -> true }T
T{ u64 s" 18446744073709551615" big ofn-of 1 ofn s" HAdd.hAdd" bin s" UInt64.reduceAdd" on dval
   0 ofn same? -> true }T
\ Int: no wrap; / and % Euclid's (-7 / 2 = -4, -7 % 2 = 1).
T{ int 7 ofn neg 2 ofn s" HDiv.hDiv" bin s" Int.reduceDiv" on dval 4 ofn neg same?
   7 ofn neg 2 ofn s" HMod.hMod" bin s" Int.reduceMod" on dval 1 ofn same? -> true true }T
T{ int s" 9223372036854775807" big ofn-of 1 ofn s" HAdd.hAdd" bin s" Int.reduceAdd" on dval
   2^63 ofn-of same? -> true }T

\ ---- reduceBinPred: evalPropStep, True or False by eq_true_of_decide or
\ eq_false_of_decide; signed values compare as Int's.
\ The verdict (sf-holds, of the values as Int's: signed ones below 0).
4096 lf-lit-arena made constant ar
: z ( n -- i ) ar n>bigint made ;
: holds ( i j c-addr u -- flag ) entry sp-data sp-x @ sf-holds ;
T{ -1 z 0 z s" Int8.reduceLT" holds 0 z 0 z s" Int8.reduceLT" holds -> true false }T
T{ 0 z 0 z s" Int8.reduceLE" holds 1 z 0 z s" Int8.reduceLE" holds -> true false }T
T{ 1 z 0 z s" Int8.reduceGT" holds 0 z 0 z s" Int8.reduceGT" holds -> true false }T
T{ 0 z 0 z s" Int8.reduceGE" holds -1 z 0 z s" Int8.reduceGE" holds -> true false }T
T{ 3 z 3 z s" UInt8.reduceEq" holds 3 z 4 z s" UInt8.reduceEq" holds -> true false }T
T{ 3 z 4 z s" Int.reduceNe" holds 3 z 3 z s" Int.reduceNe" holds -> true false }T
\ Both operands values: evalPropStep (its mkDecide: the slice has no
\ Decidable instance of Int8's <, so it refuses here; the Init harness
\ checks its terms); one with no value continue.
: pred ( e c-addr u -- e' h step ) entry sp-call ;
: pred-e ( e -- e' ) s" Int8.reduceLT" pred 2drop ;
T{ i8 1 ofn neg 0 ofn s" LT.lt" rel ' pred-e caught nip outcome-ok = -> false }T
T{ i8 x0 0 ofn s" LT.lt" rel s" Int8.reduceLT" cont? u8 0 ofn x0 eq s" UInt8.reduceEq" cont? -> true true }T
\ reduceBoolPred: Bool.true or Bool.false, no proof.
T{ u8 3 ofn 3 ofn s" BEq.beq" rel s" UInt8.reduceBEq" on dval s" Bool.true" head?
   3 ofn 3 ofn s" bne" rel s" UInt8.reduceBNe" on dval s" Bool.false" head? -> true true }T
T{ i8 200 ofn 56 ofn neg s" BEq.beq" rel s" Int8.reduceBEq" on dval s" Bool.true" head? -> true }T

\ ---- Unary bodies: reduceToInt (Int's toExpr), reduceToNat and
\ reduceToNatClampNeg (mkNatLit), reduceNeg.
: to-int ( a -- e' ) s" Int8.toInt" un s" Int8.reduceToInt" on dval ;
T{ i8 200 ofn to-int int 56 ofn neg same? i8 128 ofn neg to-int int 128 ofn neg same? -> true true }T
T{ i8 127 ofn to-int int 127 ofn same? i8 x0 s" Int8.toInt" un s" Int8.reduceToInt" cont? -> true true }T
: clamp ( a -- e' ) s" Int8.toNatClampNeg" un s" Int8.reduceToNatClampNeg" on dval ;
T{ i8 5 ofn neg clamp 0 nat# same? 5 ofn clamp 5 nat# same? -> true true }T
T{ u8 300 ofn s" UInt8.toNat" un s" UInt8.reduceToNat" on dval 44 nat# same? -> true }T
T{ int 7 ofn neg s" Int.natAbs" un s" Int.reduceAbs" on dval 7 nat# same?
   7 ofn neg s" Int.toNat" un s" Int.reduceToNat" on dval 0 nat# same? -> true true }T
\ reduceNeg: Neg.neg of an OfNat.ofNat is done as it is (the same term);
\ of another value, toExpr of -v (Int8's -(-128) is -128); a variable
\ continue.
: r-neg ( a c-addr u -- e e' h step ) rot neg dup 2swap on ;
T{ i8 5 ofn s" Int8.reduceNeg" r-neg dval = 5 ofn neg s" Int8.reduceNeg" r-neg dval nip 5 ofn same?
   -> true true }T
T{ i8 128 ofn neg s" Int8.reduceNeg" r-neg dval nip 128 ofn neg same? -> true }T
T{ i8 x0 neg s" Int8.reduceNeg" cont? int 3 ofn neg s" Int.reduceNeg" r-neg dval nip 3 ofn same?
   -> true true }T
\ The OfNat family: T.ofNat n, T.ofNatLT n h (n first), T.ofInt i,
\ T.ofIntLE i h1 h2 (i first): toExpr of the wrapped value.
T{ i8 200 raw s" Int8.ofNat" un s" Int8.reduceOfNat" on dval 56 ofn neg same? -> true }T
T{ u8 s" UInt8.ofNatLT" c0 300 nat# x0 2 lf-mk-app-n s" UInt8.reduceOfNatLT" on dval 44 ofn same? -> true }T
T{ int 200 ofn neg i8 s" Int8.ofInt" un s" Int8.reduceOfInt" on dval 56 ofn same? -> true }T
T{ int 1 ofn neg i8 s" Int8.ofIntLE" c0 swap x0 x0 3 lf-mk-app-n s" Int8.reduceOfIntLE" on dval
   1 ofn neg same? -> true }T
T{ int 4 raw s" Int.negSucc" un s" Int.reduceNegSucc" on dval 5 ofn neg same?
   4 nat# s" Int.ofNat" un s" Int.reduceOfNat" on dval 4 ofn same? -> true true }T
\ Int.bmod x m (m a Nat value) and Int.reducePow (an exponent of 256 at
\ most; 257 continue).
T{ int s" Int.bmod" c0 7 ofn 4 nat# 2 lf-mk-app-n s" Int.reduceBmod" on dval 1 ofn neg same? -> true }T
: pow-of ( a n -- e ) s" HPow.hPow" 0 0 0 3 lf-mk-const ty @ s" Nat" c0 ty @ 3 lf-mk-app-n
  x0 lf-mk-app -rot 2 lf-mk-app-n ;
: pow ( a u -- e ) nat# pow-of ;
T{ int 2 ofn neg 3 pow s" Int.reducePow" on dval 8 ofn neg same? 2 ofn 257 pow s" Int.reducePow" cont?
   -> true true }T
\ At the threshold itself (review M3): 2^256 is done.
: 2^256 ( -- e ) s" 115792089237316195423570985008687907853269984665640564039457584007913129639936" big ;
T{ int 2 ofn 256 pow s" Int.reducePow" on dval 2^256 ofn-of same? -> true }T
\ An exponent past a cell (2^70) is past the threshold too: continue.
T{ int 2 ofn s" 1180591620717411303424" big lf-meta-nat-of-lit made pow-of
   s" Int.reducePow" cont? -> true }T
\ A Nat operand that is no literal (x0): bmod's modulus, negSucc's argument.
T{ int s" Int.bmod" c0 7 ofn x0 2 lf-mk-app-n s" Int.reduceBmod" cont?
   x0 s" Int.negSucc" un s" Int.reduceNegSucc" cont? -> true true }T

\ ---- ISize and USize: the lemma, applied to mkNatLit n and
\ mkDecideProof of n < bound (n <= bound for a Neg.neg); at the bound
\ continue.
1 31 lshift constant 2^31   1 32 lshift constant 2^32
: sized ( a c-addr u c-addr2 u2 -- e' h step ) 2>r un 2r> on ;
: s-int ( a -- e' h step ) s" ISize.toInt" s" ISize.reduceToInt" sized ;
: lemma? ( h c-addr u -- flag ) head? ;
T{ isize 2^31 1- ofn s-int lf-simp-done = swap s" ISize.toInt_ofNat_of_lt" lemma? rot int 2^31 1- ofn same?
   -> true true true }T
T{ isize 2^31 ofn neg s-int lf-simp-done = swap s" ISize.toInt_neg_ofNat_of_le" lemma? rot
   int 2^31 ofn neg same? -> true true true }T
T{ isize 2^31 ofn dup s" ISize.toInt" un dup rot drop s" ISize.reduceToInt" on passed?
   2^31 1+ ofn neg s" ISize.toInt" un s" ISize.reduceToInt" cont? -> true true }T
T{ isize x0 s" ISize.toInt" un s" ISize.reduceToInt" cont? u8 5 ofn s" ISize.toInt" un
   s" ISize.reduceToInt" cont? -> true true }T
: s-clamp ( a -- e' h step ) s" ISize.toNatClampNeg" s" ISize.reduceToNatClampNeg" sized ;
T{ isize 5 ofn neg s-clamp drop s" ISize.toNatClampNeg_neg_ofNat_of_le" lemma? swap 0 nat# same?
   -> true true }T
T{ isize 5 ofn s-clamp drop s" ISize.toNatClampNeg_ofNat_of_lt" lemma? swap 5 nat# same? -> true true }T
: u-nat ( a -- e' h step ) s" USize.toNat" s" USize.reduceToNat" sized ;
T{ usize 2^32 1- ofn u-nat drop s" USize.toNat_ofNat_of_lt_32" lemma? swap 2^32 1- nat# same?
   -> true true }T
T{ usize 2^32 ofn s" USize.toNat" un s" USize.reduceToNat" cont?
   5 ofn neg s" USize.toNat" un s" USize.reduceToNat" cont? -> true true }T
\ The proof's parts: lemma ne (of_decide_eq_true p I h), p = LT.lt Nat
\ instLTNat ne (mkNatLit 2^31) for the OfNat.ofNat, LE.le for the Neg.neg.
: dec-p ( h -- p ) lf-term-second@ 0 lf-meta-app-arg ;
T{ isize 7 ofn s-int drop nip dup lf-term-second@ s" of_decide_eq_true" head? swap dec-p dup
   s" LT.lt" head? swap lf-meta-args2 2^31 nat# same? swap 7 nat# same? -> true true true true }T
T{ isize 7 ofn neg s-int drop nip dec-p dup s" LE.le" head? swap 1 lf-meta-app-arg s" instLENat" head?
   -> true true }T

\ ---- lf-mk-decide-proof (app-builder.fs): of_decide_eq_true p I h, I
\ mkDecide's instance, h id-typed by decide p I = true.
: p23 ( -- p ) 2 nat# 3 nat# s" LT.lt" 0 1 lf-mk-const s" Nat" c0 lf-mk-app s" instLTNat" c0
  lf-mk-app -rot 2 lf-mk-app-n ;
T{ p23 lf-mk-decide-proof dup s" of_decide_eq_true" head? swap 0 lf-meta-app-arg p23 same? -> true true }T
T{ p23 lf-mk-decide-proof 1 lf-meta-app-arg p23 lf-mk-decide lf-term-second@ same? -> true }T
\ lf-mk-of-decide-eq-true (mkOfDecideEqTrue, simp batch 6): the same p
\ and I, Eq.refl.{1} Bool Bool.true with no hint.
: refl-true ( -- h ) s" Eq.refl" 0 lf-level-succ room-result made 1 lf-mk-const s" Bool" c0 lf-mk-app
  s" Bool.true" c0 lf-mk-app ;
T{ p23 lf-mk-of-decide-eq-true dup s" of_decide_eq_true" head? over 0 lf-meta-app-arg p23 same?
   2 pick 1 lf-meta-app-arg p23 lf-mk-decide lf-term-second@ same? 3 roll 2 lf-meta-app-arg refl-true
   same? -> true true true true }T

\ ---- 3. Resources: the scratch arena's allocation and every term store
\ room refused in turn: full or the answer.
: add-e ( e -- e' ) s" Int8.reduceAdd" on dval ;
: pass-add ( e -- e' outcome ) ['] add-e caught ;
i8 100 ofn 50 ofn s" HAdd.hAdd" bin constant e150
T{ e150 ' pass-add heap-sweep swept? e150 ' pass-add room-sweep swept? -> true true }T
\ Each room refused throws out of the body (review M3): every arena is
\ freed, the heap's blocks balance after the sweep.
T{ live-blocks @ e150 ' pass-add room-sweep swept? live-blocks @ rot - -> true 0 }T

\ ---- 4. Sealed (review B3), last, as a context made seals the tables: a
\ type's rows then abort before they write (sf-row's sp-open), no name
\ laid and no row added.
: late-rows ( -- ior ) s" UInt8" ['] sf-uint catch dup if nip nip then ;
variable rows#   : row+ ( entry -- ) drop 1 rows# +! ;
: rows-now ( -- n ) 0 rows# ! sp-ports ['] row+ name-table-each rows# @ ;
rows-now constant rows0
context-new throw constant sealed-context
T{ context-sealed? here late-rows here rot = rows-now rows0 = -> true -2 true true }T
.( fixed.fs: all tests passed) cr
bye
