\ Unit tests of the module files' writer (src/bridge/module-export.fs; translation route
\ slice 6d) and of the writers it adds to src/bridge/export.fs (the quotient's and the
\ inductive block's lines), with decl.fs's fields of the other ConstantInfo kinds and
\ expr.fs's shapes. A small world of ConstantInfos built here is written by mx-write and
\ pinned line for line (tests/bridge/fixtures/module-export.expected; every count field
\ of every record form a distinct number), in lean4export's order: a constant after the
\ ones it uses, Eq before the quotient's four, Nat before a number, Char.ofNat and
\ String.ofList before a string, a block's types, constructors and recursors on one
\ line, its recursors by their names' hashes (unsigned); the unsafe and partial
\ constants counted and left out, two equal theorems kept once. Every refusal with its
\ outcome and reason: a ConstantInfo of another tag, a short one, a misnamed one, names
\ and constants of other numbers, module data of another shape, two constants of one
\ name, a block whose "all" lists go round, a recursor of a missing type, a block
\ member of another kind or unsafe, a block without its recursor or a constructor, two
\ recursors of one hash, a malformed expression, a missing or ill-kinded quotient
\ constant; the sink refusing each line in turn, the heap each allocation. The module
\ files read (rt/region.fs): Init.Prelude of pinned Lean (LF_LEAN_LIB names its
\ lib/lean), a missing file, a refused region, a module whose imports are missing, a
\ missing private part, an ill-formed import, an import cycle and a number part.
\ Run through scripts/with-scratch.sh (tests/support/scratch.fs); a world written
\ otherwise than pinned is put in module-export.out there.
include ../support/scratch.fs
include ../support/heap-watch.fs
include support.fs
require ../../src/bridge/module-export.fs
lf-rt-hooks order+
: user-error ( s -- e ) 18 ctor-1 ;   \ IO.Error.userError, as src/cli/olean.fs links it
' user-error is mk-io-user-error
: put-file ( c-addr u name u' -- ) w/o create-file throw >r r@ write-file throw r> close-file throw ;

\ ---- The sink: every line kept, the refuse-at-th refused (full).
1048576 constant room
create lines room allot  variable lines#  variable sent  variable refuse-at
: line-kept ( c-addr u -- ) tuck lines lines# @ + swap move lines# +! 10 lines lines# @ + c!
  1 lines# +! ;
: keep ( c-addr u -- outcome )
  1 sent +! sent @ refuse-at @ = over lines# @ + 1+ room > or if 2drop outcome-full exit then
  line-kept outcome-ok ;
: line-tallied ( c-addr u -- outcome ) 2drop 1 sent +! outcome-ok ;
: output ( -- c-addr u ) lines lines# @ ;
: holds? ( c-addr u -- flag ) output 2swap search nip nip ;
: reason ( -- c-addr u ) mx-reason ?dup if string-text else s" (none)" then ;
: says? ( c-addr u -- flag ) reason compare 0= ;
: says-part? ( c-addr u -- flag ) reason 2swap search nip nip ;
: run ( datas -- outcome ) 0 lines# ! 0 sent ! ['] keep mx-write ;

\ ---- Objects: ConstantInfos and their Vals, as a module file holds them.
: byte ( o off u -- o ) >r over swap r> ctor-set-uint8 ;
: cval ( name params type -- cval ) 0 3 0 alloc-ctor 2 field! 1 field! 0 field! ;
: info ( val tag -- cinfo ) ctor-1 ;
: none ( -- list ) 0 box ;
: names1 ( name -- list ) dup inc none list-cons ;
: type1 ( -- e ) zero succ sort ;
: ax-val ( name type unsafe -- val ) >r none swap cval 0 1 1 alloc-ctor 0 field! 1 cells r>
  byte ;
: axiom ( name type unsafe -- cinfo ) ax-val 0 info ;
: ax ( c-addr u -- cinfo ) nm type1 0 axiom ;
: regular ( h -- hints ) >r 2 0 4 alloc-ctor dup 0 r> ctor-set-uint32 ;
: defn ( name type value safety -- cinfo ) {: n t v sf :}
  n none t cval v 3 regular n names1 0 4 1 alloc-ctor 3 field! 2 field! 1 field! 0 field!
  4 cells sf byte 1 info ;
: thm ( name type value -- cinfo ) {: n t v :}
  n none t cval v n names1 0 3 0 alloc-ctor 2 field! 1 field! 0 field! 2 info ;
: quot ( name kind -- cinfo ) >r none type1 cval 0 1 1 alloc-ctor 0 field! 1 cells r>
  byte 4 info ;
\ An inductive type: numParams 2, numIndices 3, numNested 4, isRec, not reflexive.
: induct ( name all ctors unsafe -- cinfo ) {: n a c f :}
  n none type1 cval 2 box 3 box a c 4 box 0 6 3 alloc-ctor 5 field! 4 field! 3 field!
  2 field! 1 field! 0 field! 6 cells 1 byte 6 cells 1+ f byte 6 cells 2 + 0 byte 5 info ;
\ A constructor: cidx 5, numParams 6, numFields 7.
: ctor ( name type induct unsafe -- cinfo ) {: n t i f :}
  n none t cval i 5 box 6 box 7 box 0 5 1 alloc-ctor 4 field! 3 field! 2 field! 1 field!
  0 field! 5 cells f byte 6 info ;
: rule ( ctor rhs -- rule ) >r 12 box r> 0 3 0 alloc-ctor 2 field! 1 field! 0 field! ;
\ A recursor: numParams 8, numIndices 9, numMotives 10, numMinors 11, k.
: recursor ( name all rules unsafe -- cinfo ) {: n a r f :}
  n none type1 cval a 8 box 9 box 10 box 11 box r 0 7 2 alloc-ctor 6 field! 5 field!
  4 field! 3 field! 2 field! 1 field! 0 field! 7 cells 1 byte 7 cells 1+ f byte 7 info ;
\ A module's data: ModuleData's five arrays (imports, constNames, constants,
\ extraConstNames, entries) and isModule; module names the constants by their own names.
: data-of ( names consts -- md )
  >r >r mk-empty-array r> r> mk-empty-array mk-empty-array
  0 5 1 alloc-ctor 4 field! 3 field! 2 field! 1 field! 0 field! 5 cells 1 byte ;
: cinfo-name-of ( cinfo -- name ) 0 ctor-get 0 ctor-get 0 ctor-get dup inc ;
: const-names ( consts -- names )
  dup array-size box mk-empty-array-with-capacity swap dup array-size 0 ?do
    dup i array-uget-borrowed cinfo-name-of rot swap array-push swap loop drop ;
: module ( c1 .. cn n -- md ) exprs dup const-names swap data-of ;
: datas ( md1 .. mdn n -- a ) exprs ;
\ A name whose stored hash is u (Name's computed field), as a hostile file may hold.
: hashed ( n u -- n ) >r dup 16 r> ctor-set-uint64 ;

\ ---- The world: M1 holds t : T := T.mk (before the block it uses), Quot.lift (before
\ Eq and the other three), the block of T, T.mk and T.rec, Eq, n : Sort 1 := 5 (before
\ Nat), s : Sort 1 := "a" (before Char.ofNat and String.ofList), Nat, Char.ofNat,
\ String.ofList, an unsafe axiom u and a partial definition p; M2 the theorem t again
\ and Quot, Quot.mk, Quot.ind.
: T.mk ( -- n ) s" T" nm s" mk" nm. ;
: thm-t ( -- cinfo ) s" t" nm s" T" cst T.mk 0 box expr-mk-const thm ;
: quot-of ( c-addr u kind -- cinfo ) >r s" Quot" nm over if -rot nm. else nip nip then r> quot ;
: block-T ( -- cinfo ) s" T" nm dup names1 T.mk names1 0 induct ;
: ctor-T ( -- cinfo ) T.mk s" T" cst s" T" nm 0 ctor ;
: rec-T ( -- cinfo )
  s" T" nm s" rec" nm. s" T" nm names1 T.mk 0 bv rule none list-cons 0 recursor ;
: def-n ( -- cinfo ) s" n" nm type1 5 nat-lit 1 defn ;
: def-s ( -- cinfo ) s" s" nm type1 s" a" str-lit 1 defn ;
: m1 ( -- md )
  thm-t s" lift" 2 quot-of block-T ctor-T rec-T s" Eq" ax def-n def-s s" Nat" ax
  s" Char" nm s" ofNat" nm. type1 0 axiom s" String" nm s" ofList" nm. type1 0 axiom
  s" u" nm type1 1 axiom s" p" nm type1 type1 2 defn 13 module ;
: m2 ( -- md ) thm-t 0 0 0 quot-of s" mk" 1 quot-of s" ind" 3 quot-of 4 module ;
m1 m2 2 datas constant world
s" tests/bridge/fixtures/module-export.expected" slurp-file 2constant expected
: as-pinned ( -- n )
  output expected compare dup if output s" module-export.out" scratch-file put-file then ;

T{ world run as-pinned -> outcome-ok 0 }T
T{ reason s" (none)" compare mx-modules -> 0 2 }T
T{ mx-constants mx-written mx-partial mx-duplicates -> 16 14 1 1 }T
T{ 0 mx-unsafe 1 mx-unsafe 2 mx-unsafe 3 mx-unsafe 4 mx-unsafe 5 mx-unsafe 6 mx-unsafe
   7 mx-unsafe -> 1 0 0 0 0 0 0 0 }T
\ The block's line: every field of its three record forms, in lean4export's key order.
T{ s\" {\"inductive\":{\"ctors\":[{\"cidx\":5,\"induct\":" holds? -> true }T
T{ s\" \"isUnsafe\":false,\"levelParams\":[],\"name\":" holds? -> true }T
T{ s\" \"numFields\":7,\"numParams\":6,\"type\":" holds? -> true }T
T{ s\" \"isUnsafe\":false,\"k\":true,\"levelParams\":[],\"name\":" holds? -> true }T
T{ s\" \"numIndices\":9,\"numMinors\":11,\"numMotives\":10,\"numParams\":8,\"rules\":[{\"ctor\":"
   holds? -> true }T
T{ s\" \"nfields\":12,\"rhs\":" holds? s\" \"isRec\":true,\"isReflexive\":false,\"isUnsafe\":false,"
   holds? -> true true }T
T{ s\" \"numIndices\":3,\"numNested\":4,\"numParams\":2,\"type\":" holds? -> true }T
T{ s\" {\"quot\":{\"kind\":\"type\"," holds? s\" {\"quot\":{\"kind\":\"ctor\"," holds? -> true true }T
T{ s\" {\"quot\":{\"kind\":\"lift\"," holds? s\" {\"quot\":{\"kind\":\"ind\"," holds? -> true true }T
\ Left out: no name of u or p written; the same run again writes the same lines.
T{ s\" \"str\":\"u\"" holds? s\" \"str\":\"p\"" holds? -> false false }T
T{ world run as-pinned -> outcome-ok 0 }T

\ ---- A module's public and server part beside its private one, before a line is written:
\ parts-run writes the module M of the private part, its other two parts given.
: parts-run ( public server private -- outcome ) {: p s m :}
  0 lines# ! 0 sent !  ['] keep bx-start [ lf-bridge-private >order ]
  0 0 reset  p s m outers!  s" M" nm m mp-known export-all ended [ previous ] ;
\ (Lean's three parts have one array of imports.)
mk-empty-array constant imports
: module' ( c1 .. cn n -- md ) module dup 0 imports dup inc ctor-set ;
: t-proof ( -- cinfo ) s" t" nm type1 type1 thm ;
: t-axiom ( type -- cinfo ) s" t" nm swap 0 axiom ;
: right ( -- md ) type1 t-axiom 1 module' ;
: other ( -- md ) zero sort t-axiom 1 module' ;
: private ( -- md ) t-proof 1 module' ;
T{ right right private parts-run mx-written -> outcome-ok 1 }T
: differ? ( outcome -- outcome flag n )
  s" the exported and the private part of 't' (module M) differ; rebuild the module" says-part?
  s\" \"thm\"" holds? ;
T{ other right private parts-run differ? -> outcome-invalid true false }T
T{ right other private parts-run differ? -> outcome-invalid true false }T   \ the server's alone
\ A constant that the private part lacks, one of another name than the part says, two parts of
\ different imports, and a part that has less than the private one, which is no fault.
T{ type1 t-axiom s" e" ax 2 module' right private parts-run
   s" the private part of its module M lacks e; rebuild the module" says-part? -> outcome-invalid true }T
: misnamed' ( -- md ) right dup 1 s" u" nm 1 exprs ctor-set ;
T{ misnamed' right private parts-run s" the constant 'u' is malformed" says? -> outcome-invalid true }T
T{ right type1 t-axiom 1 module private parts-run
   s" the parts of the module M import different modules; rebuild" says-part? -> outcome-invalid true }T
T{ 0 module' right private parts-run mx-written -> outcome-ok 1 }T

\ ---- A block's recursors by their names' hashes, unsigned: rec1's hash 2^64-1 after
\ rec0's 1, though the module lists rec1 first; two of one hash refused.
: U ( -- n ) s" U" nm ;
: U.mk ( -- n ) U s" mk" nm. ;
: rec-U ( c-addr u hash -- cinfo )
  >r U -rot nm. r> hashed U names1 U.mk 0 bv rule none list-cons 0 recursor ;
: block-U ( h1 h0 -- datas ) {: h1 h0 :}
  U dup names1 U.mk names1 0 induct U.mk s" U" cst U 0 ctor s" rec1" h1 rec-U
  s" rec0" h0 rec-U 4 module 1 datas ;
: at ( c-addr u -- u' ) output 2swap search drop nip ;
: rec0-first? ( -- flag ) s\" \"str\":\"rec0\"" at s\" \"str\":\"rec1\"" at > ;
T{ -1 1 block-U run rec0-first? -> outcome-ok true }T
T{ 7 7 block-U run s" two recursors of a block have one hash" says? -> outcome-unsupported true }T

\ ---- Refusals of hostile or malformed constants (each run's objects leaked: tests).
: one ( cinfo -- datas ) 1 module 1 datas ;
: refused ( datas c-addr u -- outcome flag ) rot run -rot says? ;
: tag8 ( -- datas ) s" a" nm type1 0 ax-val 8 info one ;
T{ tag8 s" the constant 'a' is malformed" refused -> outcome-invalid true }T
: short ( -- datas ) s" a" nm 1 exprs 0 0 0 alloc-ctor 0 info 1 exprs data-of 1 datas ;
T{ short s" the constant 'a' is malformed" refused -> outcome-invalid true }T
: misnamed ( -- datas ) s" b" nm 1 exprs s" a" ax 1 exprs data-of 1 datas ;
T{ misnamed s" the constant 'b' is malformed" refused -> outcome-invalid true }T
: uneven ( -- datas ) s" a" nm s" b" nm 2 exprs s" a" ax 1 exprs data-of 1 datas ;
T{ uneven s" a module's constants and their names differ in number" refused
   -> outcome-invalid true }T
: no-data ( -- datas ) mk-empty-array 1 datas ;
T{ no-data s" malformed module data" refused -> outcome-invalid true }T
: twin-axioms ( -- datas ) s" a" ax 1 module s" a" ax 1 module 2 datas ;
T{ twin-axioms s" the constant 'a' is in two modules" refused -> outcome-unsupported true }T
: other-t ( -- cinfo ) s" t" nm type1 type1 thm ;
: twin-theorems ( -- datas )
  other-t 1 module s" t" nm zero sort type1 thm 1 module 2 datas ;
T{ twin-theorems s" the constant 't' is in two modules" refused -> outcome-unsupported true }T
\ Twin theorems whose type has every kind of level and an mdata value of each kind but a
\ Syntax (below): walked, equal, kept once. Of a hostile shape: in two modules (unsupported).
: dv ( x tag -- v ) ctor-1 ;
: kv ( v -- pair ) s" k" nm swap 0 2 0 alloc-ctor 1 field! 0 field! ;
: kv1 ( v -- m ) kv none list-cons ;
: kvs ( -- m ) s" s" mk-string 0 dv kv  1 0 1 alloc-ctor 0 1 byte kv  s" n" nm 2 dv kv
  3 box 3 dv kv  4 box 4 dv kv  none list-cons list-cons list-cons list-cons list-cons ;
: lvl ( -- l ) s" u" param zero succ level-mk-imax zero level-mk-max ;
: sound-t ( -- e ) kvs s" a" lvl cst-u expr-mk-mdata lvl sort all ;
: thm-of ( e -- cinfo ) s" t" nm swap type1 thm ;
: twins ( xt -- datas ) {: xt :}
  s" a" ax xt execute thm-of 2 module xt execute thm-of 1 module 2 datas ;
T{ ' sound-t twins run mx-duplicates -> outcome-ok 1 }T
\ Of twins with other proofs the later one's is written, the earlier's not.
: twin-named ( c-addr u -- cinfo ) str-lit s" t" nm type1 rot thm ;
: str-consts ( -- c1 c2 )
  s" Char" nm s" ofNat" nm. type1 0 axiom s" String" nm s" ofList" nm. type1 0 axiom ;
: other-proofs ( -- datas )
  s" earlier" twin-named str-consts 3 module s" later" twin-named 1 module 2 datas ;
T{ other-proofs run mx-duplicates s" earlier" holds? s" later" holds?
   -> outcome-ok 1 false true }T
\ Twins of other "all" lists, and of an mdata value other in each kind Lean compares, are
\ not one theorem.
: thm-all-of ( name -- cinfo ) {: n :}
  s" t" nm none type1 cval type1 n names1 0 3 0 alloc-ctor 2 field! 1 field! 0 field!
  2 info ;
: twin-pair ( cinfo1 cinfo2 -- datas ) {: c1 c2 :} c1 1 module c2 1 module 2 datas ;
: two-modules ( datas -- outcome flag )
  s" the constant 't' is in two modules" refused ;
T{ s" t" nm thm-all-of s" q" nm thm-all-of twin-pair two-modules
   -> outcome-unsupported true }T
: valued ( v -- cinfo ) kv1 type1 expr-mk-mdata thm-of ;
: bool-v ( u -- v ) >r 1 0 1 alloc-ctor 0 r> byte ;
: other-values ( v1 v2 -- outcome flag ) valued swap valued swap twin-pair two-modules ;
T{ 0 bool-v 1 bool-v other-values -> outcome-unsupported true }T
T{ s" a" mk-string 0 dv s" b" mk-string 0 dv other-values -> outcome-unsupported true }T
T{ s" a" nm 2 dv s" b" nm 2 dv other-values -> outcome-unsupported true }T
T{ 3 box 3 dv 4 box 3 dv other-values -> outcome-unsupported true }T
T{ 3 box 4 dv 4 box 4 dv other-values -> outcome-unsupported true }T
T{ 3 box 3 dv 3 box 4 dv other-values -> outcome-unsupported true }T
T{ 1 bool-v valued 1 bool-v valued twin-pair run -> outcome-ok }T
\ An Int may be negative, a Nat not: one theorem of the first, two of the second.
: big-twins ( dv-tag -- datas ) {: t :}
  -1 1 35 lshift cell-to-nat dup nat-mul tuck mpz-sign ! dup inc dup
  t dv valued swap t dv valued twin-pair ;
T{ 4 big-twins run 3 big-twins two-modules -> outcome-ok outcome-unsupported true }T
: twin-refused ( xt -- outcome flag )
  twins s" the constant 't' is in two modules" refused ;
: unboxed-t ( -- e ) 3 box kv1 type1 expr-mk-mdata ;
: not-pair-t ( -- e ) 3 box none list-cons type1 expr-mk-mdata ;
: empty-string-t ( -- e ) 0 0 0 alloc-ctor kv1 type1 expr-mk-mdata ;
: scalar-t ( -- e ) 3 box ;
: lmvar-t ( -- e ) s" v" lmvar sort ;
\ A Syntax (a piece of source text) is compared by Lean's own ==: its kinds, texts, names
\ and what they resolve to, and not where it stood in the text.
\ (Syntax: missing box 0, node 1, atom 2, identifier 3; its first field that place.)
: listed ( x -- list ) none list-cons ;
: atom-syn ( c-addr u place -- s ) box -rot mk-string 2 ctor-2 ;
: node ( s place c-addr u -- s' ) nm swap box swap rot 1 exprs 1 ctor-3 ;
: sub ( c-addr u -- substring ) mk-string 0 box 5 box 0 ctor-3 ;
: ident ( c-addr u n preresolved -- s ) {: n p :} sub 7 box swap n p 3 4 0 ctor-n ;
: opened ( c-addr u -- p ) nm 0 ctor-1 ;
: declared ( field -- p ) s" d" nm swap 1 ctor-2 ;
: syntax-t ( s -- e ) 5 dv kv1 type1 expr-mk-mdata ;
: syntaxes ( s1 s2 -- datas ) syntax-t thm-of swap syntax-t thm-of swap twin-pair ;
: one-theorem? ( s1 s2 -- flag ) syntaxes run ok? mx-duplicates 1 = and ;
T{ 0 box 0 box one-theorem? s" rfl" 3 atom-syn s" rfl" 9 atom-syn one-theorem? -> true true }T
T{ s" rfl" 0 atom-syn 1 s" k" node s" rfl" 0 atom-syn 2 s" k" node one-theorem? -> true }T
: idents ( -- p ) s" f" mk-string listed declared s" N" opened listed list-cons ;
: id-x ( -- s ) s" x.abc" s" x" nm idents ident ;
T{ id-x id-x one-theorem? -> true }T
\ Another in any part that Lean compares is another theorem.
: unlike ( s1 s2 -- outcome flag ) syntaxes two-modules ;
T{ 0 box s" a" 0 atom-syn unlike -> outcome-unsupported true }T
T{ s" a" 0 atom-syn s" b" 0 atom-syn unlike -> outcome-unsupported true }T
T{ s" a" 0 atom-syn 0 s" k" node s" a" 0 atom-syn 0 s" l" node unlike -> outcome-unsupported true }T
T{ s" a" 0 atom-syn 0 s" k" node s" b" 0 atom-syn 0 s" k" node unlike -> outcome-unsupported true }T
T{ id-x s" x.abd" s" x" nm idents ident unlike -> outcome-unsupported true }T
T{ id-x s" x.abc" s" y" nm idents ident unlike -> outcome-unsupported true }T
T{ id-x s" x.abc" s" x" nm none ident unlike -> outcome-unsupported true }T
\ One of another shape in any part is not compared, so never equal, even to its like.
: odd ( xt -- outcome flag ) dup >r execute r> execute unlike ;
: odd-syntax ( -- s ) 3 box ;
: odd-tag ( -- s ) 0 box s" a" mk-string 4 ctor-2 ;
: odd-atom ( -- s ) 0 box 3 box 2 ctor-2 ;
: odd-kind ( -- s ) 0 box 3 box mk-empty-array 1 ctor-3 ;
: odd-args ( -- s ) 0 box s" k" nm 3 box 1 ctor-3 ;
: odd-child ( -- s ) odd-atom 0 s" k" node ;
: odd-raw ( n1 n2 x -- s ) -rot 0 ctor-3 0 box swap s" x" nm none 3 4 0 ctor-n ;
: raw-text ( -- s ) 0 box 1 box 3 box odd-raw ;
: raw-start ( -- s ) s" a" mk-string 1 box s" a" mk-string odd-raw ;
: raw-stop ( -- s ) 0 box s" a" mk-string s" a" mk-string odd-raw ;
: raw-scalar ( -- s ) 0 box 3 box s" x" nm none 3 4 0 ctor-n ;
: odd-ident ( -- s ) s" x.abc" 3 box none ident ;
: resolved-as ( p -- s ) listed >r s" x.abc" s" x" nm r> ident ;
: odd-resolved ( -- s ) 3 box resolved-as ;
: odd-space ( -- s ) 3 box 0 ctor-1 resolved-as ;
: odd-decl ( -- s ) 3 box none 1 ctor-2 resolved-as ;
: odd-fields ( -- s ) 3 box listed declared resolved-as ;
create odds ' odd-syntax , ' odd-tag , ' odd-atom , ' odd-kind , ' odd-args , ' odd-child ,
  ' raw-text , ' raw-start , ' raw-stop , ' raw-scalar , ' odd-ident , ' odd-resolved ,
  ' odd-space , ' odd-decl , ' odd-fields ,
here odds - 1 cells / constant #odds
: odds-refused ( -- n ) 0 #odds 0 do odds i cells + @ odd swap outcome-unsupported = and - loop ;
T{ odds-refused -> #odds }T
\ A value of a kind Lean has none of.
: kind6-t ( -- e ) 0 box 6 dv kv1 type1 expr-mk-mdata ;
T{ ' kind6-t twin-refused -> outcome-unsupported true }T
\ Without Lean's code (the reader of module files has none) no two are equal.
lf-bridge-private order+  ' data-value-beq >body im-xt constant beq-xt  lf-bridge-private order-
: unbound-one ( -- outcome flag )
  beq-xt dup cell-take {: a xt :} 0 box 0 box unlike xt a ! ;
T{ unbound-one -> outcome-unsupported true }T
T{ ' unboxed-t twin-refused -> outcome-unsupported true }T
T{ ' not-pair-t twin-refused -> outcome-unsupported true }T
T{ ' empty-string-t twin-refused -> outcome-unsupported true }T
: string-nat-t ( -- e ) s" s" mk-string 3 dv kv1 type1 expr-mk-mdata ;
T{ ' string-nat-t twin-refused -> outcome-unsupported true }T
T{ ' scalar-t twin-refused -> outcome-unsupported true }T
T{ ' lmvar-t twin-refused -> outcome-unsupported true }T
: free-t ( -- e ) s" x" fv ;
T{ ' free-t twin-refused -> outcome-unsupported true }T
\ The walk goes on past a node that is not sound, and stops at the next.
: free2-t ( -- e ) s" x" fv s" y" fv app ;
T{ ' free2-t twin-refused -> outcome-unsupported true }T
\ A level of another shape (a Name), universe parameters that are not names.
: name-level-t ( -- e ) s" a" s" q" nm cst-u ;
T{ ' name-level-t twin-refused -> outcome-unsupported true }T
: thm-p ( params -- cinfo ) {: p :}
  s" t" nm p type1 cval type1 s" t" nm names1 0 3 0 alloc-ctor 2 field! 1 field! 0 field!
  2 info ;
: odd-params ( -- datas )
  3 box none list-cons thm-p 1 module 3 box none list-cons thm-p 1 module 2 datas ;
T{ odd-params s" the constant 't' is in two modules" refused -> outcome-unsupported true }T
\ A recursor's "all" that is not a list of names; a name of another shape.
: odd-all ( -- datas ) s" R" nm 3 box none 0 recursor one ;
T{ odd-all s" malformed list of names" refused -> outcome-invalid true }T
: string-name ( -- datas ) s" a" nm 1 exprs s" a" mk-string type1 0 axiom 1 exprs data-of
  1 datas ;
T{ string-name s" the constant 'a' is malformed" refused -> outcome-invalid true }T
\ A constant's name in constNames that is not a Name.
: scalar-name ( -- datas ) 3 box 1 exprs s" a" ax 1 exprs data-of 1 datas ;
T{ scalar-name run -> outcome-invalid }T
\ A constructor met before its type: its block written from it.
: ctor-first ( -- datas ) ctor-T block-T rec-T 3 module 1 datas ;
T{ ctor-first run mx-written -> outcome-ok 3 }T
: odd-ctor ( -- datas ) s" C" nm type1 3 box 0 ctor one ;
T{ odd-ctor s" malformed constructor" refused -> outcome-invalid true }T
\ An inductive type's "all" or constructors that are not names; a recursor's rules that
\ are not rules.
: odd-ind-all ( -- datas ) s" T" nm 3 box none 0 induct one ;
T{ odd-ind-all s" malformed list of names" refused -> outcome-invalid true }T
: odd-ctors ( -- datas ) s" T" nm dup names1 3 box 0 induct one ;
T{ odd-ctors s" malformed list of names" refused -> outcome-invalid true }T
: odd-rules ( -- datas ) s" T" nm dup names1 none 0 induct
  s" T.rec" nm s" T" nm names1 3 box none list-cons 0 recursor 2 module 1 datas ;
T{ odd-rules s" malformed recursor rules" refused -> outcome-invalid true }T
\ A recursor of the type named, without rules.
: rec-for ( c-addr u -- cinfo ) nm dup s" rec" nm. swap names1 none 0 recursor ;
\ A type listed twice in its block's "all": written once.
: twice-all ( -- datas )
  s" T" nm s" T" nm dup names1 list-cons none 0 induct s" T" rec-for 2 module 1 datas ;
T{ twice-all run mx-written -> outcome-ok 2 }T
\ A Nat literal where no Nat is: no dependency written for it.
: no-nat ( -- datas ) s" a" nm type1 5 nat-lit 1 defn one ;
T{ no-nat run mx-written -> outcome-ok 1 }T
\ A node of an expression that is not an expression (a Name), in a twin theorem's type.
: name-node-t ( -- e ) type1 s" q" nm app ;
T{ ' name-node-t twin-refused -> outcome-unsupported true }T
\ A's "all" is [B] and B's [A]: A is never written.
: round-block ( -- c1 .. c4 )
  s" A" nm s" B" nm names1 none 0 induct s" B" nm s" A" nm names1 none 0 induct
  s" A" rec-for s" B" rec-for ;
: round-all ( -- datas ) round-block 4 module 1 datas ;
T{ round-all s" the constant 'A' was not written" refused -> outcome-invalid true }T
\ The same, after a module written whole and a constant left out.
: round-after ( -- datas )
  s" a" ax 1 module s" u" nm type1 1 axiom round-block 5 module 2 datas ;
T{ round-after s" the constant 'A' was not written" refused -> outcome-invalid true }T
\ A constructor that its type does not list, and a recursor of no type: not written, named.
: stray-ctor ( -- datas )
  block-T ctor-T rec-T s" stray" nm s" T" cst s" T" nm 0 ctor 4 module 1 datas ;
T{ stray-ctor s" the constant 'stray' was not written" refused -> outcome-invalid true }T
: lone-rec ( -- datas ) s" R" nm none none 0 recursor one ;
T{ lone-rec s" the constant 'R' was not written" refused -> outcome-invalid true }T
\ Of two refusals the first one's reason is kept.
: two-refusals ( x -- ) drop [ lf-bridge-private >order ] s" one" msg-new invalid
  s" two" msg-new invalid [ previous ] ;
: rec-of-none ( -- datas ) s" R" nm s" X" nm names1 none 0 recursor one ;
T{ rec-of-none s" unknown constant 'X'" refused -> outcome-invalid true }T
: odd-member ( -- datas )
  s" T" nm dup s" Eq" nm names1 list-cons none 0 induct s" Eq" ax 2 module 1 datas ;
T{ odd-member s" the constant 'Eq' is not of the kind or safety its block needs" refused
   -> outcome-invalid true }T
: unsafe-ctor ( -- datas ) block-T T.mk s" T" cst s" T" nm 1 ctor rec-T 3 module 1 datas ;
T{ unsafe-ctor s" the constant 'T.mk' is not of the kind or safety its block needs" refused
   -> outcome-invalid true }T
: no-rec ( -- datas ) block-T ctor-T 2 module 1 datas ;
T{ no-rec s" the inductive type 'T' has no recursor" refused -> outcome-invalid true }T
\ A type without constructors: refused without its recursor too, written with it.
: no-ctors ( -- datas ) s" E" nm dup names1 none 0 induct one ;
T{ no-ctors s" the inductive type 'E' has no recursor" refused -> outcome-invalid true }T
: with-rec ( -- datas ) s" E" nm dup names1 none 0 induct s" E" rec-for 2 module 1 datas ;
T{ with-rec run s\" \"ctors\":[]," holds? mx-written -> outcome-ok true 2 }T
\ A block left out, its type, constructor and recursor each unsafe: each counted as its
\ kind, none written; an unsafe recursor of a safe type is no recursor the block may use.
: unsafe-block ( -- datas )
  s" T" nm dup names1 T.mk names1 1 induct  T.mk s" T" cst s" T" nm 1 ctor
  s" T" nm s" rec" nm. s" T" nm names1 T.mk 0 bv rule none list-cons 1 recursor
  3 module 1 datas ;
T{ unsafe-block run mx-written bx-records 5 mx-unsafe 6 mx-unsafe 7 mx-unsafe
   -> outcome-ok 0 0 1 1 1 }T
: unsafe-rec ( -- datas ) block-T ctor-T
  s" T" nm s" rec" nm. s" T" nm names1 none 1 recursor 3 module 1 datas ;
T{ unsafe-rec s" the constant 'T.rec' is not of the kind or safety its block needs" refused
   -> outcome-invalid true }T
\ A constant left out that a safe one uses, unsafe or partial: refused, named.
: uses-p ( safety -- datas ) {: sf :}
  s" p" nm type1 type1 sf defn s" t" nm s" p" cst type1 thm 2 module 1 datas ;
: withheld-p? ( -- c-addr u )
  s" the constant 'p' is unsafe or partial, and a safe constant uses it" ;
T{ 0 uses-p withheld-p? refused 2 uses-p withheld-p? refused
   -> outcome-invalid true outcome-invalid true }T
T{ 1 uses-p run mx-written -> outcome-ok 2 }T
\ A record longer than 65,536 bytes: a string of 70,000 characters; 700 constructors.
create b70k 70000 allot  b70k 70000 char b fill
: long-string ( -- datas )
  s" l" nm type1 b70k 70000 str-lit 1 defn s" Char" nm s" ofNat" nm. type1 0 axiom
  s" String" nm s" ofList" nm. type1 0 axiom 3 module 1 datas ;
T{ long-string run b70k 70000 holds? mx-written -> outcome-ok true 3 }T
: en ( i -- name ) s" T" nm swap nm# ;
: ens ( n -- list ) none swap 0 ?do i en swap list-cons loop ;
: enum ( n -- datas ) {: n :}
  s" T" nm dup names1 n ens 0 induct  n 0 ?do i en s" T" cst s" T" nm 0 ctor loop
  s" T" rec-for n 2 + module 1 datas ;
T{ 700 enum run mx-written -> outcome-ok 702 }T
: no-ctor ( -- datas ) block-T rec-T 2 module 1 datas ;
T{ no-ctor s" unknown constant 'T.mk'" refused -> outcome-invalid true }T
: bad-type ( -- datas ) s" a" nm 3 box 0 axiom one ;
T{ bad-type run -> outcome-invalid }T
: bad-value ( -- datas ) s" a" nm type1 12 0 0 alloc-ctor 1 defn one ;
T{ bad-value s" the constant 'a' could not be written: invalid" refused
   -> outcome-invalid true }T
: free-type ( -- datas ) s" a" nm s" x" fv 0 axiom one ;
T{ free-type s" the constant 'a' could not be written: unsupported" refused
   -> outcome-unsupported true }T
: no-eq ( -- datas ) s" lift" 2 quot-of one ;
T{ no-eq s" unknown constant 'Eq'" refused -> outcome-invalid true }T
: no-quot ( -- datas ) s" lift" 2 quot-of s" Eq" ax 2 module 1 datas ;
T{ no-quot s" unknown constant 'Quot'" refused -> outcome-invalid true }T
: axiom-quot ( -- datas ) s" lift" 2 quot-of s" Eq" ax s" Quot" ax 3 module 1 datas ;
T{ axiom-quot s" the constant 'Quot' is not of the kind or safety its block needs" refused
   -> outcome-invalid true }T

\ ---- The sink refusing its k-th line, for every k: each run refused, as full.
variable bad
: sink-sweep ( datas n -- bad )
  0 bad ! 1+ 1 ?do i refuse-at ! dup run outcome-full <> bad +! loop drop 0 refuse-at !
  bad @ ;
T{ world run drop world sent @ sink-sweep -> 0 }T
\ The heap refusing each allocation in turn: a run full or written, never another answer.
: heap-run ( -- outcome ) [ lf-bridge-private >order ] bx-free [ previous ] world run ;
: ok-or-full? ( outcome -- flag ) dup ok? swap outcome-full = or ;
T{ ' heap-run ' ok-or-full? rt-internal-panic heap-throw-sweep nip -> 0 }T
\ A block of 33 recursors: above the sort's cut-over, its scratch refused in the sweep.
: rec-n ( i -- cinfo ) s" T" nm swap nm# s" T" nm names1 none 0 recursor ;
: many-recs ( -- datas )
  s" T" nm dup names1 none 0 induct 33 0 do i rec-n loop 34 module 1 datas ;
T{ many-recs run mx-written -> outcome-ok 34 }T
: recs-run ( -- outcome ) [ lf-bridge-private >order ] bx-free [ previous ] many-recs run ;
T{ ' recs-run ' ok-or-full? rt-internal-panic heap-throw-sweep nip -> 0 }T

\ ---- The module files: pinned Lean's Init.Prelude, counted.
: lean-lib ( -- c-addr u ) s" LF_LEAN_LIB" getenv dup 0= if 2drop s" (LF_LEAN_LIB unset)" then ;
: read-run ( c-addr u dir u' -- outcome ) 0 sent ! ['] line-tallied mx-run ;
\ Only with LF_LEAN_LIB (make test-module-export sets it; a coverage run does not).
: count-file ( n s u -- n' ) 2drop 1+ ;
s" LF_LEAN_LIB" getenv nip 0<> [IF]
T{ s" Init.Prelude" lean-lib read-run sent @ -> outcome-ok 70712 }T
T{ mx-modules mx-constants mx-written mx-partial mx-duplicates -> 1 2340 2287 32 0 }T
T{ 0 mx-unsafe 1 mx-unsafe 3 mx-unsafe -> 8 11 2 }T
T{ 0 ' count-file mx-each-file -> 3 }T
[ELSE] .( Init.Prelude not read: LF_LEAN_LIB unset) cr [THEN]
\ After a run that wrote given module data, no file was read; nor after mx-free.
T{ world run 0 ' count-file mx-each-file mx-free 0 ' count-file mx-each-file
   -> outcome-ok 0 0 }T
T{ s" No.Such" lean-lib read-run s" No/Such.olean' of module No.Such does not exist" says-part?
   -> outcome-invalid true }T
T{ s" A..B" lean-lib read-run s" ill-formed import" says? -> outcome-invalid true }T
\ A module file of the pinned toolchain whose imports are not in the folder; a region refused.
T{ s" RegionFixture" s" tests/rt/fixtures" read-run
   s" object file 'tests/rt/fixtures/Init.olean' of module Init does not exist" says?
   -> outcome-invalid true }T
\ The files read so far (its imports refused): the module's three parts, in order.
create files 256 allot  variable files#
: file-text+ ( x s u -- x ) drop string-text tuck files files# @ + swap move files# +! ;
T{ 0 files# ! 7 ' file-text+ mx-each-file -> 7 }T
T{ files files# @ s" tests/rt/fixtures/RegionFixture.oleantests/rt/fixtures/RegionFixture.olean.servertests/rt/fixtures/RegionFixture.olean.private"
   compare -> 0 }T
\ How much of each path is the folder that has the file: the first folder's file is not
\ there, and the one that has it is under another folder of the path.
: folder-sum ( n s u -- n' ) nip + ;
T{ 0 ' folder-sum mx-each-file -> s" tests/rt/fixtures/" nip 3 * }T
T{ s" PlainModule" s" tests/bridge:tests/bridge/fixtures" read-run 0 ' folder-sum mx-each-file
   -> outcome-ok s" tests/bridge/fixtures/" nip }T
\ A module file that is not a module (its main part alone), importing nothing.
T{ s" PlainModule" s" tests/bridge/fixtures" read-run sent @ -> outcome-ok 6 }T
T{ mx-modules mx-constants mx-written -> 1 1 1 }T
s" Bad.olean" scratch-file 2constant bad-file
s" not a module file" bad-file put-file
T{ s" Bad" scratch-folder read-run s" (none)" says? 0= -> outcome-invalid true }T
\ RegionFixture's main and server parts without its private part.
s" tests/rt/fixtures/RegionFixture.olean" slurp-file s" RegionFixture.olean" scratch-file put-file
s" tests/rt/fixtures/RegionFixture.olean.server" slurp-file
s" RegionFixture.olean.server" scratch-file put-file
s" RegionFixture.olean.private" scratch-file delete-file drop
T{ s" RegionFixture" scratch-folder read-run s" (none)" says? 0= -> outcome-invalid true }T
\ A cycle (the module met again while its imports are read) and a number part, through
\ the private words.
: imports-run ( n state -- outcome ) {: n st :}
  ['] line-tallied bx-start [ lf-bridge-private >order ] s" d" reset st if st n state! then
  n mp-read n dec ended [ previous ] ;
T{ s" A" nm 1 imports-run s" import cycle through A" says? -> outcome-invalid true }T
T{ s" A" nm 3 nm# 0 imports-run s" ill-formed import A.3" says? -> outcome-invalid true }T
\ A module read before is not read again.
T{ s" A" nm 2 imports-run -> outcome-ok }T
\ Module data of a hostile shape, given to the private words.
: md ( imports -- md )
  mk-empty-array mk-empty-array mk-empty-array mk-empty-array
  0 5 1 alloc-ctor 4 field! 3 field! 2 field! 1 field! 0 field! 5 cells 0 byte ;
: private-run ( x xt -- outcome ) {: xt :}
  ['] line-tallied bx-start [ lf-bridge-private >order ] s" d" reset [ previous ]
  xt execute [ lf-bridge-private >order ] ended [ previous ] ;
: m-imported ( md -- ) s" M" nm swap [ lf-bridge-private >order ] imported [ previous ] ;
: m-shaped ( md -- ) s" M" nm swap [ lf-bridge-private >order ] shaped-data [ previous ] drop ;
T{ 3 box md ' m-imported private-run s" malformed imports of M" says? -> outcome-invalid true }T
T{ 3 box 1 exprs md ' m-imported private-run s" malformed import" says?
   -> outcome-invalid true }T
: string-import ( -- import ) s" x" mk-string 0 1 0 alloc-ctor 0 field! ;
T{ string-import 1 exprs md ' m-imported private-run s" malformed import" says?
   -> outcome-invalid true }T
T{ mk-empty-array ' m-shaped private-run s" malformed module data of M" says?
   -> outcome-invalid true }T
T{ 0 ' two-refusals private-run s" one" says? -> outcome-invalid true }T
\ An IO error without a text: the module named.
: m-unread ( e -- ) io-result-mk-error s" M" nm [ lf-bridge-private >order ] unread
  [ previous ] drop ;
T{ 3 box ' m-unread private-run s" failed to read module M" says? -> outcome-invalid true }T
T{ 0 0 0 alloc-ctor ' m-unread private-run s" failed to read module M" says?
   -> outcome-invalid true }T
T{ 3 box 7 ctor-1 ' m-unread private-run s" failed to read module M" says?
   -> outcome-invalid true }T
\ RegionFixture's main part alone: its server part is missing.
s" RegionFixture.olean.server" scratch-file delete-file drop
T{ s" RegionFixture" scratch-folder read-run s" (none)" says? 0= -> outcome-invalid true }T
\ ---- Hostile objects given to the record writers alone (export.fs's bx-cinfo, bx-block and
\ bx-quot, as a caller that checked nothing would): each refused as invalid.
: writer-run ( i*x xt -- outcome ) {: xt :} ['] line-tallied bx-start xt execute bx-end ;
: cinfo-run ( cinfo -- outcome ) ['] bx-cinfo writer-run ;
: text ( -- o ) s" x" mk-string ;             \ an object of no shape asked for below
T{ s" a" ax cinfo-run bx-records -> outcome-ok 1 }T
T{ s" a" nm type1 2 axiom cinfo-run -> outcome-invalid }T        \ a flag byte past 1
T{ 3 box type1 0 axiom cinfo-run bx-records -> outcome-invalid 1 }T   \ a scalar name
T{ text type1 0 axiom cinfo-run -> outcome-invalid }T            \ a String for a Name
: str-link ( -- o ) none 1 1 8 alloc-ctor 0 field! ;             \ Name.str of one field
T{ str-link type1 0 axiom cinfo-run -> outcome-invalid }T
: ax-params ( params -- cinfo ) >r s" a" nm r> type1 cval 0 1 1 alloc-ctor 0 field!
  1 cells 0 byte 0 info ;
T{ 3 box ax-params cinfo-run text ax-params cinfo-run -> outcome-invalid outcome-invalid }T
: ax-of ( type -- cinfo ) s" a" nm swap 0 axiom ;
T{ 3 box ax-of cinfo-run text ax-of cinfo-run -> outcome-invalid outcome-invalid }T
: raw1 ( x kind -- e ) 1 8 alloc-ctor 0 field! ;  \ an Expr of one field, its data not computed
T{ text k-sort raw1 ax-of cinfo-run 3 box k-sort raw1 ax-of cinfo-run -> outcome-invalid outcome-invalid }T
\ A binder info past instImplicit; a constant's levels that are no list; a projection's
\ index that is no Nat; an application whose argument is a scalar, walked by mx-write too.
: field-of ( v e i -- cinfo ) field! ax-of ;
T{ s" A" cst 0 bv lam 3 cells 8 + 4 byte ax-of cinfo-run -> outcome-invalid }T
T{ 3 box s" A" cst 1 field-of cinfo-run -> outcome-invalid }T
T{ text s" S" nm 1 box 0 bv expr-mk-proj 1 field-of cinfo-run -> outcome-invalid }T
T{ 3 box s" A" cst s" A" cst app 1 field-of dup cinfo-run swap one run
   -> outcome-invalid outcome-invalid }T
\ A literal that is a scalar, of a third constructor, without its field, of another value.
: lit-of ( x -- cinfo ) k-lit raw1 ax-of ;
T{ 3 box lit-of cinfo-run -> outcome-invalid }T
T{ 2 0 0 alloc-ctor lit-of cinfo-run 0 0 0 alloc-ctor lit-of cinfo-run
   -> outcome-invalid outcome-invalid }T
T{ text 0 ctor-1 lit-of cinfo-run 3 box 1 ctor-1 lit-of cinfo-run
   -> outcome-invalid outcome-invalid }T
\ A Nat literal is above 0 when it is a big number (review tr-walk F4): a damaged module file
\ can hold a negative one, which is no Nat.
: big-of ( sign -- x ) 1 35 lshift cell-to-nat dup nat-mul tuck mpz-sign ! ;
T{ 1 big-of 0 ctor-1 lit-of cinfo-run -1 big-of 0 ctor-1 lit-of cinfo-run
   0 big-of 0 ctor-1 lit-of cinfo-run -> outcome-ok outcome-invalid outcome-invalid }T
T{ -1 big-of dup nat-shaped? swap int-shaped? 1 big-of nat-shaped? text int-shaped?
   text nat-shaped? 3 box nat-shaped? -> false true true false false true }T
\ A definition whose hints are a String; an unboxed ConstantInfo, one of a String.
: defn-hints ( hints -- cinfo )
  s" d" nm type1 type1 1 defn dup cinfo-val rot swap 2 field! drop ;
T{ 1 box defn-hints cinfo-run text defn-hints cinfo-run -> outcome-ok outcome-invalid }T
T{ 0 box cinfo-run text 0 info cinfo-run -> outcome-invalid outcome-invalid }T
\ A quotient constant of a kind past 3, and an object that is no QuotVal.
: quot-run ( val -- outcome ) ['] bx-quot writer-run ;
T{ s" Quot" nm 3 quot cinfo-val quot-run s" Quot" nm 4 quot cinfo-val quot-run
   -> outcome-ok outcome-invalid }T
T{ text quot-run -> outcome-invalid }T
\ A block's members and rules: the well-formed block written; then a String in each place.
: arr ( cinfo -- a ) cinfo-val 1 exprs ;
: block-run ( types ctors recs -- outcome ) ['] bx-block writer-run ;
: rec-with ( rules -- a ) >r s" T.rec" nm s" T" nm names1 r> 0 recursor arr ;
T{ block-T arr ctor-T arr rec-T arr block-run -> outcome-ok }T
T{ text 1 exprs ctor-T arr rec-T arr block-run -> outcome-invalid }T
T{ block-T arr text 1 exprs rec-T arr block-run -> outcome-invalid }T
T{ block-T arr ctor-T arr text 1 exprs block-run -> outcome-invalid }T
T{ block-T arr ctor-T arr text none list-cons rec-with block-run -> outcome-invalid }T
T{ block-T arr ctor-T arr 3 box rec-with block-run -> outcome-invalid }T
\ decl.fs's shapes: no Val of a kind past 7, a Val of another kind, a ConstantInfo short.
T{ s" a" ax cinfo-val dup 0 val-shaped? over 8 val-shaped? rot 1 val-shaped?
   -> true false false }T
T{ s" a" ax cinfo-shaped? 0 0 0 alloc-ctor cinfo-shaped? text cinfo-shaped?
   -> true false false }T
\ Syntaxes in data values compared by Lean's own beq (eq.fs): equal, then another.
: syntax-dv ( x -- v ) 5 dv ;
: atom ( -- syntax ) 2 box text 2 2 0 alloc-ctor 1 field! 0 field! ;
T{ 0 box syntax-dv 0 box syntax-dv data-value= -> true }T
T{ 0 box syntax-dv atom syntax-dv data-value= atom syntax-dv atom syntax-dv data-value=
   -> false true }T
mx-free
bye
