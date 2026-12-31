\ Unit tests of src/bridge/inductive.fs and of add-decl.fs's path for an inductive block
\ (docs/development/BRIDGE.md, "Building recursors"): the ConstantInfos built, each way a
\ recursive field, a nested occurrence or the motives' universe is found, the kernel's
\ run over a block, a recursor spoiled after the build refused by it, and nothing
\ inserted after a refusal. Lean's own ConstantInfos are compared in
\ tests/bridge/recursors-bulk.fs (Init's blocks) and tests/kernel-calls (hand-built ones).
include ../support/heap-watch.fs
include support.fs
include env-double.fs

\ ---- Declarations.
: list1 ( x -- list ) none list-cons ;
: list2 ( x y -- list ) list1 list-cons ;
: bind ( name u type body info -- e ) {: a u t b i :} a u nm t b i expr-mk-forall ;
: types1 ( type name u ctors -- types ) {: t a u cs :} a u nm t cs type-decl list1 ;
\ inductive E : Type | a | b
: E ( -- e ) s" E" cst ;
: enum-ctors ( -- list ) s" E" nm s" a" nm. E ctor-decl s" E" nm s" b" nm. E ctor-decl list2 ;
: enum ( -- decl ) none 0 type0 s" E" enum-ctors types1 0 block-of ;
\ One type of one constructor: inductive NAME : t | mk : ct
: one-ctor ( t name u ct -- decl ) {: t a u ct :}
  none 0 t a u a u nm s" mk" nm. ct ctor-decl list1 types1 0 block-of ;
: W ( -- e ) s" W" cst ;
: w-of ( field -- decl ) >r type0 s" W" s" f" r> W 0 bind one-ctor ;

\ ---- An answer's block: the members inserted, newest first (the last recursor first).
none constant e0
: val ( env k -- val ) 0 ?do tl loop hd cinfo-val ;
e0 enum add took constant env-e
T{ env-e list-length env-e hd cinfo-kind -> 4 info-rec }T
T{ env-e 0 val dup recv-minors# unbox swap dup recv-motives# unbox swap recv-params# unbox
   -> 2 1 0 }T
T{ env-e 0 val dup recv-k? swap val-params list-length -> false 1 }T
T{ env-e 1 val dup ctorv-cidx unbox swap ctorv-fields# unbox -> 1 0 }T
T{ env-e 3 val dup ind-rec? over ind-reflexive? rot ind-nested# unbox -> false false 0 }T
\ The kernel's order in the session: types, constructors, recursors, each its own slot; a
\ later add sees them all. (The slots of the step the builder asked with have no owner.)
: kinds ( -- u )   \ the kinds of the user's slots in order, a digit each
  0 [: ( u d cinfo -- u' ) nip cinfo-kind swap 10 * + ;] ks-each ;
T{ kinds -> 5667 }T
T{ env-e ref s" ax" nm none E 0 ctor-3 0 1 1 ctor-n 0 swap 1 cells u8-field! 0 ctor-1 add took
   list-length -> 5 }T
T{ env-e ref enum add exc# -> 1 }T                       \ alreadyDeclared
\ Two blocks one after another in one run of the writer are two records, one block is one.
: in-order ( list array -- array' )   \ a newest-first List's, oldest first
  over scalar? if nip exit then  over tl swap recurse  swap hd counted array-push ;
: records-of ( array -- outcome n ) [: 2drop outcome-ok ;] bx-export bx-records ;
e0 none 0 type0 s" F" none types1 0 block-of add took constant env-f
T{ env-e mk-empty-array in-order records-of -> outcome-ok 1 }T
T{ env-f env-e mk-empty-array in-order in-order records-of -> outcome-ok 2 }T

\ ---- Recursive fields: W; Nat-like functions into W; a field that only mentions W.
: rec-facts ( decl -- isrec reflexive minor-fields rule-fields )
  e0 swap add took dup 2 val dup ind-rec? swap ind-reflexive? rot 0 val
  dup val-type binding-body binding-domain   \ the minor premise's type
  0 swap begin dup expr-kind k-pi = while binding-body swap 1+ swap repeat drop
  swap recv-rules hd rule-fields# unbox ;
T{ W w-of rec-facts -> true false 2 1 }T
T{ s" i" prop W 0 bind w-of rec-facts -> true true 2 1 }T
T{ s" x" prop prop 0 bind w-of rec-facts -> false false 1 1 }T
\ Beta, let and mdata: the field f : (fun x => x) W, let y := W; y, <W>; (fun x => Prop) W.
: let-of ( value body -- e ) {: v b :} s" y" nm type0 v b 0 expr-mk-let ;
T{ type0 0 bv lam W app w-of rec-facts -> true false 2 1 }T
T{ type0 type0 all 0 bv W app lam  type0 0 bv lam app w-of rec-facts -> true false 2 1 }T
T{ W 0 bv let-of w-of rec-facts -> true false 2 1 }T
T{ none W expr-mk-mdata w-of rec-facts -> true false 2 1 }T
T{ type0 prop lam W app w-of rec-facts -> true false 1 1 }T
\ A definition unfolded, D := W's identity on types; one the environment lacks is unknown.
: def-of ( name u type value -- decl ) {: a u t v :}
  a u nm none t 0 ctor-3 v 1 box none 0 4 1 ctor-n 1 swap 4 cells u8-field! 1 ctor-1 ;
: id-def ( -- decl ) s" D" type0 type0 all type0 0 bv lam def-of ;
T{ e0 id-def add took s" D" cst W app w-of add took 0 val recv-rules list-length -> 1 }T
T{ e0 s" D" cst W app w-of add exc# -> 0 }T

\ ---- The motives' universe: large for a type never a proposition; asked of the kernel for
\ one constructor with fields in Prop; only Prop for two constructors.
: large? ( env -- flag ) 0 val val-params object? ;
T{ env-e large? -> true }T
: P ( field -- decl ) >r prop s" P" s" h" r> s" P" cst 0 bind one-ctor ;
T{ e0 s" A" nm none prop 0 ctor-3 0 1 1 ctor-n 0 swap 1 cells u8-field! 0 ctor-1 add took
   constant env-a  env-a ref s" A" cst P add took large? -> true }T
T{ e0 prop P add took large? -> false }T
: two ( -- decl ) none 0 prop s" P" s" P" nm s" a" nm. s" P" cst ctor-decl s" P" nm s" b" nm. s" P" cst
  ctor-decl list2 types1 0 block-of ;
T{ e0 two add took large? -> false }T
\ No constructor; one without fields, whose recursor has K: P : Prop | mk.
T{ e0 none 0 prop s" P" none types1 0 block-of add took dup large? swap 0 val recv-k?
   -> true false }T
T{ e0 prop s" P" s" P" cst one-ctor add took dup large? swap 0 val recv-k? -> true true }T
\ The name of the universe: u, and u_2 when u and u_1 are the block's own.
: u-block ( -- decl ) s" u" nm s" u_1" nm list2 0
  s" u" param s" u_1" param level-mk-max succ sort s" E" none types1 0 block-of ;
T{ env-e 0 val val-params hd s" u" nm name-eq
   e0 u-block add took 0 val val-params hd s" u_2" nm name-eq -> 1 1 }T
\ normalizes_to_zero, for K: a result universe imax u 0 or max 0 0; max 0 1 is not zero.
: k-at ( level -- flag ) sort s" P" s" P" cst one-ctor
  e0 swap add dup obj-tag if 0 ctor-get 0 val recv-k? else drop -99 then ;
T{ zero zero level-mk-max k-at  zero zero succ level-mk-max k-at
   zero succ zero level-mk-max k-at -> true false false }T
T{ zero succ zero level-mk-imax k-at -> true }T

\ ---- Nested occurrences: lst A := nil | cons; T | mk (lst T), two recursors.
: lst ( e -- e' ) s" L" cst swap app ;
: L-block ( -- decl ) none 1 s" A" type0 type0 0 bind s" L"
  s" L" nm s" nil" nm. s" A" type0 0 bv lst 0 bind ctor-decl
  s" L" nm s" cons" nm. s" A" type0 s" a" 0 bv s" l" 1 bv lst 2 bv lst 0 bind 0 bind 0 bind ctor-decl list2
  types1 0 block-of ;
e0 L-block add took constant env-l
env-l ref W lst w-of add took constant env-w
T{ env-w list-length env-l list-length - -> 4 }T        \ W, W.mk, W.rec, W.rec_1
T{ env-w 0 val val-name s" W" nm s" rec_1" nm. name-eq env-w 1 val recv-motives# unbox
   env-w 3 val ind-nested# unbox -> 1 2 1 }T
\ Each of a nested block's own is known to the session as inserted.
T{ env-w hd ks-inserted? env-w tl tl tl hd ks-inserted? -> true true }T
T{ env-w 0 val dup recv-all list-length swap recv-rules list-length -> 1 2 }T
\ T.rec_1 over a name that Lean's map has and the kernel does not see: alreadyDeclared, for an
\ unsafe block too.
: rec_1-there ( decl -- r )
  env-l ref s" W" nm s" rec_1" nm. none prop cval 0 axiom-val 0 cinfo-new swap list-cons
  swap add ;
T{ W lst w-of rec_1-there exc#  W lst w-of loosened rec_1-there exc# -> 1 1 }T
\ The same occurrence twice is one type; an occurrence under a binder of its own field.
T{ env-l ref type0 s" W" s" f" W lst s" g" W lst W 0 bind 0 bind one-ctor add took 0 val
   recv-motives# unbox -> 2 }T
T{ env-l ref s" p" prop W lst 0 bind w-of add took 0 val recv-motives# unbox -> 2 }T

\ An application of an earlier type that does not mention the block is no nested one; one
\ whose parameters hold a bound variable stops the build, and the kernel refuses it.
T{ env-l ref enum add took E lst w-of add took 0 val recv-motives# unbox -> 1 }T
T{ env-l ref s" i" type0 type0 W lam 0 bv app lst 0 bind w-of add
   s" LeanForth: nested inductive datatypes parameters cannot contain local variables" says?
   -> true }T

\ ---- Unsafe blocks (ADR 0023, Amendment 1): relaxed, every member marked so. A field that
\ positivity would refuse has no hypothesis; one that ends in the type has it, unless an
\ index mentions the block; what may still reduce stops the build.
: loose-facts ( decl -- isrec reflexive minor-fields rule-fields ) loosened rec-facts ;
: loose-val ( decl k -- val ) >r loosened e0 swap add took r> val ;
T{ W w-of 0 loose-val recv-unsafe?  W w-of 1 loose-val ctorv-unsafe?  W w-of 2 loose-val ind-unsafe?
   ks-relaxed? -> true true true true }T
: unsafe-slot+ ( n d cinfo -- n' ) drop lf-env-relaxed lf-safety-unsafe = 1 and + ;
T{ ks-close W w-of 0 loose-val drop lf-env-view drop  0 ' unsafe-slot+ ks-each -> 3 }T
\ Whether the motives are large is asked of the kernel, over the block without its recursors.
T{ env-a ref s" A" cst P loosened add took large? -> true }T
T{ e0 prop P loosened add took large? -> false }T
T{ W w-of loose-facts -> true false 2 1 }T
T{ s" i" W W 0 bind w-of loose-facts -> true true 2 1 }T          \ (i : W) -> W
T{ s" i" W prop 0 bind w-of loose-facts -> true true 1 1 }T       \ W -> Prop
T{ s" i" prop W 0 bind w-of loose-facts -> true true 2 1 }T
T{ type0 prop lam W app w-of loose-facts -> true false 1 1 }T
\ inductive X : Type 1 -> Type 1 | mk : field -> X Type
: type1 ( -- e ) zero succ succ sort ;
: X ( e -- e' ) s" X" cst swap app ;
: x-of ( field -- decl ) >r type1 type1 all s" X" s" f" r> type0 X 0 bind one-ctor ;
T{ type0 X x-of loose-facts -> true false 2 1 }T
T{ type0 X X x-of loose-facts -> true false 1 1 }T                 \ X (X Type)
\ (A safe block with that field is refused, as Lean's kernel does.)
T{ e0 type0 X X x-of add s" contains a non valid occurrence" says? -> true }T
\ A field that ends in D W, for a D that nothing unfolds: the builder itself stops at it in a
\ safe block; in an unsafe one it has no hypothesis.
lf-bridge-private >order
: unlooked ( name -- 0 ) drop 0 ;   : granted ( types ctors -- true ) 2drop true ;
: built-alone? ( decl -- flag ) ['] unlooked ['] granted ib-build ;
: over-W ( -- decl ) s" D" cst W app w-of ;
T{ over-W built-alone?  over-W loosened built-alone? -> false true }T
\ The other ends: a field's variable, a sort and a constant that is not there stay as they
\ are; what is stuck on a projection may still reduce, and stops the builder.
: over-F ( -- decl )   \ W.mk : (F : Type -> Type) -> F W -> W
  type0 s" W" s" F" type0 type0 all s" f" 0 bv W app W 0 bind 0 bind one-ctor ;
: proj-of-c ( -- e ) s" Pr" nm 0 box s" c" cst expr-mk-proj ;
T{ over-F loosened built-alone?  prop W app w-of loosened built-alone?
   proj-of-c W app w-of loosened built-alone? -> true true false }T
\ An unsafe field whose end, E.rec's application, may still reduce stops it.
: E.rec-of-W ( -- e ) s" E" nm s" rec" nm. zero succ list1 expr-mk-const W app ;
: in-env-e ( name -- cinfo | 0 ) env-e swap scan-env ;
T{ E.rec-of-W w-of loosened dup ' in-env-e ' granted ib-build
   swap ' unlooked ' granted ib-build -> false true }T
previous

\ ---- Refused by the kernel, in Lean's words, and nothing inserted (the environment
\ given back is what a refusal leaves: the caller's own).
T{ e0 W prop all w-of add s" arg #1 of 'W.mk' has a non positive occurrence" says? -> true }T
T{ e0 type0 s" W" prop one-ctor add s" invalid return type for 'W.mk'" says? -> true }T
T{ e0 none 0 none 0 block-of add s" must contain at least one inductive type." says? -> true }T
\ A parameter count past a cell, 2^70.
: huge ( -- nat ) 1 35 lshift cell-to-nat dup nat-mul ;
: huge-block ( -- decl )
  none huge type0 s" W" none types1 kind-induct 3 1 ctor-n 0 swap 3 cells u8-field! ;
T{ e0 huge-block add s" number of parameters is too big" says? -> true }T
\ Refused in the run ib-build asks for (a possibly propositional type).
T{ e0 s" P" cst prop all P add s" non positive" says? -> true }T
\ A gap: the field f : (Pr.mk W).1 shows its target only after a projection.
: Pr-block ( -- decl )
  zero succ succ sort s" Pr" s" fst" type0 s" Pr" cst 0 bind one-ctor ;
: first-of ( e -- e' ) s" Pr" nm s" mk" nm. none expr-mk-const swap app
  >r s" Pr" nm 0 box r> expr-mk-proj ;
e0 Pr-block add took constant env-p
T{ env-p ref W first-of w-of add dup exc# swap
   s" LeanForth: 'W' is not checked: its recursors were not built: 'W.mk' shows a binder"
   says? -> 12 true }T
\ A header read only by a projection, with an index: R : (Pr.mk (Prop -> Prop)).1.
T{ env-p ref prop prop all first-of s" R" none types1 none 0 rot 0 block-of add
   s" 'R' shows a binder or its target only after" says? -> true }T
\ The same as a parameter's binder: the second type of a block, its header a projection.
T{ env-p ref none 1 s" Y" nm prop prop all none type-decl
   s" Z" nm prop prop all first-of none type-decl list2 0 block-of add
   s" 'Z' shows a binder or its target only after" says? -> true }T
\ The two bounds of a build's reductions, on a field that ends after 2^17 - 1 of them: a build
\ without a bound fails here, before the fields below that never end or grow. The kernel is asked
\ after 1,000, and were it to accept the block so far, the build still stops, and says why.
: twice ( -- e ) type0 type0 1 bv 1 bv 0 bv app app lam lam ;   \ fun f x => f (f x)
: doublings ( n -- e ) type0 0 bv lam swap 0 ?do twice swap app loop W app ;
lf-bridge-private order+
variable asked-at
: accepts ( types ctors -- true ) 2drop ib ib-steps @ asked-at ! true ;
: no-look ( name -- 0 ) drop 0 ;
T{ 16 doublings w-of ' no-look ' accepts ib-build  asked-at @ -> false 1000 }T
T{ ib-stopped execute s" too many" search nip nip -> true }T
previous
\ Too many reductions: a field that beta reduces for ever is a gap, never a loop.
: omega ( -- e ) type0 0 bv 0 bv app lam dup dup inc app ;
\ After 1000 reductions the kernel is asked, which names the rule (fun z => z z z grows).
T{ e0 omega W app w-of add s" function expected in declaration 'W'" says? -> true }T
: grows ( -- e ) type0 0 bv 0 bv app 0 bv app lam dup dup inc app ;
T{ e0 grows W app w-of add s" function expected in declaration 'W'" says? -> true }T

\ ---- Metadata where Lean's kernel reads a block as written: the build stops, whatever the
\ kernel, which sees no mdata, would say; elsewhere it is accepted (KernelCalls.lean holds
\ Lean's own answers).
: mark ( e -- e' ) none swap expr-mk-mdata ;
: marks? ( r -- flag )   \ false for an environment
  dup obj-tag if drop false exit then
  s" has metadata (@& makes some) where Lean reads it" says? 0<> ;
: marked? ( decl -- flag ) e0 swap add marks? ;
: marked-l? ( decl -- flag ) env-l ref swap add marks? ;
: Yb ( e -- e' ) s" Y" cst swap app ;
: Yt ( e -- e' ) >r s" A" type0 r> 0 bind ;
: Y-block ( header ctor-type -- decl )
  >r >r none 1 s" Y" nm r> s" Y" nm s" mk" nm. r> ctor-decl list1 type-decl list1 0 block-of ;
: Y1h ( -- header ) type0 Yt ;
: Y-field ( field -- decl ) >r Y1h s" f" r> 1 bv Yb 0 bind Yt Y-block ;
\ The constructor's binders, the header's; the target, its head and its parameter.
T{ Y1h 0 bv Yb Yt mark Y-block marked?  Y1h mark 0 bv Yb Yt Y-block marked? -> true true }T
T{ type0 s" W" s" x" prop W 0 bind mark one-ctor marked?  type0 s" W" W mark one-ctor marked?
   -> true true }T
T{ Y1h 0 bv Yb mark Yt Y-block marked?  Y1h s" Y" cst mark 0 bv app Yt Y-block marked?
   Y1h 0 bv mark Yb Yt Y-block marked? -> true true true }T
\ An occurrence in a field: its head, its parameter, one a reduction erases; whole, fine.
T{ s" Y" cst mark 0 bv app Y-field marked?  0 bv mark Yb Y-field marked?
   type0 prop lam 0 bv mark Yb app Y-field marked?  0 bv Yb mark Y-field marked?
   -> true true true false }T
\ In an unsafe block too, when only unfolding shows it: D' Y A, D' := fun F a => F (mdata a).
: D'-def ( -- decl )
  s" D'" type0 type0 all type0 type0 all all
  type0 type0 all type0 1 bv 0 bv mark app lam lam def-of ;
e0 D'-def add took constant env-d
: in-env-d ( name -- cinfo | 0 ) env-d swap scan-env ;
: D'-of-Y ( -- decl ) s" D'" cst s" Y" cst app 0 bv app Y-field loosened ;
lf-bridge-private >order
T{ D'-of-Y ' in-env-d ' granted ib-build
   ib-stopped execute s" has metadata" string-prefix? -> false true }T
previous
\ With no parameters the marked head is read as the type, and a marked function reduces.
: added ( decl -- tag ) e0 swap add obj-tag ;   \ 1 when it was added
: no ( -- e ) prop 0 bv all ;   \ the false proposition
T{ s" x" prop type0 0 bind s" W" s" f" W mark no app s" W" cst no app 0 bind one-ctor added
   type0 0 bv lam mark W app w-of added -> 1 1 }T
\ A function into the block under mdata is not reflexive for Lean, unless another is.
T{ s" i" prop W 0 bind mark w-of marked? -> true }T
T{ type0 s" W" s" f" s" i" prop W 0 bind mark s" g" s" i" prop W 0 bind W 0 bind 0 bind one-ctor
   e0 swap add took 2 val ind-reflexive? -> true }T
\ Nested: equal but for mdata, the head marked; one occurrence with mdata is one type.
T{ type0 s" W" s" f" W lst s" g" W mark lst W 0 bind 0 bind one-ctor marked-l?
   s" L" cst mark W app w-of marked-l?  W mark lst w-of marked-l? -> true true false }T
T{ s" L" cst mark prop app w-of marked-l? -> false }T
\ The second type of a nested occurrence's block: its header is named when it is marked, and
\ Lean's sentence given when it is a definition, Fam := Type -> Type (inductive.cpp 1059).
: Fam-def ( -- decl ) s" Fam" zero succ succ sort type0 type0 all def-of ;
: V-block ( header2 -- decl )
  >r none 1 s" V1" nm Y1h s" V1" nm s" a" nm. s" V1" cst 0 bv app Yt ctor-decl list1 type-decl
  s" V2" nm r> none type-decl list2 0 block-of ;
: V-in ( env header2 -- r ) V-block add took s" V1" cst W app w-of add ;
T{ e0 Y1h mark V-in s" 'V2' has metadata" says? -> true }T
T{ e0 Fam-def add took s" Fam" cst V-in
   s" invalid nested inductive datatype, ill-formed declaration" says? -> true }T
\ A proposition's index that is a field: large elimination for the kernel, not for Lean. The
\ same in Type, and an index that is no field, are fine.
: R-of ( sort index -- decl )
  >r >r none 0 s" x" prop r> 0 bind s" R" s" R" nm s" mk" nm.
  s" n" prop s" R" cst r> app 0 bind ctor-decl list1 types1 0 block-of ;
: Rt-of ( sort index -- decl )
  >r >r none 0 s" x" type0 r> 0 bind s" R" s" R" nm s" mk" nm.
  s" n" type0 s" R" cst r> app 0 bind ctor-decl list1 types1 0 block-of ;
T{ prop 0 bv mark Rt-of marked?  prop 0 bv Rt-of e0 swap add obj-tag
   zero succ succ sort 0 bv mark Rt-of marked?  prop prop mark Rt-of marked? -> true 1 false false }T

\ ---- Names looked up last: a nested type's recursor in Lean's environment, unknown to
\ LeanForth's kernel (inserted by Lean code) or checked by it. T.rec is looked up first.
: prop-axiom ( name -- cinfo ) none type0 0 ctor-3 0 1 1 ctor-n 0 swap 1 cells u8-field! 0 ctor-1 ;
: rec1 ( -- name ) s" W" nm s" rec_1" nm. ;
T{ env-l ref rec1 prop-axiom swap list-cons W lst w-of add exc# -> 1 }T
T{ env-l ref rec1 prop-axiom add took W lst w-of add exc# -> 1 }T
T{ e0 s" W" nm s" rec" nm. prop-axiom swap list-cons W w-of add exc# -> 1 }T
\ It is found before a constructor's unknown constant is.
T{ e0 s" W" nm s" rec" nm. prop-axiom swap list-cons s" Zz" cst w-of add exc# -> 1 }T

\ ---- A nested occurrence of one of two mutual types brings both; a universe parameter of
\ the nested type is instantiated.
: M1b ( e -- e' ) s" M1" cst swap app ;
: M2b ( e -- e' ) s" M2" cst swap app ;
: pair-block ( -- decl )
  none 1 s" M1" nm Y1h s" M1" nm s" mk" nm. s" l" 0 bv M2b 1 bv M1b 0 bind Yt ctor-decl list1 type-decl
  s" M2" nm Y1h s" M2" nm s" mk" nm. 0 bv M2b Yt ctor-decl list1 type-decl list2 0 block-of ;
T{ e0 pair-block add took W M2b w-of add took dup 0 val val-name s" W" nm s" rec_2" nm. name-eq
   swap 0 val dup recv-motives# unbox swap recv-minors# unbox -> 1 3 3 }T
\ In what order Lean's map gets a block (the double has the last one first): all types, then
\ all constructors, then all recursors; with a nested occurrence type by type, and last the
\ nested types' recursors.
: names+ ( s env -- s' )
  dup scalar? if drop exit then  dup tl rot swap recurse  swap hd cinfo-val val-name msg-name+ s"  " msg+ ;
: block-of-two ( a u b v xt -- decl )   \ mutual, a | mk (x : xt b) | no  and  b | one (x : a) | two
  {: a u b v xt :}  none 0
  a u nm type0 a u nm s" mk" nm. s" x" b v cst xt execute a u cst 0 bind ctor-decl
    a u nm s" no" nm. a u cst ctor-decl list2 type-decl
  b v nm type0 b v nm s" one" nm. s" x" a u cst b v cst 0 bind ctor-decl
    b v nm s" two" nm. b v cst ctor-decl list2 type-decl  list2 0 block-of ;
T{ s" " msg-new e0 s" A1" s" B1" ' noop block-of-two add took names+ string-text
   s" A1 B1 A1.mk A1.no B1.one B1.two A1.rec B1.rec " compare -> 0 }T
T{ s" " msg-new env-l ref s" A2" s" B2" ' lst block-of-two add took names+ string-text
   s" L L.nil L.cons L.rec A2 A2.mk A2.no A2.rec B2 B2.one B2.two B2.rec A2.rec_1 " compare -> 0 }T

: vs ( -- e ) s" v" param succ sort ;
: ULb ( l e -- e' ) >r >r s" UL" r> cst-u r> app ;
: UL-block ( -- decl )
  s" v" nm list1 1 s" A" vs vs 0 bind s" UL" s" UL" nm s" mk" nm.
  s" A" vs s" a" 0 bv s" v" param 1 bv ULb 0 bind 0 bind ctor-decl list1 types1 0 block-of ;
T{ e0 UL-block add took zero W ULb w-of add took 0 val recv-motives# unbox -> 2 }T

\ ---- Each sentence of a block's refusal (add-decl.fs), the kernel's code its key.
: refused? ( decl c-addr u -- flag ) 2>r e0 swap add 2r> says? ;
: tag-of ( decl -- tag ) e0 swap add exc# ;
: Y1 ( ctors -- type ) >r s" Y" nm s" A" type0 type0 0 bind r> type-decl ;
: Y ( e -- e' ) s" Y" cst swap app ;
: Y-mk ( type -- decl )
  >r none 1 s" Y" nm s" mk" nm. r> ctor-decl list1 Y1 list1 0 block-of ;
: two-types ( t1 t2 nparams -- decl )
  {: t1 t2 n :} none n s" V" nm t1 none type-decl s" V2" nm t2 none type-decl list2 0 block-of ;
T{ s" A" type0 s" y" 0 bv Y Y 1 bv Y 0 bind 0 bind Y-mk
   s" invalid occurrence of datatype 'Y' being declared: it must be applied" refused? -> true }T
T{ none 1 none Y1 s" Yz" nm s" A" type0 type0 0 bind s" Yz" nm s" mk" nm.
   s" A" type0 s" y" type0 Y s" Yz" cst 1 bv app 0 bind 0 bind ctor-decl list1 type-decl list2
   0 block-of s" LeanForth: invalid occurrence of a datatype being declared" refused? -> true }T
T{ none 0 type0 s" W" s" W" nm s" a" nm. W ctor-decl s" W" nm s" a" nm. W ctor-decl list2 types1
   0 block-of s" duplicate constructor name 'W.a'" refused? -> true }T
T{ none 0 type0 s" W" s" W" nm s" mk" nm. s" A" type0 W 0 bind ctor-decl list1 types1 0 block-of
   s" LeanForth: the universe level of a field of 'W.mk' is too big" refused? -> true }T
T{ e0 s" G" nm none type0 type0 all 0 ctor-3 0 1 1 ctor-n 0 swap 1 cells u8-field! 0 ctor-1
   add took s" G" cst W app w-of add
   s" arg #1 of 'W.mk' contains a non valid occurrence" says? -> true }T
T{ s" _nested" nm s" W_1" nm. 0 box prop expr-mk-proj w-of
   s" invalid declaration 'W', it uses the reserved prefix '_nested'" refused? -> true }T
T{ type0 prop 0 two-types s" must live in the same universe" refused? -> true }T
T{ s" A" type0 type0 0 bind s" B" prop type0 0 bind 1 two-types
   s" parameters of all inductive datatypes must match" refused? -> true }T
T{ type0 type0 1 two-types s" LeanForth" refused? -> false }T
\ alreadyDeclared: a type twice; a constructor with the name of its type's recursor.
T{ none 0 s" W" nm type0 none type-decl s" W" nm type0 none type-decl list2 0 block-of tag-of
   -> 1 }T
T{ none 0 type0 s" W" s" W" nm s" rec" nm. W ctor-decl list1 types1 0 block-of tag-of -> 1 }T
\ An occurrence nested in J whose own constructor is not positive in its parameter.
T{ e0 none 1 s" A" type0 type0 0 bind s" J" s" J" nm s" mk" nm.
     s" A" type0 s" f" 0 bv prop all s" J" cst 1 bv app 0 bind 0 bind ctor-decl list1 types1
     0 block-of add took s" J" cst W app w-of add
   s" LeanForth: arg #1 of a nested occurrence's constructor has a non positive" says?
   -> true }T
\ A header that is no type; metavariables and free variables; a name taken before.
T{ s" t" cst s" W" none types1 none 0 rot 0 block-of tag-of -> 0 }T
T{ s" m" mv w-of tag-of  s" x" fv w-of tag-of -> 3 4 }T
T{ s" t" mv s" W" none types1 none 0 rot 0 block-of tag-of -> 3 }T
T{ env-e ref none 0 type0 s" W" s" E" nm s" a" nm. W ctor-decl list1 types1 0 block-of add exc#
   -> 1 }T

\ ---- A recursor spoiled after the build: the kernel's comparison (B3) refuses the run,
\ and Lean's environment gets nothing. begun prepares the add up to the builder's end.
lf-bridge-private >order
: look-double ( name -- cinfo | 0 ) env-l swap scan-env ;
: types-only ( name -- cinfo | 0 )
  look-double dup if dup cinfo-kind info-induct <> if drop 0 then then ;
: no-ask ( types ctors -- flag ) 2drop true ;
: begun ( decl -- )
  e0 over default-fuel call-start  kd kd-kenv @ ks-enter drop
  dup block-audit abort" the block was refused"  first-type named!
  ['] find+ ['] no-ask ib-build 0= abort" the block was not built" ;
\ The answer for decl after xt ( -- ) changed what was built.
: spoiled ( decl xt -- r flag ) >r begun r> execute true built ;
: rec0 ( -- val ) ib-recs 0 array-uget-borrowed ;
: put-field ( x val i -- ) {: x v i :} v i ctor-get v i x ctor-set dec ;
: nothing ( -- ) ;
: a-minor-more ( -- ) 3 box rec0 5 put-field ;
: k-set ( -- ) rec0 7 cells 1 ctor-set-uint8 ;
: rules-swapped ( -- )
  rec0 recv-rules dup hd counted swap tl hd counted swap list2 rec0 6 put-field ;
: a-rule-less ( -- ) rec0 recv-rules hd counted list1 rec0 6 put-field ;
: type-other ( -- ) prop rec0 0 ctor-get 2 put-field ;
: rhs-other ( -- ) prop rec0 recv-rules hd 2 put-field ;
: cidx-other ( -- ) 7 box ib-ctors 0 array-uget-borrowed 2 put-field ;
: rec-flag ( -- ) ib-types 0 array-uget-borrowed 6 cells 1 ctor-set-uint8 ;
: added? ( r flag -- flag ) nip ;
\ ib-build alone: a nested type whose constructors look does not find is a gap at that type,
\ as is a parameter count past a cell.
T{ W lst w-of dup ' look-double ' no-ask ib-build swap ' types-only ' no-ask ib-build
   ib-at s" L" nm name-eq -> true false 1 }T
T{ huge-block ' look-double ' no-ask ib-build -> false }T
T{ enum ' nothing spoiled added? -> true }T
\ A name the kernel calls declared that no two members share has no name to give.
T{ enum begun true block-run ok? lf-diag-already-declared block-exc give-back -> true 0 }T
T{ enum ' a-minor-more spoiled added? -> false }T
T{ enum ' k-set spoiled added? -> false }T
T{ enum ' rules-swapped spoiled added? -> false }T
T{ enum ' a-rule-less spoiled added? -> false }T
T{ enum ' type-other spoiled added? -> false }T
T{ enum ' rhs-other spoiled added? -> false }T
T{ enum ' cidx-other spoiled added? -> false }T
\ A flag the kernel only warns of (isRec on an enumeration) refuses the block too.
T{ enum ' rec-flag spoiled swap 0 ctor-get string-text
   s" 'E' is not checked: its counts or flags differ" search nip nip
   -> false true }T
T{ enum loosened ' rec-flag spoiled swap 0 ctor-get string-text
   s" 'E' is not checked: its counts or flags differ" search nip nip
   -> false true }T
\ Released after a refusal: the run, the environment, the names, and what was built.
T{ kd kd-run @ kd kd-kenv @ ib-recs -> 0 0 0 }T
previous

\ ---- What counts as a step (ib-step-most, ib-step-ask): one headBeta, with the definition
\ unfolded before it. D4 a, D4 := fun x => D3 x, ..., D1 := fun x => f x, is f a after 5; a term
\ without a redex costs the look; (fun x => fun y => y) a b both betas at once, and
\ (fun x => x) ((fun ...) a) those that it leaves, one each.
: x-fun ( body -- e ) >r s" x" nm s" A" cst r> 0 expr-mk-lambda ;
: chained ( env name u c-addr' u' -- env' )   \ def NAME : A := fun x => C x
  {: a u b v :}  a u s" A" cst b v cst 0 bv app x-fun 1 def ci swap list-cons ;
none s" D1" s" f" chained  s" D2" s" D1" chained  s" D3" s" D2" chained  s" D4" s" D3" chained constant chain
: in-chain ( name -- cinfo | 0 ) chain swap scan-env ;
lf-bridge-private order+
: steps-of ( e -- n ) lx-start  ['] in-chain ib ib-look !  0 ib ib-steps !  reduced drop  ib ib-steps @  lx-free ;
previous
: a-of ( e -- e' ) s" a" cst app ;
T{ s" D4" cst a-of steps-of  s" D1" cst a-of steps-of  s" f" cst a-of steps-of -> 5 2 1 }T
T{ 0 bv x-fun x-fun a-of a-of steps-of  0 bv a-of x-fun 0 bv x-fun app steps-of
   0 bv x-fun a-of 0 box swap expr-mk-mdata steps-of -> 1 2 2 }T

\ ---- Each allocation refused in turn: Lean's answer or excessiveMemory, never another
\ answer, or the runtime's out-of-memory panic (heap-throw-sweep).
: ok-or-memory? ( r -- flag ) dup obj-tag 1 = if drop true exit then 0 ctor-get kexc-memory = ;
enum constant enum-decl
: enum-run ( -- r ) e0 enum-decl ref add ;
T{ ' enum-run ' ok-or-memory? rt-internal-panic heap-throw-sweep nip -> 0 }T
W lst w-of constant nested-decl
: nested-run ( -- r ) env-l ref nested-decl ref add ;
T{ ' nested-run ' ok-or-memory? rt-internal-panic heap-throw-sweep nip -> 0 }T
bye
