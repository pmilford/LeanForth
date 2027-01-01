\ Unit tests of bridge/compare.fs (elab --compare): a file's constants beside a module's, each
\ way two of one name can compare and those only one side has, the unsafe and partial apart;
\ module data of another shape, a module file that is missing or no module file; the names
\ kept; a second comparison in the same context. module-parts.fs's mp-file, md-each and same-by?.
include ../support/heap-watch.fs
include support.fs
include leaks.fs
require ../../src/bridge/compare.fs

lf-bridge-private order+
wordlist dup order+ set-current   \ the test's own names first
include module-double.fs

\ The declarations of a set, and the ways of the last comparison: equal, near, proof, different,
\ only here, only in Lean's; the names as one text.
: set ( c1 .. cn n -- cinfos ) exprs ;
: inits ( -- imports ) s" Init" nm import-of 1 set ;   \ as each file has that is no `prelude`
: beside ( own lean -- flag ) inits inits rot 1 md-of compare-data ;
: ways ( loose? -- n1 .. n6 ) {: l :} cmp-renumbered 0 do i l compared drop loop ;
: names ( how loose? -- c-addr u )
  compared nip s" " msg-new swap [: ( s name -- s' ) msg-name+ s"  " msg+ ;] array-each string-text ;
: named ( c-addr u how loose? -- flag ) names compare 0= ;
: d-of ( c-addr u value -- cinfo ) >r type0 r> 1 def ci ;
: t-of ( type value -- cinfo ) 2>r s" t" 2r> thm ci ;
: lone ( own lean -- n1 .. n6 same? ) {: o l :} o 1 set l 1 set beside drop false ways compared-same? ;

\ ---- One constant on each side.
T{ s" d" prop d-of s" d" prop d-of lone -> 1 0 0 0 0 0 true }T
T{ s" d" prop d-of s" d" prop prop all d-of lone -> 0 0 0 1 0 0 false }T     \ another value
T{ s" d" prop d-of s" d" type0 prop prop all 1 def ci lone -> 0 0 0 1 0 0 false }T
T{ s" d" prop A 1 def ci s" d" type0 A 1 def ci lone -> 0 0 0 1 0 0 false }T   \ another type
T{ s" d" prop d-of s" e" prop d-of lone -> 0 0 0 0 1 1 false }T
T{ s" d" cmp-here false named s" e " cmp-lean false named s" d " cmp-here false named -> false true true }T
\ Theorems: another proof of one statement, another statement.
T{ A s" p" cst t-of A s" q" cst t-of lone -> 0 0 1 0 0 0 false }T
T{ s" t " cmp-proof false named -> true }T
T{ A s" p" cst t-of prop s" p" cst t-of lone -> 0 0 0 1 0 0 false }T
\ A theorem whose list of names is none: an expression stands there. Like nothing, itself included.
: unlisted ( -- cinfo ) s" t" nm none A cval s" p" cst A thm-val 2 decl ci ;
T{ none none equal-names?  A none equal-names?  none A equal-names?  A A equal-names? -> true false false false }T
T{ unlisted A s" p" cst t-of lone  unlisted unlisted lone -> 0 0 0 1 0 0 false 0 0 0 1 0 0 false }T
\ Another kind: an axiom for a theorem, a definition for a theorem.
T{ A s" p" cst t-of s" t" A 0 ax ci lone -> 0 0 0 1 0 0 false }T
T{ s" t" A 0 ax ci s" t" A 0 ax ci lone -> 1 0 0 0 0 0 true }T
T{ A s" p" cst t-of s" t" A s" p" cst 1 def ci lone -> 0 0 0 1 0 0 false }T
\ Two that differ only in a binder's name or kind, or in the hints: apart, and not Lean's.
: lam-y ( t b -- e ) >r >r s" y" nm r> r> 0 expr-mk-lambda ;
T{ s" d" prop 0 bv lam d-of s" d" prop 0 bv lam-y d-of lone -> 0 1 0 0 0 0 false }T
T{ s" d " cmp-near false named -> true }T
: arrow ( kind -- e ) >r s" x" nm prop prop r> expr-mk-forall ;
: c-of ( kind -- cinfo ) >r s" d" r> arrow A 1 def ci ;
T{ 0 c-of 0 c-of lone 0 c-of 1 c-of lone -> 1 0 0 0 0 0 true 0 1 0 0 0 0 false }T
T{ 0 arrow s" p" cst t-of 1 arrow s" p" cst t-of lone -> 0 1 0 0 0 0 false }T
\ (Another proof of a statement whose binder is of another kind: not one statement.)
T{ 0 arrow s" p" cst t-of 1 arrow s" q" cst t-of lone -> 0 0 0 1 0 0 false }T
T{ A 0 arrow t-of A 1 arrow t-of lone -> 0 1 0 0 0 0 false }T
: hinted ( hints -- cinfo )
  >r s" d" nm none type0 cval-new prop r> s" d" nm 0 box list-cons 1 defn-new kind-defn cinfo-new ;
: hints2 ( hints1 hints2 -- n1 .. n6 same? ) swap hinted swap hinted lone ;
T{ 0 box 1 box hints2 1 box 1 box hints2 -> 0 1 0 0 0 0 false 1 0 0 0 0 0 true }T
T{ 1 regular 2 regular hints2 2 regular 2 regular hints2 -> 0 1 0 0 0 0 false 1 0 0 0 0 0 true }T
T{ 2 box dup hints2 -> 0 0 0 1 0 0 false }T   \ no hints at all
\ ---- Names that Lean makes up: x._@.M.N._hygCtx._hyg.K, one but for N and K.
: hyg ( K N M-addr M-u x-addr x-u -- name )
  nm s" _@" nm.  -rot nm.  swap nm#  s" _hygCtx" nm.  s" _hyg" nm.  swap nm# ;
: like? ( n1 n2 -- flag ) 2dup like-name? -rot dec dec ;
T{ 7 5 s" M" s" x" hyg 7 5 s" M" s" x" hyg like? -> true }T
T{ 7 5 s" M" s" x" hyg 9 5 s" M" s" x" hyg like? -> true }T
T{ 7 5 s" M" s" x" hyg 7 6 s" M" s" x" hyg like? -> true }T
T{ 7 5 s" M" s" x" hyg 9 6 s" M" s" x" hyg like? -> true }T
T{ 7 5 s" M" s" x" hyg 7 5 s" M" s" y" hyg like? -> false }T      \ another variable
T{ 7 5 s" M" s" x" hyg 7 5 s" L" s" x" hyg like? -> false }T      \ of another module
T{ 7 5 s" M" s" x" hyg s" x" nm like?  s" x" nm 7 5 s" M" s" x" hyg like? -> false false }T
T{ 7 5 s" M" s" x" hyg 2 nm# 7 5 s" M" s" x" hyg like? -> false }T    \ a scope more
T{ s" x" nm 1 nm# s" x" nm 2 nm# like? -> false }T                 \ not made up: a number is a name's own
T{ s" x" nm 3 nm# s" _hyg" nm. 1 nm# s" x" nm 4 nm# s" _hyg" nm. 1 nm# like? -> false }T  \ no _hygCtx
\ Behind the made-up part: another beginning, one that has less before it.
: scoped ( name K -- name' ) >r s" _hyg" nm. r> nm# ;
T{ s" x" nm 3 nm# 1 scoped s" y" nm 3 nm# 2 scoped like? -> false }T
T{ s" x" nm 1 scoped s" a" nm s" x" nm. 1 scoped like?  s" a" nm s" x" nm. 1 scoped s" x" nm 2 scoped like? -> false false }T
\ (One made up from one that was: both have their counts and hashes.)
: hyg2 ( K' N K -- name )
  >r s" x" nm s" _@" nm. s" M" nm. over nm# s" _hygCtx" nm. r> nm#
  s" M" nm. swap nm# s" _hygCtx" nm. s" _hyg" nm. swap nm# ;
T{ 57 5 49 hyg2 58 5 49 hyg2 like?  57 5 49 hyg2 57 6 49 hyg2 like?  57 5 49 hyg2 57 5 50 hyg2 like?
   57 5 49 hyg2 57 5 s" M" s" x" hyg like? -> true true true false }T
T{ s" x" nm s" _hyg" nm. 1 nm# s" x" nm s" _hyg" nm. s" a" nm. like? -> false }T
T{ s" x" nm s" x" nm like?  s" x" nm s" y" nm like?  0 box s" y" nm like? -> true false false }T
: lam-n ( name kind -- e ) >r prop 0 bv r> expr-mk-lambda ;
: made ( K N -- name ) s" M" s" x" hyg ;
: under ( e -- cinfo ) >r s" d" r> d-of ;
: seventh ( c1 c2 -- n n' same? alike? )
  lone nip nip nip nip nip cmp-renumbered compared# swap compared-alike? ;
T{ 1 2 made 0 lam-n under 3 4 made 0 lam-n under seventh -> 0 1 false true }T
T{ s" d " cmp-renumbered false named -> true }T
T{ 1 2 made 0 lam-n under 1 2 made 0 lam-n under seventh -> 1 0 true true }T
T{ 1 2 made 0 lam-n under 1 2 made 1 lam-n under seventh -> 0 0 false false }T   \ another kind
T{ 1 2 made 0 lam-n under s" x" nm 0 lam-n under seventh -> 0 0 false false }T   \ a name of one's own
\ ---- The place of a recursive call, which Lean notes as a number in a proof by termination_by.
: noted ( value key-addr key-u e -- e' )   \ the note on e: _recApp and the place
  >r nm swap 0 ctor-2  s" _recApp" nm s" f a" mk-string 0 ctor-1 0 ctor-2  swap 0 box list-cons list-cons
  r> expr-mk-mdata ;
: at-byte ( n -- value ) box 3 ctor-1 ;
: proof-at ( n -- e ) at-byte s" _recAppPos" s" p" cst noted ;
: eighth ( c1 c2 -- n7 n8 same? alike? )
  lone nip nip nip nip nip nip cmp-renumbered compared# cmp-noted compared# rot compared-alike? ;
T{ A 7 proof-at t-of A 9 proof-at t-of eighth -> 0 1 false true }T
T{ s" t " cmp-noted false named -> true }T
T{ A 7 proof-at t-of A 7 proof-at t-of eighth -> 0 0 true true }T
\ Beside a note, any other difference counts: another proof below it, another key, a text for the
\ number, no note, another statement; and so does a note in a statement, or in a definition.
T{ A 7 proof-at t-of A 9 at-byte s" _recAppPos" s" q" cst noted t-of lone -> 0 0 1 0 0 0 false }T
T{ A 7 proof-at t-of A 9 at-byte s" place" s" p" cst noted t-of lone -> 0 0 1 0 0 0 false }T
T{ A 9 at-byte s" place" s" p" cst noted t-of A 7 proof-at t-of lone -> 0 0 1 0 0 0 false }T
T{ A 7 at-byte s" place" s" p" cst noted t-of A 9 at-byte s" place" s" p" cst noted t-of lone -> 0 0 1 0 0 0 false }T
T{ A 7 proof-at t-of A s" a" mk-string 0 ctor-1 s" _recAppPos" s" p" cst noted t-of lone -> 0 0 1 0 0 0 false }T
T{ A 7 proof-at t-of A s" p" cst t-of lone -> 0 0 1 0 0 0 false }T
T{ A 7 proof-at t-of prop 9 proof-at t-of lone -> 0 0 0 1 0 0 false }T
T{ 7 at-byte s" _recAppPos" A noted s" p" cst t-of 9 at-byte s" _recAppPos" A noted s" p" cst t-of lone -> 0 0 0 1 0 0 false }T
T{ 7 proof-at under 9 proof-at under lone -> 0 0 0 1 0 0 false }T
\ With made-up numbers beside it, it is still the note's.
T{ A 7 at-byte s" _recAppPos" 1 2 made 0 lam-n noted t-of A 9 at-byte s" _recAppPos" 3 4 made 0 lam-n noted t-of eighth
   -> 0 1 false true }T
: let-n ( name -- e ) prop A 0 bv 0 expr-mk-let ;
T{ 1 2 made let-n under 3 4 made let-n under seventh -> 0 1 false true }T
T{ 1 2 made let-n under s" y" nm let-n under seventh -> 0 0 false false }T
\ ---- A made-up name that a constant holds as data, r._@.M.N._hygCtx._hyg.K written out: another N
\ or K in Lean's helper of a sign, local or not, is a class of its own, and Lean's for
\ a text. In any other constant it is a difference.
include quoted-names.fs
: ninth ( c1 c2 -- n1 .. n6 n9 alike? ) lone drop cmp-quoted compared# compared-alike? ;
T{ 1 2 q around in-sign 1 3 q around in-sign ninth -> 0 0 0 0 0 0 1 true }T
T{ s" _private.M.0._aux_M___macroRules__private_M_0_term_x__1 " cmp-quoted false named  cmp-renumbered compared#  compared-same? -> true 0 false }T
T{ compared-alike? compared-same? -> true false }T
T{ 1 2 q in-open-sign 1 3 q in-open-sign ninth  1 2 q in-scoped-sign 4 2 q in-scoped-sign ninth
   -> 0 0 0 0 0 0 1 true 0 0 0 0 0 0 1 true }T
T{ 0 box sign-name?  s" _aux_M___macroRules_A_term_x_1" nm dup sign-name? swap dec -> false true }T
T{ 1 2 q in-open-sign 1 3 s" M2" s" r" q-made in-open-sign ninth -> 0 0 0 1 0 0 0 false }T
T{ 1 2 q in-sign 4 2 q in-sign ninth -> 0 0 0 0 0 0 1 true }T
T{ A 1 2 q t-of A 4 3 q t-of ninth  1 2 q s" p" cst t-of 1 3 q s" p" cst t-of ninth
   -> 0 0 1 0 0 0 0 false 0 0 0 1 0 0 0 false }T
: no-sign-differs? ( i -- flag )   \ (of the theorems the proof)
  no-signs-with ninth {: equal near proof other here lean quoted alike? :}
  proof other + 1 = equal near here lean quoted + + + + 0= and alike? 0= and ;
: no-signs-differ? ( -- flag ) true #no-signs 0 do i no-sign-differs? and loop ;
T{ no-signs-differ? -> true }T
T{ 1 2 q in-sign 1 3 q own-named ninth  1 2 q in-sign 1 3 q other-typed ninth
   -> 0 0 0 0 1 1 0 false 0 0 0 1 0 0 0 false }T
T{ 1 2 q around in-sign 1 2 q around in-sign ninth -> 1 0 0 0 0 0 0 true }T
\ (With a bound variable's made-up number beside it.)
: lam-q ( K N e -- e' ) >r made prop r> 0 expr-mk-lambda ;
T{ 5 6 1 2 q lam-q in-sign 7 8 1 3 q lam-q in-sign ninth -> 0 0 0 0 0 0 1 true }T
\ Any other number, and the same number elsewhere, is a difference: in a name that is not made up, in
\ no name, where only one of the numeral's two literals is another, or behind a made-up name.
: differs ( e1 e2 -- flag )
  in-sign swap in-sign swap lone 2drop 2drop 2drop drop cmp-different compared# 1 = ;
T{ q0 s" x" q. 2 q# around q0 s" x" q. 3 q# around differs -> true }T
T{ 2 2 num-of around 3 3 num-of around differs  2 nat-lit around 3 nat-lit around differs -> true true }T
T{ q0 s" _hyg" q. 2 2 num-of q-with q0 s" _hyg" q. 2 3 num-of q-with differs -> true }T
T{ q0 s" _hyg" q. 2 2 prop num-as q-with q0 s" _hyg" q. 3 3 prop num-as q-with differs -> true }T
T{ q0 s" _hyg" q. 2 nat-lit q-with q0 s" _hyg" q. 3 nat-lit q-with differs -> true }T
T{ 1 2 q 5 5 num-of app 1 2 q 6 6 num-of app differs  1 2 q s" y" q. 5 q# 1 2 q s" y" q. 6 q# differs -> true true }T
\ A number that is no literal, or of another instance than Lean's quotation has.
: of-nat ( e e' -- e'' ) >r >r s" OfNat.ofNat" dcst s" Nat" dcst app r> app r> app ;
: inst ( e -- e' ) >r s" instOfNatNat" dcst r> app ;
: named-by ( number -- e ) >r q0 s" _hyg" q. r> q-with ;
T{ s" n" cst s" n" cst inst of-nat named-by s" m" cst s" m" cst inst of-nat named-by differs -> true }T
T{ 2 nat-lit s" i" cst of-nat named-by 3 nat-lit s" i" cst of-nat named-by differs -> true }T
\ Another variable, another module, other words for the parts.
T{ 1 2 q 1 3 s" M" s" s" q-made differs  1 2 q 1 3 s" L" s" r" q-made differs -> true true }T
T{ s" g" cst q0 app s" _hyg" q. 1 q# s" g" cst q0 app s" _hyg" q. 2 q# differs -> true }T
T{ q0 s" _hyg" q. s" Bool" dcst q-with q0 s" _hyg" q. 1 q# differs -> true }T
\ A second difference beside it counts: before it, behind it, or in the type.
T{ s" f" cst 1 2 q app s" g" cst 1 3 q app differs  1 2 q around 1 3 q s" f" cst swap app s" q" cst app differs -> true true }T
T{ s" d" A 1 2 q 1 def ci s" d" type0 1 3 q 1 def ci lone -> 0 0 0 1 0 0 false }T
T{ A 7 proof-at t-of A 9 proof-at t-of eighth -> 0 1 false true }T   \ (a position note is a class for itself)
\ quoted-name by itself: the name, or 0.
: spelt? ( e name -- flag ) >r quoted-name dup r@ name-eq 0<> swap dec r> dec ;
T{ 1 2 q 1 2 s" M" s" r" hyg spelt?  q0 0 box spelt? -> true true }T
T{ prop quoted-name  q0 1 nat-lit q-with quoted-name  s" Lean.Name.mkStr" dcst prop app 1 nat-lit app quoted-name -> 0 0 0 }T
\ ---- The place of a panic, a class of its own (placed.fs), and Lean's for a text.
include panic-terms.fs
: tenth ( c1 c2 -- placed# different# alike? )
  lone 2drop 2drop 2drop drop cmp-placed compared# cmp-different compared# compared-alike? ;
T{ 1 2 panic-at under 3 4 panic-at under tenth -> 1 0 true }T
T{ s" d " cmp-placed false named  compared-alike? compared-same? -> true true false }T
\ Only where the two functions, and Lean.Macro, are Lean's: the file and the module import Init.
: lone-with ( own lean ours leans how -- n' different# )   \ ours, leans: imports
  {: o l i j how :}  o 1 set i j l 1 set 1 md-of compare-data drop  how compared# cmp-different compared# ;
: other-imports ( i -- imports )   \ none, another module, one of Lean's below Init
  case 0 of 0 set endof  1 of s" M" nm import-of 1 set endof  2 of s" Init.Prelude" nm import-of 1 set endof endcase ;
: moved ( how -- own lean )
  cmp-placed = if 1 2 panic-at under 3 4 panic-at under else 1 2 q in-sign 1 3 q in-sign then ;
: none-with? ( how ours leans -- flag )
  {: how i j :} how moved i j how lone-with 1 = swap 0= and ;
: none-of? ( i how -- flag ) swap dup other-imports swap other-imports none-with? ;
T{ 0 cmp-placed none-of? 1 cmp-placed none-of? 2 cmp-placed none-of? 0 cmp-quoted none-of? 2 cmp-quoted none-of?
   -> true true true true true }T
T{ cmp-placed inits 1 other-imports none-with?  cmp-placed 1 other-imports inits none-with?  cmp-quoted 0 set inits none-with?
   -> true true true }T
: m-and-init ( -- imports ) s" M" nm import-of s" Init" nm import-of 2 set ;
T{ cmp-placed moved m-and-init m-and-init cmp-placed lone-with -> 1 0 }T
\ Of a function's type, before an argument; and beside a position note in a proof, not in a statement.
T{ 1 2 panic-at A app under 1 3 panic-at A app under tenth  1 2 panic-at A app under 1 3 panic-at prop app under tenth
   -> 1 0 true 0 1 false }T
: noted-panic ( n l c -- e ) panic-at >r at-byte s" _recAppPos" r> noted ;
T{ A 7 1 2 noted-panic t-of A 9 1 3 noted-panic t-of tenth -> 1 0 true }T
T{ 7 1 2 noted-panic s" p" cst t-of 9 1 3 noted-panic s" p" cst t-of tenth  7 1 2 noted-panic under 9 1 3 noted-panic under tenth
   -> 0 1 false 0 1 false }T
T{ 1 2 panic-at under 1 4 panic-at under tenth  1 2 bare-panic under 3 2 bare-panic under tenth
   -> 1 0 true 1 0 true }T
T{ 1 2 panic-at under 1 2 panic-at under tenth -> 0 0 true }T
T{ 1 nat-lit 2 nat-lit panic-of under 3 3 num-of 2 nat-lit panic-of under tenth -> 1 0 true }T
\ In a statement too: the two are equal by definition. With a bound variable's number beside it.
T{ 1 2 panic-at s" p" cst t-of 1 3 panic-at s" p" cst t-of tenth
   5 6 1 2 panic-at lam-q under 7 8 1 3 panic-at lam-q under tenth -> 1 0 true 1 0 true }T
\ Every other difference counts: the text, the declaration, the function, the same numbers in a
\ function of the file's own, or anywhere else, what is no number, and a second one beside it.
: unplaced? ( e1 e2 -- flag ) under swap under swap tenth 0= swap 1 = and swap 0= and ;
T{ 1 2 other-text 1 3 panic-at unplaced?  1 2 panic-at 1 3 s" e" panic-in unplaced? -> true true }T
T{ 1 2 panic-at 1 3 bare-panic unplaced?  1 2 own-panic 1 3 own-panic unplaced? -> true true }T
T{ 1 2 panic-at 5 5 num-of app 1 3 panic-at 6 6 num-of app unplaced?  5 5 num-of around 6 6 num-of around unplaced?
   -> true true }T
T{ s" n" cst 2 nat-lit panic-of s" m" cst 2 nat-lit panic-of unplaced?
   1 nat-lit s" n" cst panic-of 1 nat-lit 2 nat-lit panic-of unplaced?
   2 2 num-of 1 nat-lit panic-of 2 3 num-of 1 nat-lit panic-of unplaced? -> true true true }T
T{ s" d" A 1 2 panic-at 1 def ci s" d" type0 1 3 panic-at 1 def ci tenth -> 0 1 false }T
T{ 1 2 q around under 1 3 q around under tenth  1 2 q around in-sign 1 3 q around in-sign tenth -> 0 1 false 0 0 true }T
:noname 1 2 panic-at 1 3 panic-at 2dup expr-placed drop dec dec ; constant placed-once
T{ placed-once leaked-by -> 0 }T
\ Universe parameters: other names, another number.
: with-params ( list -- cinfo )
  s" f" nm swap type0 cval prop 1 regular s" f" nm 0 box list-cons 1 defn-val 1 decl ci ;
: u-list ( c-addr u -- list ) nm 0 box list-cons ;
T{ s" u" u-list with-params s" u" u-list with-params lone -> 1 0 0 0 0 0 true }T
T{ s" u" u-list with-params s" v" u-list with-params lone -> 0 0 0 1 0 0 false }T
T{ s" u" u-list with-params 0 box with-params lone -> 0 0 0 1 0 0 false }T
\ An expression that cannot be walked is never found equal, even to itself.
T{ s" d" s" x" fv d-of dup lone -> 0 0 0 1 0 0 false }T
: eqv? ( e1 e2 -- flag ) ['] expr-eqv same-by? ;
T{ s" x" fv dup eqv? prop prop eqv? prop type0 eqv? -> false true false }T

\ ---- Every field of the other kinds: made twice alike, then with one field other.
\ other@ ( k x y -- z )  y for field k when it is the one that differs, else x.
variable other   -1 other !
: pick2 ( x y k -- z ) other @ = if nip else drop then ;
: nat-of ( k -- n ) >r 1 2 r> pick2 ;
: name-of ( k -- n ) >r s" i" s" j" r> other @ = if 2swap then 2drop nm ;
: list-of ( k -- list ) name-of 0 box list-cons ;
: head ( -- cval ) s" d" nm none type0 cval-new ;
: ind1 ( -- cinfo )
  head 0 nat-of 1 nat-of 2 list-of 3 list-of 4 nat-of 5 nat-of 1- 6 nat-of 1- ind-new
  info-induct cinfo-new ;
: ctor1 ( -- cinfo ) head 0 name-of 1 nat-of 2 nat-of 3 nat-of ctorv-new info-ctor cinfo-new ;
: rule1 ( -- rule ) 6 name-of 7 nat-of box prop type0 8 pick2 0 ctor-3 ;
: rec1 ( -- cinfo )
  head 0 list-of 1 nat-of 2 nat-of 3 nat-of 4 nat-of rule1 0 box list-cons 5 nat-of 1-
  recv-new info-rec cinfo-new ;
: opaque1 ( -- cinfo ) head prop type0 0 pick2 1 list-of 0 3 1 ctor-n kind-opaque cinfo-new ;
: quot1 ( -- cinfo )
  0 nat-of head 0 1 1 ctor-n 1 cells u8-field! info-quot cinfo-new ;
: alike-but ( xt k -- same? ) {: xt k :}
  -1 other ! xt execute  k other ! xt execute  -1 other !  lone {: s :} 2drop 2drop 2drop s ;
: all-seen ( xt n -- flag ) {: xt n :}   \ alike when none differs, unlike for each field
  xt -1 alike-but  n 0 ?do xt i alike-but 0= and loop ;
T{ ' ind1 7 all-seen ' ctor1 4 all-seen ' rec1 9 all-seen ' opaque1 2 all-seen ' quot1 1 all-seen
   -> true true true true true }T
\ An axiom and one of the quotient constants, alike in all but that.
: quot0 ( -- cinfo ) 0 head 0 1 1 ctor-n 1 cells u8-field! info-quot cinfo-new ;
T{ quot0 quot0 lone s" d" type0 0 ax ci quot0 lone -> 1 0 0 0 0 0 true 0 0 0 1 0 0 false }T
\ Fields of another shape: never equal, even to their like.
: rec-with ( rules -- cinfo )
  >r head none 1 1 1 1 r> false recv-new info-rec cinfo-new ;
: itself ( cinfo -- same? ) dup lone {: s :} 2drop 2drop 2drop s ;
T{ 3 box rec-with itself 3 box 0 box list-cons rec-with itself 0 box rec-with itself
   -> false false true }T
: rule-with ( ctor fields -- cinfo ) prop 0 ctor-3 0 box list-cons rec-with ;
T{ s" i" nm 1 box rule-with itself 3 box 1 box rule-with itself
   s" i" nm s" x" mk-string rule-with itself -> true false false }T

\ ---- Unsafe and partial ones, apart; unlike in class: with those that prove something.
: d-class ( class -- cinfo ) >r s" d" type0 prop r> def ci ;
: classes ( class1 class2 -- same? ) d-class swap d-class 1 set swap 1 set beside drop compared-same? ;
T{ 0 0 classes false ways true ways -> true 0 0 0 0 0 0 1 0 0 0 0 0 }T
T{ 2 2 classes false ways true ways -> true 0 0 0 0 0 0 1 0 0 0 0 0 }T
T{ 0 2 classes false ways true ways -> false 0 0 0 0 0 0 0 0 0 1 0 0 }T
T{ 1 0 classes false ways true ways -> false 0 0 0 1 0 0 0 0 0 0 0 0 }T
T{ 2 1 classes false ways true ways -> false 0 0 0 1 0 0 0 0 0 0 0 0 }T
\ Only an unsafe one is missing: still not the same.
T{ 0 set 0 d-class 1 set beside true ways compared-same? -> true 0 0 0 0 0 1 false }T

\ ---- Two sets: the counts, the first names in order, no more than names-most of them.
: many ( n -- cinfos )
  mk-empty-array swap 0 ?do s" m" nm i nm# {: n :}
    n none type0 cval prop 1 regular n 0 box list-cons 1 defn-val 1 decl ci array-push loop ;
T{ 7 many 0 set beside false ways compared-same? -> true 0 0 0 0 7 0 false }T
T{ s" m.0 m.1 m.2 m.3 m.4 " cmp-here false named -> true }T
T{ 7 many 9 many beside false ways s" m.7 m.8 " cmp-lean false named -> true 7 0 0 0 0 2 true }T
T{ 0 set 0 set beside false ways compared-same? -> true 0 0 0 0 0 0 true }T
T{ 5 many 5 many beside compared-same? -> true true }T   \ nothing is left of the one before

\ ---- A module's data of another shape; a file. (A closure begun, as a session begins one:
\ cl-again then forgets a refusal.)
' mp-find ' none-pass ' cl-at-once cl-start
: why? ( c-addr u -- flag ) compare-why dup if string-text 2swap search nip nip else nip nip then ;
T{ 0 set 0 set 0 box compare-data s" malformed module data" why? -> false true }T
T{ cl-again 0 set  s" t" A A thm decl-val 9 ctor-1 1 set beside s" is malformed" why? -> false true }T
\ A constant whose name is no Name or not the one the file gives; two of one name; names
\ and constants that differ in number.
: data-with ( names consts -- md )
  mk-empty-array -rot mk-empty-array mk-empty-array 0 5 1 ctor-n 1 swap 5 cells u8-field! ;
: beside-named ( names consts -- flag ) cl-again data-with >r 0 set 0 set r> compare-data ;
: d1 ( -- cinfo ) s" d" prop d-of ;
T{ 3 box 1 set d1 1 set beside-named s" the constant" why? -> false true }T
T{ s" e" nm 1 set d1 1 set beside-named s" 'e' is malformed" why? -> false true }T
T{ 0 set d1 1 set beside-named s" differ in number" why? -> false true }T
T{ s" d" nm s" d" nm 2 set d1 d1 2 set beside-named s" two constants 'd'" why? -> false true }T
T{ s" d" nm 1 set d1 1 set beside-named -> true }T
: file ( c-addr u -- flag ) msg-new >r 0 set 0 set s" M" nm r> compare-with ;
T{ s" tests/bridge/fixtures/none.olean" file s" does not exist" why? -> false true }T
: plain ( -- c-addr u ) s" tests/bridge/fixtures/PlainModule.olean" ;
T{ plain file cmp-lean false compared drop 0> compared-same? -> true true false }T
\ Its own constants beside themselves.
: data-of ( c-addr u -- md ) msg-new s" M" nm swap mp-file ;
: own-of ( c-addr u -- cinfos imports ) data-of dup md-constants swap md-imports ;
T{ plain own-of plain msg-new s" M" nm swap compare-with compared-same?
   cmp-equal false compared drop 0> -> true true true }T
\ ---- The imports: names and marks count, the order does not; each that only one has is told.
: marked ( c-addr u all public meta -- import )
  2>r >r nm import-of  1 cells r> flag-at  1 cells 1+ 2r> >r flag-at  1 cells 2 + r> flag-at ;
: texts ( leans? -- c-addr u )
  compared-imports s" " msg-new swap [: string-text msg+ s" ;" msg+ ;] array-each string-text ;
: with-both ( ours leans -- same? )   \ one constant, equal
  s" d" prop d-of 1 set {: i j l :}  s" d" prop d-of 1 set i j l 1 md-of compare-data 0= abort" not compared"
  imports-same? dup compared-same? <> over compared-alike? <> or abort" two answers" ;
: texts-are? ( c-addr u c-addr2 u2 -- flag )   \ only here, only in Lean's
  true texts compare 0= >r  false texts compare 0= r> and ;
: P-with ( all public meta -- imports ) 2>r >r s" A.P" r> 2r> marked 1 set ;
T{ inits inits with-both  0 set 0 set with-both  s" " s" " texts-are? -> true true true }T
T{ m-and-init s" Init" nm import-of s" M" nm import-of 2 set with-both  s" " s" " texts-are? -> true true }T
T{ m-and-init inits with-both  s" import M;" s" " texts-are?  inits m-and-init with-both  s" " s" import M;" texts-are?
   -> false true false true }T
T{ inits 1 other-imports with-both  s" import Init;" s" import M;" texts-are? -> false true }T
T{ 1 0 0 P-with 1 0 0 P-with with-both  0 1 0 P-with 0 1 0 P-with with-both  0 0 1 P-with 0 0 1 P-with with-both -> true true true }T
T{ 1 0 0 P-with 0 0 0 P-with with-both  s" import all A.P;" s" import A.P;" texts-are? -> false true }T
T{ 0 1 1 P-with 0 1 0 P-with with-both  s" public meta import A.P;" s" public import A.P;" texts-are? -> false true }T
T{ 0 1 0 P-with 0 0 1 P-with with-both  s" public import A.P;" s" meta import A.P;" texts-are? -> false true }T
T{ 1 1 1 P-with 0 1 1 P-with with-both  s" public meta import all A.P;" s" public meta import A.P;" texts-are? -> false true }T
\ (Nothing is left of them for the next comparison.) Imports of another shape are refused.
T{ s" d" prop d-of s" d" prop d-of lone -> 1 0 0 0 0 0 true }T
: shaped-so ( imports -- flag ) cl-again >r 0 set 0 set r> 0 set 1 md-of compare-data ;
: refused-so? ( imports -- flag ) shaped-so s" malformed imports of the module file" why? swap 0= and ;
T{ 0 box refused-so?  0 box 1 set refused-so?  s" x" mk-string 1 set refused-so?  3 box 0 1 3 alloc-ctor 0 field! 1 set refused-so?
   s" M" nm 0 1 0 alloc-ctor 0 field! 1 set refused-so?  0 set shaped-so -> true true true true true true }T
:noname inits m-and-init 2dup imports-beyond dec dec dec ; constant beyond-once
T{ beyond-once leaked-by -> 0 }T
\ A whole comparison, over other imports and with a constant of each side alone, gives all back.
: d-one ( name-addr name-u -- cinfos ) prop d-of 1 set ;
s" d" d-one inits m-and-init s" e" d-one 1 md-of constant other-md constant own-i constant own-d
: compared-once ( -- ) own-d own-i other-md compare-data drop  compare-free ;
T{ ' compared-once leaked-by -> 0 }T
\ The same imports, listed otherwise: a remark, and Lean's all the same.
: relisted ( ours leans -- same? relisted? ) with-both imports-relisted? ;
: init-and-m ( -- imports ) s" Init" nm import-of s" M" nm import-of 2 set ;
T{ m-and-init init-and-m relisted  m-and-init m-and-init relisted  m-and-init inits relisted -> true true true false false false }T
T{ s" M" nm import-of dup inc dup 2 set 1 other-imports relisted -> true true }T
\ ---- What a part of a module shows of a constant, beside the constant (ADR 0024 R9).
: shows ( shown real -- flag ) shown-as? ;
: t-real ( -- cinfo ) A s" p" cst t-of ;
: t-ax ( type unsafe -- cinfo ) >r >r s" t" r> r> ax ci ;
T{ t-real dup shows  t-real t-real shows  t-real 0 shows -> true true false }T
\ An axiom in place of a proof or a body: of its type and safety.
T{ A 0 t-ax t-real shows  prop 0 t-ax t-real shows  A 1 t-ax t-real shows -> true false false }T
: d-as ( unsafe class -- flag ) >r >r s" d" type0 r> ax ci  r> d-class shows ;
T{ 0 1 d-as 1 1 d-as  0 0 d-as 1 0 d-as  0 2 d-as 1 2 d-as -> true false false true false true }T
T{ s" o" prop 0 ax ci s" o" prop A 0 opq ci shows  s" o" prop 0 ax ci s" o" prop A 1 opq ci shows
   -> true false }T
: u-ax ( list -- cinfo ) s" f" nm swap type0 cval 0 axiom-val 0 cinfo-new ;
T{ s" u" u-list u-ax s" u" u-list with-params shows  s" v" u-list u-ax s" u" u-list with-params shows
   -> true false }T
\ (The type one object, as in two parts of a module: the parameters are asked all the same.)
: one-type ( list1 list2 -- flag ) {: l1 l2 :}
  type0 {: t :}  s" f" nm l1 t cval 0 axiom-val 0 cinfo-new
  s" f" nm l2 t dup inc cval prop s" f" nm 0 box list-cons thm-val 2 cinfo-new shows ;
T{ s" u" u-list s" u" u-list one-type  s" v" u-list s" u" u-list one-type -> true false }T
\ Nothing else is hidden: another proof or body, a body for an axiom, an axiom for another.
T{ A s" q" cst t-of t-real shows  t-real A 0 t-ax shows -> false false }T
T{ s" d" prop d-of s" d" prop prop all d-of shows -> false }T
T{ A 0 t-ax A 0 t-ax shows  A 0 t-ax A 1 t-ax shows  A 1 t-ax A 0 t-ax shows -> true false false }T
T{ s" x" fv 0 t-ax s" x" fv s" p" cst t-of shows -> false }T   \ a type that cannot be walked

\ unlike-each: each constant that is not shown as what find gives, what that is, in order; a
\ misnamed one stops it.
variable told
: real-t ( x name -- x cinfo | x 0 )
  s" t" nm name-eq if t-real else 0 then ;
: told+ ( x name real|0 -- x ) nip 0<> 1 and 1+ told @ 10 * + told ! 1+ ;
: unlike ( c1 .. cn n -- x told ok? )
  cl-again 0 told !  >r r@ exprs >r 7 mk-empty-array r> 1 md-of ['] real-t ['] told+ unlike-each
  r> drop told @ cl-ok? ;
T{ A 0 t-ax 1 unlike -> 7 0 true }T
T{ prop 0 t-ax s" e" prop 0 ax ci A 0 t-ax 3 unlike -> 9 21 true }T
T{ cl-again 0 told !  7 3 box ' real-t ' told+ unlike-each cl-ok? told @ -> 7 false 0 }T
T{ cl-again 7  s" e" nm 1 set A 0 t-ax 1 set data-with ' real-t ' told+ unlike-each cl-ok? told @
   -> 7 false 0 }T

\ The other parts of the module file beside its private one: the comparison is not made when
\ they do not agree.
: with-outers ( public server real -- flag )   \ each one constant
  {: p s r :} cl-again  r 1 set mk-empty-array r 1 set 1 md-of {: own md :}
  mk-empty-array p 1 set 1 md-of mk-empty-array s 1 set 1 md-of md outers!
  own md md-imports md compare-data  s" M" nm md outers-like? and ;
' mp-find ' none-pass ' cl-at-once mp-start
T{ A 0 t-ax A 0 t-ax t-real with-outers -> true }T
T{ prop 0 t-ax A 0 t-ax t-real with-outers
   s" the exported and the private part of 't' (module M) differ; rebuild the module" why? -> false true }T
T{ A 0 t-ax prop 0 t-ax t-real with-outers s" of 't' (module M) differ" why? -> false true }T
T{ A 0 t-ax s" e" prop 0 ax ci t-real with-outers
   s" the private part of its module M lacks e; rebuild the module" why? -> false true }T
mp-free
\ The table of a private part's two others goes with them.
mk-empty-array A 0 t-ax 1 set 1 md-of constant lone-md
: outers-made ( -- ) lone-md dup dup outers!  mp-free ;
T{ ' outers-made leaked-by -> 0 }T
\ Everything is given back but what module-parts.fs keeps until mp-free.
T{ compare-free cp cp-own memo-live? cp cp-lean memo-live? cp @ -> false false 0 }T
cr .( bridge/compare: done) cr bye
