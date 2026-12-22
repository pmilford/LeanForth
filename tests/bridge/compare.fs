\ Unit tests of bridge/compare.fs (elab --compare): a file's constants beside a module's, each
\ way two of one name can compare and those only one side has, the unsafe and partial apart;
\ module data of another shape, a module file that is missing or no module file; the names
\ kept; a second comparison in the same context. module-parts.fs's mp-file, md-each and same-by?.
include ../support/heap-watch.fs
include support.fs
require ../../src/bridge/compare.fs

lf-bridge-private order+
wordlist dup order+ set-current   \ the test's own names first
include module-double.fs

\ The declarations of a set, and the ways of the last comparison: equal, near, proof, different,
\ only here, only in Lean's; the names as one text.
: set ( c1 .. cn n -- cinfos ) exprs ;
: beside ( own lean -- flag ) mk-empty-array swap 1 md-of compare-data ;
: ways ( loose? -- n1 .. n6 ) {: l :} #cmp 0 do i l compared drop loop ;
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
T{ 0 set 0 box compare-data s" malformed module data" why? -> false true }T
T{ cl-again 0 set  s" t" A A thm decl-val 9 ctor-1 1 set beside s" is malformed" why? -> false true }T
\ A constant whose name is no Name or not the one the file gives; two of one name; names
\ and constants that differ in number.
: data-with ( names consts -- md )
  mk-empty-array -rot mk-empty-array mk-empty-array 0 5 1 ctor-n 1 swap 5 cells u8-field! ;
: beside-named ( names consts -- flag ) cl-again data-with 0 set swap compare-data ;
: d1 ( -- cinfo ) s" d" prop d-of ;
T{ 3 box 1 set d1 1 set beside-named s" the constant" why? -> false true }T
T{ s" e" nm 1 set d1 1 set beside-named s" 'e' is malformed" why? -> false true }T
T{ 0 set d1 1 set beside-named s" differ in number" why? -> false true }T
T{ s" d" nm s" d" nm 2 set d1 d1 2 set beside-named s" two constants 'd'" why? -> false true }T
T{ s" d" nm 1 set d1 1 set beside-named -> true }T
: file ( c-addr u -- flag ) msg-new >r 0 set s" M" nm r> compare-with ;
T{ s" tests/bridge/fixtures/none.olean" file s" does not exist" why? -> false true }T
: plain ( -- c-addr u ) s" tests/bridge/fixtures/PlainModule.olean" ;
T{ plain file cmp-lean false compared drop 0> compared-same? -> true true false }T
\ Its own constants beside themselves.
: own-of ( c-addr u -- cinfos ) msg-new s" M" nm swap mp-file md-constants ;
T{ plain own-of plain msg-new s" M" nm swap compare-with compared-same?
   cmp-equal false compared drop 0> -> true true true }T
\ Everything is given back but what module-parts.fs keeps until mp-free.
T{ compare-free cp cp-own memo-live? cp cp-lean memo-live? cp @ -> false false 0 }T
cr .( bridge/compare: done) cr bye
