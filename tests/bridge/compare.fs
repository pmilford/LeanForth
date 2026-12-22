\ Unit tests of bridge/compare.fs (elab --compare): a file's constants beside a module's, each
\ way two of one name can compare and those only one side has, the unsafe and partial apart;
\ module data of another shape, a module file that is missing or no module file; the names
\ kept; a second comparison in the same context. module-parts.fs's mp-file and same-expr?.
include ../support/heap-watch.fs
include support.fs
require ../../src/bridge/compare.fs

lf-bridge-private order+
wordlist dup order+ set-current   \ the test's own names first
include module-double.fs

\ The declarations of a set, and the ways of the last comparison: equal, proof, different,
\ only here, only in Lean's; the names as one text.
: set ( c1 .. cn n -- cinfos ) exprs ;
: beside ( own lean -- flag ) mk-empty-array swap 1 md-of compare-data ;
: ways ( loose? -- n1 .. n5 ) {: l :} #cmp 0 do i l compared drop loop ;
: names ( how loose? -- c-addr u )
  compared nip s" " msg-new swap [: ( s name -- s' ) msg-name+ s"  " msg+ ;] array-each string-text ;
: named ( c-addr u how loose? -- flag ) names compare 0= ;
: d-of ( c-addr u value -- cinfo ) >r type0 r> 1 def ci ;
: t-of ( type value -- cinfo ) 2>r s" t" 2r> thm ci ;
: lone ( own lean -- n1 .. n5 same? ) {: o l :} o 1 set l 1 set beside drop false ways compared-same? ;

\ ---- One constant on each side.
T{ s" d" prop d-of s" d" prop d-of lone -> 1 0 0 0 0 true }T
T{ s" d" prop d-of s" d" prop prop all d-of lone -> 0 0 1 0 0 false }T     \ another value
T{ s" d" prop d-of s" d" type0 prop prop all 1 def ci lone -> 0 0 1 0 0 false }T
T{ s" d" prop A 1 def ci s" d" type0 A 1 def ci lone -> 0 0 1 0 0 false }T   \ another type
T{ s" d" prop d-of s" e" prop d-of lone -> 0 0 0 1 1 false }T
T{ s" d" cmp-here false named s" e " cmp-lean false named s" d " cmp-here false named -> false true true }T
\ Theorems: another proof of one statement, another statement.
T{ A s" p" cst t-of A s" q" cst t-of lone -> 0 1 0 0 0 false }T
T{ s" t " cmp-proof false named -> true }T
T{ A s" p" cst t-of prop s" p" cst t-of lone -> 0 0 1 0 0 false }T
\ Another kind: an axiom for a theorem, a definition for a theorem.
T{ A s" p" cst t-of s" t" A 0 ax ci lone -> 0 0 1 0 0 false }T
T{ s" t" A 0 ax ci s" t" A 0 ax ci lone -> 1 0 0 0 0 true }T
T{ A s" p" cst t-of s" t" A s" p" cst 1 def ci lone -> 0 0 1 0 0 false }T
\ Binder names are not compared.
: lam-y ( t b -- e ) >r >r s" y" nm r> r> 0 expr-mk-lambda ;
T{ s" d" prop 0 bv lam d-of s" d" prop 0 bv lam-y d-of lone -> 1 0 0 0 0 true }T
\ Universe parameters: other names, another number.
: with-params ( list -- cinfo )
  s" f" nm swap type0 cval prop 1 regular s" f" nm 0 box list-cons 1 defn-val 1 decl ci ;
: u-list ( c-addr u -- list ) nm 0 box list-cons ;
T{ s" u" u-list with-params s" u" u-list with-params lone -> 1 0 0 0 0 true }T
T{ s" u" u-list with-params s" v" u-list with-params lone -> 0 0 1 0 0 false }T
T{ s" u" u-list with-params 0 box with-params lone -> 0 0 1 0 0 false }T
\ An expression that cannot be walked is never found equal, even to itself.
T{ s" d" s" x" fv d-of dup lone -> 0 0 1 0 0 false }T
T{ s" x" fv dup same-expr? prop prop same-expr? prop type0 same-expr? -> false true false }T

\ ---- Unsafe and partial ones, apart; unlike in class: with those that prove something.
: d-class ( class -- cinfo ) >r s" d" type0 prop r> def ci ;
: classes ( class1 class2 -- same? ) d-class swap d-class 1 set swap 1 set beside drop compared-same? ;
T{ 0 0 classes false ways true ways -> true 0 0 0 0 0 1 0 0 0 0 }T
T{ 2 2 classes false ways true ways -> true 0 0 0 0 0 1 0 0 0 0 }T
T{ 0 2 classes false ways true ways -> false 0 0 0 0 0 0 0 1 0 0 }T
T{ 1 0 classes false ways true ways -> false 0 0 1 0 0 0 0 0 0 0 }T
T{ 2 1 classes false ways true ways -> false 0 0 1 0 0 0 0 0 0 0 }T
\ Only an unsafe one is missing: still not the same.
T{ 0 set 0 d-class 1 set beside true ways compared-same? -> true 0 0 0 0 1 false }T

\ ---- Two sets: the counts, the first names in order, no more than names-most of them.
: many ( n -- cinfos )
  mk-empty-array swap 0 ?do s" m" nm i nm# {: n :}
    n none type0 cval prop 1 regular n 0 box list-cons 1 defn-val 1 decl ci array-push loop ;
T{ 7 many 0 set beside false ways compared-same? -> true 0 0 0 7 0 false }T
T{ s" m.0 m.1 m.2 m.3 m.4 " cmp-here false named -> true }T
T{ 7 many 9 many beside false ways s" m.7 m.8 " cmp-lean false named -> true 7 0 0 0 2 true }T
T{ 0 set 0 set beside false ways compared-same? -> true 0 0 0 0 0 true }T
T{ 5 many 5 many beside compared-same? -> true true }T   \ nothing is left of the one before

\ ---- A module's data of another shape; a file. (A closure begun, as a session begins one:
\ cl-again then forgets a refusal.)
' mp-find ' none-pass ' cl-at-once cl-start
: why? ( c-addr u -- flag ) compare-why dup if string-text 2swap search nip nip else nip nip then ;
T{ 0 set 0 box compare-data s" malformed module data" why? -> false true }T
T{ cl-again 0 set  s" t" A A thm decl-val 9 ctor-1 1 set beside s" malformed constant" why? -> false true }T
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
