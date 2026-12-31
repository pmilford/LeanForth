\ Unit tests of bridge/staged.fs: declarations as export records. Two constants are compared
\ both ways, as Lean's objects (bridge/compare.fs) and by numbers in the stage, and the two
\ answers must be one; what a declaration names and declares; a stage used again and again,
\ emptied by a refusal and by a THROW.
include ../support/heap-watch.fs
include support.fs
require ../../src/bridge/staged.fs

lf-bridge-private order+
wordlist dup order+ set-current   \ the test's own names first
include module-double.fs

: set ( c1 .. cn n -- cinfos ) exprs ;
\ A constant put into the stage, and its number there. (A constructor or a recursor is read
\ only in a block with a type: I.)
s" I" nm none type0 cval-new 0 0 none none 0 false false ind-new info-induct cinfo-new constant I-info
: member? ( cinfo -- flag ) cinfo-kind info-ctor info-rec 1+ within ;
: as-set ( cinfo -- cinfos ) dup member? if I-info ref swap 2 else 1 then set ;
: put ( cinfo -- d outcome ) staged# swap as-set staged-cinfos ;
: put' ( cinfo -- d ) put ok? 0= abort" refused" drop staged# 1- ;
\ Two constants beside each other: compare.fs's answer, and whether the stage's is the same.
: both ( c1 c2 -- how same? )
  2dup how {: c1 c2 h :} staged-new c1 put' c2 put' staged-how  h swap h = ;
: d-of ( c-addr u value -- cinfo ) >r type0 r> 1 def ci ;
: t-of ( type value -- cinfo ) 2>r s" t" 2r> thm ci ;

true cp cp-init !   \ the constants are of a module that imports Init
T{ s" d" prop d-of s" d" prop d-of both -> cmp-equal true }T
T{ s" d" prop d-of s" d" prop prop all d-of both -> cmp-different true }T
T{ s" d" prop A 1 def ci s" d" type0 A 1 def ci both -> cmp-different true }T
T{ A s" p" cst t-of A s" q" cst t-of both -> cmp-proof true }T
T{ A s" p" cst t-of prop s" p" cst t-of both -> cmp-different true }T
T{ A s" p" cst t-of s" t" A 0 ax ci both -> cmp-different true }T
T{ s" t" A 0 ax ci s" t" A 0 ax ci both s" t" A 0 ax ci s" t" A 1 ax ci both
   -> cmp-equal true cmp-different true }T
T{ A s" p" cst t-of s" t" A s" p" cst 1 def ci both -> cmp-different true }T
\ Binders: another name, another kind; nested, under a let, in the type and in the proof.
: lam-y ( t b -- e ) >r >r s" y" nm r> r> 0 expr-mk-lambda ;
: arrow ( kind -- e ) >r s" x" nm prop prop r> expr-mk-forall ;
: c-of ( kind -- cinfo ) >r s" d" r> arrow A 1 def ci ;
: let-of ( e -- e' ) >r s" x" nm prop A r> 0 expr-mk-let ;
T{ s" d" prop 0 bv lam d-of s" d" prop 0 bv lam-y d-of both -> cmp-near true }T
T{ 0 c-of 1 c-of both 2 c-of 3 c-of both -> cmp-near true cmp-near true }T
T{ s" d" prop 0 bv lam let-of d-of s" d" prop 0 bv lam-y let-of d-of both -> cmp-near true }T
T{ s" d" prop 0 bv lam let-of d-of s" d" prop 1 bv lam-y let-of d-of both -> cmp-different true }T
T{ s" d" prop 0 bv lam d-of s" d" prop 0 bv all d-of both -> cmp-different true }T
T{ s" d" prop 0 bv lam d-of s" d" A 0 bv lam-y d-of both -> cmp-different true }T
T{ s" d" prop 0 bv lam d-of s" d" prop 1 bv lam-y d-of both -> cmp-different true }T
T{ 0 arrow s" p" cst t-of 1 arrow s" p" cst t-of both -> cmp-near true }T
T{ 0 arrow s" p" cst t-of 1 arrow s" q" cst t-of both -> cmp-different true }T
T{ s" d" 3 nat-lit d-of s" d" 4 nat-lit d-of both -> cmp-different true }T
: proj ( c-addr u i -- e ) box >r nm r> prop 0 bv lam expr-mk-proj ;
: proj-y ( c-addr u i -- e ) box >r nm r> prop 0 bv lam-y expr-mk-proj ;
T{ s" d" s" S" 0 proj d-of s" d" s" S" 0 proj-y d-of both -> cmp-near true }T
T{ s" d" s" S" 0 proj d-of s" d" s" S" 1 proj-y d-of both -> cmp-different true }T
T{ s" d" s" S" 0 proj d-of s" d" s" R" 0 proj-y d-of both -> cmp-different true }T
\ Names that Lean makes up, with other numbers in them; one kind asked, and then a near pair.
: made ( K N -- name ) >r s" x" nm s" _@" nm. r> nm# s" _hygCtx" nm. s" _hyg" nm. swap nm# ;
: lam-n ( name kind -- e ) >r prop 0 bv r> expr-mk-lambda ;
: under ( e -- cinfo ) >r s" d" r> d-of ;
T{ 1 2 made 0 lam-n under 3 4 made 0 lam-n under both -> cmp-renumbered true }T
T{ 1 2 made 0 lam-n under 3 4 made 1 lam-n under both -> cmp-near true }T
T{ 1 2 made 0 lam-n under s" y" nm 0 lam-n under both -> cmp-near true }T
T{ 1 2 made 0 lam-n let-of under 3 4 made 0 lam-n let-of under both -> cmp-renumbered true }T
T{ 1 2 made prop A 0 bv 0 expr-mk-let under 3 4 made prop A 0 bv 0 expr-mk-let under both
   1 2 made prop A 0 bv 0 expr-mk-let under s" y" nm prop A 0 bv 0 expr-mk-let under both
   -> cmp-renumbered true cmp-near true }T
\ A made-up number in a name that Lean's helper of a sign holds as data (quoted.fs):
\ a class of its own both ways, and a difference in any other constant.
include quoted-names.fs
T{ 1 2 q around in-sign 1 3 q around in-sign both  1 2 q in-sign 4 2 q in-sign both -> cmp-quoted true cmp-quoted true }T
T{ 1 2 made 0 lam-n 1 2 q app in-sign 3 4 made 0 lam-n 1 3 q app in-sign both -> cmp-quoted true }T
T{ 1 2 made 0 lam-n 1 2 q app in-sign 3 4 made 1 lam-n 1 3 q app in-sign both -> cmp-different true }T
T{ 1 2 q around in-sign 1 2 q around in-sign both  prop 1 2 q t-of prop 1 3 q t-of both -> cmp-equal true cmp-proof true }T
T{ 1 2 q s" p" cst t-of 1 3 q s" p" cst t-of both -> cmp-different true }T
: no-sign-both ( i -- how same? ) no-signs-with both ;
T{ 0 no-sign-both 1 no-sign-both 2 no-sign-both 3 no-sign-both
   -> cmp-different true cmp-different true cmp-different true cmp-different true }T
T{ 4 no-sign-both 5 no-sign-both -> cmp-different true cmp-proof true }T
T{ 1 2 q in-open-sign 1 3 q in-open-sign both  1 2 q in-scoped-sign 1 3 q in-scoped-sign both
   -> cmp-quoted true cmp-quoted true }T
T{ s" d" A 1 2 q 1 def ci s" d" type0 1 3 q 1 def ci both -> cmp-different true }T
\ (A pair alike with such names is none without: asked twice, and the other way round.)
T{ staged-new 1 2 q around in-sign put' 1 3 q around in-sign put' 2dup staged-how -rot 2dup staged-how -rot near?
   -> cmp-quoted cmp-quoted false }T
\ Each other difference stays one: a name that is not made up, no name, one literal of the two,
\ behind a made-up name, another variable or module, a second difference, another node in a name.
: unlike-both ( e1 e2 -- how same? ) in-sign swap in-sign both ;
T{ q0 s" x" q. 2 q# q0 s" x" q. 3 q# unlike-both  2 2 num-of 3 3 num-of unlike-both -> cmp-different true cmp-different true }T
T{ q0 s" _hyg" q. 2 2 num-of q-with q0 s" _hyg" q. 2 3 num-of q-with unlike-both -> cmp-different true }T
T{ q0 s" _hyg" q. 2 nat-lit q-with q0 s" _hyg" q. 3 nat-lit q-with unlike-both -> cmp-different true }T
T{ 1 2 q s" y" q. 5 q# 1 2 q s" y" q. 6 q# unlike-both  1 2 q 5 5 num-of app 1 2 q 6 6 num-of app unlike-both
   -> cmp-different true cmp-different true }T
T{ 1 2 q 1 3 s" M" s" s" q-made unlike-both  1 2 q 1 3 s" L" s" r" q-made unlike-both -> cmp-different true cmp-different true }T
T{ s" f" cst 1 2 q app s" g" cst 1 3 q app unlike-both  s" g" cst q0 app 1 q# s" g" cst q0 app 2 q# unlike-both
   -> cmp-different true cmp-different true }T
T{ prop s" _hyg" q. 1 q# prop s" _hyg" q. 2 q# unlike-both  q0 s" _hyg" q. prop q-with q0 s" _hyg" q. type0 q-with unlike-both
   -> cmp-different true cmp-different true }T
\ A name of more parts than are read is none; Lean's objects have no such limit.
: long-q ( n K -- e ) >r q0 swap 0 ?do s" a" q. loop s" _hyg" q. r> q# ;
T{ 9 1 long-q 9 2 long-q unlike-both  110 1 long-q 110 2 long-q unlike-both -> cmp-quoted true cmp-quoted false }T   \ (both tells how the objects compare)
\ The place of a panic (placed.fs), and every other difference beside it.
include panic-terms.fs
: placed-both ( e1 e2 -- how same? ) under swap under both ;
T{ 1 2 panic-at 3 4 panic-at placed-both  1 2 bare-panic 1 4 bare-panic placed-both -> cmp-placed true cmp-placed true }T
T{ 1 nat-lit 2 nat-lit panic-of 3 3 num-of 2 nat-lit panic-of placed-both  1 2 panic-at 1 2 panic-at placed-both
   -> cmp-placed true cmp-equal true }T
T{ 1 2 panic-at s" p" cst t-of 1 3 panic-at s" p" cst t-of both -> cmp-placed true }T
T{ 1 2 other-text 1 3 panic-at placed-both  1 2 panic-at 1 3 s" e" panic-in placed-both -> cmp-different true cmp-different true }T
T{ 1 2 panic-at 1 3 bare-panic placed-both  1 2 own-panic 1 3 own-panic placed-both -> cmp-different true cmp-different true }T
T{ 1 2 panic-at 5 5 num-of app 1 3 panic-at 6 6 num-of app placed-both  5 5 num-of around 6 6 num-of around placed-both
   -> cmp-different true cmp-different true }T
T{ s" n" cst 2 nat-lit panic-of s" m" cst 2 nat-lit panic-of placed-both
   1 nat-lit s" n" cst panic-of 1 nat-lit 2 nat-lit panic-of placed-both -> cmp-different true cmp-different true }T
T{ 2 2 num-of 1 nat-lit panic-of 2 3 num-of 1 nat-lit panic-of placed-both -> cmp-different true }T
T{ s" d" A 1 2 panic-at 1 def ci s" d" type0 1 3 panic-at 1 def ci both -> cmp-different true }T
T{ 1 2 panic-at A app 1 3 panic-at A app placed-both  1 2 panic-at A app 1 3 panic-at prop app placed-both
   -> cmp-placed true cmp-different true }T
T{ false cp cp-init !  1 2 panic-at 1 3 panic-at placed-both  1 2 q in-sign 1 3 q in-sign both  true cp cp-init !
   -> cmp-different true cmp-different true }T
T{ 5 6 made 0 lam-n 1 2 panic-at app under 7 8 made 0 lam-n 1 3 panic-at app under both -> cmp-placed true }T
\ (A pair found alike without its names, then asked with them: not one.)
T{ staged-new 1 2 made 0 lam-n let-of under put' s" y" nm 0 lam-n let-of under put'
   2dup staged-how -rot staged-how -> cmp-near cmp-near }T
: two-lam ( n1 n2 -- cinfo ) >r 0 lam-n r> 0 lam-n app under ;
T{ 1 2 made s" y" nm two-lam 3 4 made s" z" nm two-lam both -> cmp-near true }T
\ A pair of large equal parts is walked once: 2^60 paths.
: tower ( e n -- e' ) 0 ?do dup dup inc app loop ;
T{ s" d" prop 0 bv lam 60 tower d-of s" d" prop 0 bv lam-y 60 tower d-of
   staged-new put' swap put' swap staged-how sd sd-pairs duo-count -> cmp-near 61 }T
\ The stage emptied, its numbers begin again: no pair of the one before is known.
T{ staged-new sd sd-pairs duo-count -> 0 }T
\ Hints, and universe parameters.
: hinted ( hints -- cinfo )
  >r s" d" nm none type0 cval-new prop r> s" d" nm 0 box list-cons 1 defn-new kind-defn cinfo-new ;
: hints2 ( hints1 hints2 -- how same? ) swap hinted swap hinted both ;
T{ 0 box 1 box hints2 1 box 1 box hints2 -> cmp-near true cmp-equal true }T
T{ 1 regular 2 regular hints2 2 regular 2 regular hints2 -> cmp-near true cmp-equal true }T
: with-params ( list -- cinfo )
  s" f" nm swap type0 cval prop 1 regular s" f" nm 0 box list-cons 1 defn-val 1 decl ci ;
: u-list ( c-addr u -- list ) nm 0 box list-cons ;
T{ s" u" u-list with-params s" v" u-list with-params both -> cmp-different true }T
T{ s" u" u-list with-params 0 box with-params both -> cmp-different true }T
\ Metadata is not in the lines: the one difference the stage does not see.
: noted ( e -- e' ) 0 box swap expr-mk-mdata ;
T{ s" d" prop d-of s" d" prop noted d-of both -> cmp-different false }T
T{ staged-new s" d" prop d-of put' s" d" prop noted d-of put' staged-how -> cmp-equal }T

\ Every field of the other kinds, as tests/bridge/compare.fs has them: alike, then each other.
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
: other-but ( xt k -- how same? ) {: xt k :}
  -1 other ! xt execute  k other ! xt execute  -1 other !  both ;
: all-seen ( xt n -- flag ) {: xt n :}
  xt -1 other-but swap cmp-equal = and
  n 0 ?do xt i other-but swap cmp-different = and and loop ;
T{ ' ind1 7 all-seen ' ctor1 4 all-seen ' rec1 9 all-seen ' opaque1 2 all-seen -> true true true true }T
\ A rule's expression but for a binder's name; one rule and none.
: rec-with ( rules -- cinfo ) >r head none 1 1 1 1 r> false recv-new info-rec cinfo-new ;
: rule-of ( rhs -- rules ) >r s" i" nm 1 box r> 0 ctor-3 0 box list-cons ;
T{ prop 0 bv lam rule-of rec-with prop 0 bv lam-y rule-of rec-with both -> cmp-near true }T
T{ prop 0 bv lam rule-of rec-with none rec-with both -> cmp-different true }T

\ The two theorems of ADR 0024 R7: one statement, binders aside; another "all" list or class.
: twins ( c1 c2 -- flag same? )
  2dup same-theorem? {: c1 c2 f :} staged-new c1 put' c2 put' staged-theorem?  f swap f = ;
T{ A s" p" cst t-of A s" q" cst t-of twins 0 arrow A t-of 1 arrow A t-of twins
   -> true true true true }T
T{ A s" p" cst t-of prop s" p" cst t-of twins -> false true }T
: all-with ( list -- cinfo ) >r s" t" nm none A cval A r> thm-val 2 decl ci ;
T{ s" t" one all-with s" t" one all-with twins s" t" one all-with s" u" one all-with twins
   -> true true false true }T
T{ s" d" prop d-of s" d" prop d-of twins -> false true }T

\ ---- What is held: kinds, names, classes, lines, a block and its members.
staged-new  s" M" nm s" x" nm. 7 nm# constant long-name
: named-def ( name value class -- cinfo )
  {: n v c :} n ref none type0 cval v 1 regular n 0 box list-cons c defn-val 1 decl ci ;
T{ long-name prop 1 named-def put drop 0 staged-name long-name name-eq -> 0 1 }T
T{ 0 staged-kind s" t" A A thm ci put' staged-kind s" o" prop A 0 opq ci put' staged-kind
   s" b" A 0 ax ci put' staged-kind -> kind-defn kind-thm kind-opaque kind-axiom }T
T{ ind1 put' staged-kind ctor1 put' staged-kind rec1 put' staged-kind
   -> info-induct info-ctor info-rec }T
T{ staged# staged-lines 4 staged-block? 5 staged-block? -> 12 7 true false }T
T{ staged-new s" d" type0 prop 0 def ci put' staged-safe? s" e" type0 prop 2 def ci put' staged-safe?
   s" f" type0 prop 1 def ci put' staged-safe? s" a" A 1 ax ci put' staged-safe?
   -> false false true false }T
\ The constants named, each once: in the type, the value, a rule, at any depth and level.
: uses ( -- c-addr u )
  s" " msg-new [: ( s name -- s' ) msg-name+ s"  " msg+ ;] staged-uses string-text ;
T{ staged-new uses nip -> 0 }T
T{ s" d" A s" p" cst s" p" cst app s" q.r" dotted none expr-mk-const app 1 def ci put' uses
   s" A p q.r " compare -> 0 0 }T
T{ staged-new s" d" type0 s" c" zero cst-u s" c" zero succ cst-u app 1 def ci put' uses s" c " compare
   -> 0 0 }T
T{ staged-new s" k" cst rule-of rec-with put' uses s" k " compare -> 2 0 }T
\ An axiom that stands for a refused theorem.
: sorry-of ( name -- e ) s" sorryAx" cst prop app s" Bool" nm rot nm. none expr-mk-const app ;
: sorry? ( type -- flag ) >r staged-new s" a" r> 0 ax ci put' staged-sorry? ;
: true' ( -- c-addr u ) s" true" ;
: sorry-with ( c-addr u -- e ) 2>r s" sorryAx" cst prop app s" Bool" nm 2r> nm. none expr-mk-const app ;
T{ s" true" sorry-with sorry? s" false" sorry-with sorry? A sorry? prop sorry?
   -> true false false false }T
T{ s" sorryAy" cst prop app s" Bool" nm s" true" nm. none expr-mk-const app sorry?
   s" x" nm s" sorryAx" nm. none expr-mk-const prop app s" Bool" nm s" true" nm. none expr-mk-const app
   sorry? s" sorryAx" cst prop app prop app sorry? -> false false false }T
T{ prop prop app prop app sorry? -> false }T   \ (its head is no constant)

\ ---- A refusal or a THROW empties the stage, which goes on; the lines come from anywhere.
staged-new  s" d" prop d-of put 2drop
T{ s" x" s" x" fv d-of put staged# -> 1 outcome-unsupported 0 }T
T{ s" d" prop d-of put -> 0 outcome-ok }T
: no-line ( -- outcome ) s" not a line" pad swap 2dup 2>r move 2r> staged-line ;
: thrown ( -- ) -77 throw ;
: no-room ( -- outcome ) outcome-full ;
T{ ' no-line staged-put staged# -> outcome-invalid 0 }T
T{ s" d" prop d-of put 2drop ' thrown ' staged-put catch nip staged# -> -77 0 }T
T{ ' no-room staged-put staged# -> outcome-full 0 }T
\ A field that only one of two has: not alike.
1 32 lshift 1- constant nowhere   \ no number of an expression
T{ staged-new s" d" prop d-of put' held-stage staged-value@ nowhere field-alike? nowhere nowhere field-alike? -> false true }T
\ Each allocation refused in turn, of one put after another: full, never a wrong answer.
: big ( -- e ) prop 0 bv lam 60 0 do s" x" cst app loop ;
s" d" big d-of constant d1   s" d" big d-of constant d2
: put-both ( -- n )   \ 1: both alike; 2: no room
  staged-free staged-new  d1 ref put nip d2 ref put nip or if 2 exit then
  0 1 staged-how cmp-equal = 1 and ;
: right? ( n -- flag ) 0<> ;
T{ ' put-both ' right? rt-internal-panic heap-throw-sweep nip -> 0 }T
\ Many in turn: numbers of one are not another's, and all is let go.
: many-in-turn ( -- flag ) true 200 0 do
    staged-new i 0 arrow swap 2 mod if A else prop then t-of dup inc dup put' swap put' staged-how
    cmp-equal = and loop ;
T{ many-in-turn staged# -> true 2 }T
T{ staged-free staged# staged-free staged# staged-new staged# -> 0 0 0 }T
staged-free
cr .( bridge/staged: done) cr bye
