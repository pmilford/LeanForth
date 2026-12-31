\ Unit tests of the second check that goes on in the library's session (ADR 0025, stage B):
\ bridge/library-plan.fs, taken.fs and units-check.fs together. The first part is
\ recheck.fs's tests whole, each file checked over a library checked before.
: by-hand-over ( -- ) ;
: by-library ( -- ) ;
include recheck-cases.fs
cr runs @ . .( files, ) stood @ . .( stood, ) went-on @ . .( went on in the session)
T{ stood @ 20 > went-on @ 20 > -> true true }T

\ ---- What a slot of the library may stand for in one file, when other files of the run
\ import other constants of the same names. The world is P: A an axiom, hidA : A an axiom,
\ hidT : A := hidA; the file's t : A := hidT. X is a module that the file does not import,
\ and what X's importers need was checked first.
: over-Base ( mod -- imports ) import-of 1 exprs  s" Base" nm import-of array-push ;
: X-known ( cinfos -- ) mk-empty-array swap 0 md-of  s" X" nm swap mp-known ;
: X-planned ( -- ) s" X" nm over-Base planned ;
: P-planned ( -- ) s" P" nm over-Base planned ;
: run-of ( modules-xt plans-xt -- ) is more-plans is more-modules ;
: t-world ( -- ) real-hidT as-hidT  s" t" by-hidT adds ;
: good-file ( -- outcome code ) t-world ends s" t" verdict ;
: owner-of ( c-addr u -- cinfo | 0 ) nm ks-library-of ;
: in-module# ( c-addr u number -- cinfo | 0 ) >r nm r> mp-find-in 0= if 0 then ;
: P's? ( c-addr u -- flag ) 2dup owner-of -rot 0 in-module# = ;
: all-P's? ( -- flag ) s" A" P's? s" hidA" P's? s" hidT" P's? and and ;
: taken# ( -- n ) ks-before# kss-base# - ;
\ Whether the library's way gave the answer of the last file, without falling back.
variable stood-before
: stood? ( -- flag ) stood @ stood-before @ <>  stood @ stood-before ! ;
: file ( -- outcome code flag n ) stood? drop good-file stood? taken# ;

\ With nothing else in the run: all three are taken.
T{ file all-P's? -> outcome-ok 0 true 3 true }T
\ X has another A, and a hidA over it: none of X's is used.
: X-other-A ( -- )
  s" True'" prop 0 ax ci  s" A" prop s" True'" cst 1 def ci  s" hidA" A 0 ax ci  3 exprs X-known ;
' X-other-A ' X-planned run-of
T{ file all-P's? s" t" axioms# -> outcome-ok 0 true 0 true 2 }T
\ X has P's very A, and a hidA of its own: A is taken, hidA is not.
: X-shares-A ( -- ) a-info counted  s" hidA" A 0 ax ci  2 exprs X-known ;
' X-shares-A ' X-planned run-of
T{ file all-P's? -> outcome-ok 0 true 1 true }T
\ X has a theorem of hidT's name and statement that rests on another axiom, cheat: the file
\ has P's, and P's axioms. (hidA, which X does not have, is taken.)
variable X's-hidT
: cheating ( -- cinfo1 cinfo2 ) s" cheat" A 0 ax ci  s" hidT" A s" cheat" cst thm ci dup X's-hidT ! ;
: X-other-T ( -- ) a-info counted cheating 3 exprs X-known ;
' X-other-T ' X-planned run-of
T{ file all-P's? s" t" axioms# s" cheat" owner-of -> outcome-ok 0 true 2 true 2 0 }T
\ X's hidT is another object and the very same theorem, its proof too, over P's own A and
\ hidA (as when X and P import both): it is taken, with all it rests on.
hidA constant P's-hidA   variable same-T
: X-same-T ( cinfo -- )   \ X has A, that hidA, and hidT over it
  s" hidT" A s" hidA" cst thm ci dup same-T !  a-info counted -rot 3 exprs X-known ;
: P-over ( hidT -- )
  >r world{ P main-P a-info ref P's-hidA ref r> 3 md-part module+  s" t" by-hidT adds ;
: same-file ( -- outcome code flag n )
  stood? drop  real-hidT P-over ends s" t" verdict stood? taken# ;
: X-same ( -- ) P's-hidA counted X-same-T ;
' X-same ' X-planned run-of
T{ same-file s" hidT" owner-of same-T @ = s" t" axioms# -> outcome-ok 0 true 3 true 2 }T
\ Not when what it rests on is another constant there, though an equal axiom: only A is taken.
: X-differs-below ( -- ) s" hidA" A 0 ax ci X-same-T ;
' X-differs-below ' X-planned run-of
T{ same-file s" hidT" owner-of same-T @ = -> outcome-ok 0 true 1 false }T
\ The file has a theorem hidT of its own, which rests on the import's by way of w: the
\ import's is hidden from it, though its slot is X's object. Refused, as without a library.
: w ( -- cinfo ) s" w" A s" hidT" cst thm ci ;
: loop-file ( -- outcome code )
  world{ P a-info ref P's-hidA ref s" w" A 0 ax ci 3 md-part
  a-info ref P's-hidA ref real-hidT w 4 md-part module+
  s" hidT" A s" w" cst thm adds  ends s" hidT" verdict ;
' noop ' noop run-of
T{ loop-file -> outcome-ok 1 }T
' X-same ' X-planned run-of
T{ loop-file -> outcome-ok 1 }T
\ A file that imports P and Q, which has that theorem. P's was checked first. The one that
\ Lean's environment has, the later, is the one checked, as without a library: P's is taken,
\ or Q's is checked anew (a slot taken for its name alone would give the file P's axioms).
: Q-cheating+ ( -- ) Q seen-hidT 1 md-part  cheating 2 md-part module+ ;
: P-or-Q ( -- outcome code flag cinfo )
  s" t" by-hidT adds  stood? drop ends s" t" verdict stood? s" hidT" owner-of ;
: same-alone? ( -- flag ) s" hidT" owner-of alone drop s" hidT" owner-of = ;
' noop ' P-planned run-of
T{ world{ Q-cheating+ P-hidT+ P-or-Q s" hidT" 1 in-module# = taken# same-alone?
   -> outcome-ok 0 true true 3 true }T
T{ world{ P-hidT+ Q-cheating+ P-or-Q X's-hidT @ = taken# same-alone?   \ (A and cheat)
   -> outcome-ok 0 true true 2 true }T

\ ---- Proofs that an earlier run checked (kept.fs), in a file's own check. okT, of P, is
\ right; the file has t := okT. As of that run okT has a row, and is given by its statement.
/sums context-record: no-sums   \ of no file: these modules have none
: rows-kept ( -- )
  no-sums sums-free no-sums sums-begin drop  no-sums sums-end drop
  no-sums kept-keys drop  7 kept-day!  P-planned rows-checked rows-taken  ks-close  kept-on ;
: PP ( -- e ) prop 0 bv 1 bv all all ;
: okT ( -- cinfo ) s" okT" PP prop 0 bv 0 bv lam lam thm ci ;
: okT-in ( mod -- ) okT {: c :} c ref 1 md-part  c 1 md-part module+ ;
: by-okT ( c-addr u -- decl ) PP s" okT" cst thm ;
: stated? ( c-addr u -- flag ) nm false [: ( name x d -- name x' )
    dup ks-stated? 0= if drop exit then
    slot-lean-name dup 3 pick name-eq 0<> swap dec or ;] ks-slots-each nip ;
: why-not? ( c-addr u -- flag ) kept-why compare 0= ;
: kept-file ( -- outcome code stated? on? )
  stood? drop  s" t" by-okT adds  ends s" t" verdict  s" okT" stated? kept-on? ;
' noop ' rows-kept run-of
T{ world{ P okT-in  kept-file stood? s" " why-not? -> outcome-ok 0 true true true true }T
\ A file that names an unsafe import too, in a run with a theorem of two proofs: okT's proof
\ is used, and that import is no kept proof, though it has a theorem's type: it is checked,
\ and what rests on it is relaxed.
: okU ( e -- cinfo ) s" okU" rot PP swap thm ci ;
: okU-other ( -- cinfo ) prop 0 bv 1 bv 0 bv lam 0 bv app lam lam okU ;
: wild-in ( -- )   \ P: okT, okU, and wild : PP := wild, unsafe; Q: the other okU
  okT  prop 0 bv 0 bv lam lam okU  s" wild" PP s" wild" cst 0 def ci {: c u w :}
  world{ P c ref u ref w ref 3 md-part  c u w 3 md-part module+
  okU-other {: o :}  Q o ref 1 md-part  o 1 md-part module+ ;
T{ wild-in  s" u" PP s" wild" cst 0 def adds  kept-file s" " why-not?  kept-doubles?
   s" wild" stated?  s" u" class
   -> outcome-ok 0 true true true false false lf-safety-unsafe }T
\ Not in a file that has a theorem of a hidden import's name, nor when two imports have two
\ constants of one name: then every proof is checked. (Nor when its code changed one: units.fs.)
T{ world{ P okT-in  s" okT2" by-okT adds  kept-file s" " why-not? -> outcome-ok 0 true true true }T
: own-name ( -- )   \ hid is P's, which the file does not see, and the file's own
  okT {: c :} world{ P c ref 1 md-part  c s" hid" by-okT ci 2 md-part module+
  s" hid" by-okT adds ;
T{ own-name  kept-file s" it declares a name that a module it reaches has too" why-not?
   -> outcome-ok 0 false false true }T
: two-hids ( -- )   \ P's hid is a theorem, Q's an axiom: each hidden
  okT {: c :} world{  P c ref 1 md-part  c s" hid" by-okT ci 2 md-part module+
  Q 0 md-part  s" hid" A 0 ax ci 1 md-part module+ ;
T{ two-hids  kept-file s" its imports have two constants of one name" why-not?
   -> outcome-ok 0 false false true }T
\ Nor when it uses a theorem of two proofs, of which one is not accepted: that is the one the
\ view finds here, so the file is refused, as it is without any row.
: unlike-okTs ( -- )
  okT {: c :} world{  P c ref 1 md-part  c 1 md-part module+
  s" okT" PP prop thm ci {: c' :}  Q c' ref 1 md-part  c' 1 md-part module+ ;
T{ unlike-okTs  kept-file s" a theorem that it uses has two proofs, and one was not accepted" why-not?
   -> outcome-ok 1 false false true }T

\ ---- A lying process: the file imports P, and its text says that its hidT was X's, an equal
\ theorem that the run has but the file does not import. Refused, as without a library.
/slab context-record: lie
: lie+ ( c-addr u -- ) lie slab-append throw ;
: +address ( x -- c-addr u ) s"  " msg-new swap msg-u+ s\" \n" msg+ string-text ;
\ The text with its first `from` replaced by `to`.
: replaced ( c-addr u from-addr from-u to-addr to-u -- c-addr' u' )
  {: a u f fu t tu :}  lie slab-free 1 1 28 lshift lie slab-init throw
  a u f fu search 0= abort" not in the text" {: r ru :}
  a u ru - lie+ t tu lie+ r fu + ru fu - lie+  lie slab-data copied ;
: hidT-lied ( c-addr u -- c-addr' u' )
  s" hidT" nm env @ swap scan-env +address  X's-hidT @ +address  replaced ;
: P's-lie ( -- ) out$ hidT-lied units-read 0= abort" no text" ;
: X's-lie ( -- )
  out$ hidT-lied s\" s 0 P\n" s\" s 0 X\n" replaced units-read 0= abort" no text" ;
' X-other-T ' X-planned run-of
: lied ( xt -- outcome code flag )
  is text-again  t-world kenv' dup handed drop over-library s" t" verdict
  s" t" s" which was not this file's import when it was elaborated" why? ;
T{ ' P's-lie lied -> outcome-ok 2 true }T
T{ ' X's-lie lied -> outcome-ok 2 true }T
\ So it is when the text names X for P's own hidT: no module that the file imports is X.
: home-lie ( -- ) out$ s\" s 0 P\n" s\" s 0 X\n" replaced units-read 0= abort" no text" ;
T{ ' home-lie lied -> outcome-ok 2 true }T
' out-again is text-again

\ ---- One object in both modules over a constant that is another in each (the attacks of the
\ review of 2026-12-24): n is B in P, which the file imports, and A in X, and XX := n is the
\ same object. t : XX is right by hidB, and only over X's n by hidA. Asked of the library's
\ way alone, without falling back.
: lib-way ( c-addr u -- outcome code flag )   \ the flag: all accepted
  2>r kenv' dup handed drop over-library dup ok? if 2r> verdict else 2rdrop -9 then
  over all-accepted? ;
s" B" prop 0 ax ci constant b-info
s" hidA" A 0 ax ci constant is-A   s" hidB" s" B" cst 0 ax ci constant is-B
s" XX" prop s" n" cst 1 def ci constant XX-info
: with-rest ( cinfo n -- cinfo c1 .. c5 n' ) >r a-info ref b-info ref is-A ref is-B ref r> 4 + ;
: n:= ( e -- cinfo ) >r s" n" prop r> 1 def ci ;
: both-known ( -- )   \ the file names hidA and hidB, whichever t goes by
  s" ka" A s" hidA" cst thm adds  s" kb" s" B" cst s" hidB" cst thm adds ;
: proof! ( e -- ) >r env @ hd 0 ctor-get dup 1 ctor-get dec 1 r> ctor-set ;   \ the last theorem's
: n-world ( -- )
  world{ P s" B" cst n:= XX-info ref 2 with-rest md-part dup inc dup module+  both-known
  s" t" s" XX" cst s" hidB" cst thm adds ;
: X-other-n ( -- ) A n:= XX-info ref 2 with-rest exprs X-known ;
' X-other-n ' X-planned run-of
T{ n-world s" t" lib-way  taken# s" XX" owner-of XX-info = -> outcome-ok 0 true 4 true }T   \ (its own slot)
T{ n-world s" hidA" cst proof! s" t" lib-way -> outcome-ok 1 false }T
\ An own n2 := B of the file beside the library's n2 := A, which no import of the file has.
: rest-world ( -- )
  world{ P a-info ref b-info ref is-A ref is-B ref 4 md-part dup inc dup module+  both-known ;
: X-own-n2 ( -- )
  s" n2" prop A 1 def ci  s" YY" prop s" n2" cst 1 def ci  2 with-rest exprs X-known ;
: own-n2 ( -- )
  rest-world  s" n2" prop s" B" cst 1 def adds  s" t" s" n2" cst s" hidB" cst thm adds ;
' X-own-n2 ' X-planned run-of
T{ own-n2 s" t" lib-way s" n2" owner-of -> outcome-ok 0 true 0 }T
T{ own-n2 s" hidA" cst proof! s" t" lib-way -> outcome-ok 1 false }T
\ A name that only the library has.
T{ rest-world s" t" A s" hidA" cst thm adds s" YY" cst proof! s" t" lib-way nip -> outcome-ok false }T
\ ---- A block of which one member is another object in X: nothing of it is taken.
: Unit ( -- e ) s" Unit" cst ;   : Unit.mk ( -- n ) s" Unit" nm s" mk" nm. ;
: mk' ( -- e ) Unit.mk none expr-mk-const ;
: Unit-ind ( -- cinfo ) s" Unit" nm none type0 0 0 Unit.mk 0 box list-cons induct ;
: Unit-ctor ( -- cinfo ) Unit.mk none Unit s" Unit" nm 0 0 ctor ;
: motive ( -- e ) Unit u sort all ;
: Unit-rec ( -- cinfo )
  s" Unit" nm s" rec" nm. s" u" one  motive 0 bv mk' app Unit 2 bv 0 bv app all all all
  s" Unit" nm 0 0  Unit.mk 0 motive 0 bv mk' app 0 bv lam lam rule 0 recursor ;
Unit-ind constant ind-info   Unit-ctor constant ctor-info   Unit-rec constant rec-info
: Unit-world ( -- )
  world{ P ind-info ref ctor-info ref rec-info ref 3 md-part dup inc dup module+
  s" t" Unit mk' 1 def adds ;
: X-Unit ( rec -- ) >r ind-info ref ctor-info ref r> 3 exprs X-known ;
: X-same-block ( -- ) rec-info ref X-Unit ;   : X-other-rec ( -- ) Unit-rec X-Unit ;
' X-same-block ' X-planned run-of
T{ Unit-world s" t" lib-way taken# -> outcome-ok 0 true 3 }T
' X-other-rec ' X-planned run-of
T{ Unit-world s" t" lib-way taken# -> outcome-ok 0 true 0 }T
' noop ' noop run-of

\ ---- Whole, or not at all: a library that began over another Eq than the file has is not
\ used, and says why; without it the file is good.
: Eq-world ( -- ) none quotient hidD over-Plain  s" e" type0 s" hidD" cst 1 def adds ;
: X-with-Eq ( -- ) none quotient consts-of X-known ;
: X-alone ( -- ) s" X" nm import-of 1 exprs planned ;
' X-with-Eq ' X-alone run-of
T{ Eq-world kenv' dup handed drop over-library recheck-why string-text
   s" the file's imports have another Eq or quotient than this run's library" compare
   -> outcome-unsupported 0 }T
T{ Eq-world ends s" e" verdict -> outcome-ok 0 }T
' noop ' noop run-of

\ ---- The plan. Without Eq among the imports no session begins.
: X-index ( cinfos -- )
  library-close mp-closure 0 ['] 2drop ['] 2drop mp-start X-known mp-index-all ;
: one-of ( mod e -- md )   \ a module over mod whose constant has the type e
  s" u" rot 0 ax ci 1 exprs {: cs :} import-of 1 exprs cs 0 md-of ;
: X-user ( c-addr u -- md ) cst s" X" nm swap one-of ;
T{ hidA 1 exprs X-index  s" hidA" X-user 0 library-plan kss-open? -> false false }T
\ With it one does, and goes on for the next module; one that is in no view is not planned.
: Eq-A-hidT ( -- cinfos )
  none quotient consts-of  a-info counted array-push  hidA array-push  real-hidT array-push ;
variable steps
: step-seen ( -- ) kss-ready? if 1 steps +! then ;
T{ Eq-A-hidT X-index  0 steps !  s" Quot" X-user ' step-seen library-plan steps @ lf-input-count kss-base# -
   -> true 0 0 }T
\ After each step the caller is asked, and after the plan no more.
T{ s" hidT" X-user ' step-seen library-plan steps @ lf-input-count kss-base# - -> true 3 3 }T
T{ s" hidT" X-user ' step-seen library-plan steps @ library-refused# library-broken? -> true 3 0 false }T
T{ s" Nowhere" nm prop one-of 0 library-plan kss-open? -> false true }T
\ One that a file needs and the kernel refuses is counted, and the plan goes on.
: with-false ( -- cinfos ) Eq-A-hidT  s" no" prop s" hidA" cst thm ci array-push ;
T{ with-false X-index  s" no" X-user 0 library-plan library-refused#  s" hidT" X-user 0 library-plan
   s" hidT" owner-of 0<>  s" no" owner-of -> true 1 true true 0 }T
\ A constant of the module's own that another of it uses is not looked for in the imports.
: own-user ( -- md )   \ v : u, u : Prop
  s" X" nm import-of 1 exprs  s" u" prop 0 ax ci  s" v" s" u" cst 0 ax ci 2 exprs 0 md-of ;
T{ Eq-A-hidT X-index  own-user 0 library-plan library-refused# library-taken# kss-base# - -> true 0 0 }T
\ An Eq that is not Lean's: no session is kept, as every file has its own small base then.
: false-Eq ( -- cinfos ) s" Eq" prop 0 ax ci s" Quot" prop 0 ax ci hidA 3 exprs ;
T{ false-Eq X-index  s" hidA" X-user 0 library-plan kss-open? library-broken? -> false false false }T
\ A slot of a name that the library has not noted is nobody's.
T{ Eq-A-hidT X-index  s" hidT" X-user 0 library-plan  kss-base# slot-real?
   ks ks-before nmap-free kss-base# slot-real? -> true false false }T
\ Nor is a constant that the library knows and for which no step was noted.
T{ Eq-A-hidT X-index  s" hidT" X-user 0 library-plan  s" stray" prop 0 ax ci known!  ks-go-on
   s" stray" nm ks-step-before  s" hidT" nm ks-step-before nip nip -> true false true }T
\ Two constants of one name in the plan's view: neither is taken, and nothing else is hurt.
: Eq-n ( -- cinfos ) Eq-A-hidT A n:= array-push ;
: X-Y-index ( -- )
  library-close mp-closure 0 ['] 2drop ['] 2drop mp-start  Eq-n X-known
  mk-empty-array A A all n:= 1 exprs 0 md-of  s" Y" nm swap mp-known  mp-index-all ;
: over-both ( e -- md )   \ a module over X and Y whose constant has the type e
  s" u" rot 0 ax ci 1 exprs {: cs :}  s" X" nm import-of s" Y" nm import-of 2 exprs cs 0 md-of ;
T{ X-Y-index  s" n" cst over-both 0 library-plan  library-refused# s" n" owner-of -> true 1 0 }T
T{ s" hidT" cst over-both 0 library-plan  library-refused# s" hidT" owner-of 0<> -> true 1 true }T
T{ s" n" X-user 0 library-plan  library-refused# s" n" owner-of 0<> -> true 1 true }T   \ (X alone has one)

\ ---- What throws outside a check of the kernel. The caller's own word: thrown on, and no
\ fault of the library.
: refuses ( -- ) -4999 throw ;
T{ Eq-A-hidT X-index  s" hidT" X-user ' refuses ' library-plan catch nip nip  library-broken? -> -4999 false }T
T{ s" hidT" X-user 0 library-plan -> true }T
\ Ctrl-C, which Gforth throws, outside a check and in one of the kernel: thrown on too. (A
\ check that throws anything else breaks the library, and the plan has nothing for hidT.)
: planned-under ( xt -- ior broken? )   \ hidT planned, each check of the kernel being xt
  Eq-A-hidT X-index  s" A" X-user 0 library-plan drop  kss kss-check !
  s" hidT" X-user 0 ['] library-plan catch dup 0= if nip else nip nip then  library-broken?
  library-close  false lf-env-worker lf-worker-spent ! ;
: ctrl-c ( -- ) -28 throw ;
T{ ' ctrl-c planned-under ' refuses planned-under -> -28 true 0 true }T
T{ -28 ' plan-threw catch nip library-broken? -> -28 false }T
\ Memory that is short, at each request that a plan makes, the first to the last: the plan is
\ false, the library broken, and nothing more is planned; let go, it can begin anew.
[defined] replace-word [if]
include ../support/short-room.fs
: planned-with ( n -- flag broken? )
  0 requests !  Eq-A-hidT X-index  requests !
  s" hidT" X-user 0 library-plan library-broken?  0 requests ! ;
: again? ( -- flag ) s" A" X-user 0 library-plan ;
: all-caught ( -- n flag )   \ how many requests; the flag: each that failed was caught
  1 true begin over planned-with swap 0= while
    again? 0= and and  swap 1+ swap repeat drop ;
T{ all-caught swap 20 > -> true true }T
T{ library-broken? s" hidT" owner-of 0<> -> false true }T
[then]
\ A set of the steps taken that the kernel does not admit ends that way, as nothing does.
: set-refused ( -- outcome )
  ks-go-on 0 ks-enter drop  ['] slot-real? taking  base-may? drop  lf-env-spend steps-taken cl-again
  false lf-env-worker lf-worker-spent ! ;
T{ Eq-A-hidT X-index  s" hidT" X-user 0 library-plan  set-refused ok? -> true false }T
\ Left behind, not let go: no session, no index, no name known, though what it knew is still
\ held (its count is not 0 after our own hold); then another library can begin.
variable known-one
: left-behind ( -- open? many? modules found? )
  s" hidT" owner-of known-one !  library-left
  kss-open? mp-many? mp-modules  s" hidT" nm dup ks-library-of swap dec ;
T{ Eq-A-hidT X-index  s" hidT" X-user 0 library-plan  left-behind -> true false false 0 0 }T
T{ known-one @ info-name s" hidT" nm name-eq 0<>  library-taken# library-refused# library-broken?
   -> true 0 0 false }T
T{ Eq-A-hidT X-index  s" hidT" X-user 0 library-plan  s" hidT" owner-of 0<> -> true true }T
\ A check that threw between two constants of a module: the plan ends there. This process
\ checks nothing more, and no file goes on in its session.
: two-users ( -- md )
  s" X" nm import-of 1 exprs  s" u" s" A" cst 0 ax ci  s" v" s" hidT" cst 0 ax ci 2 exprs 0 md-of ;
T{ Eq-A-hidT X-index  two-users ' lf-env-spend library-plan  kss-open? library-broken?
   s" A" owner-of 0<> s" hidT" owner-of  library-entered ok? cl-again -> true true true true 0 false }T
library-close
T{ lf-env-spend library-broken? s" A" X-user 0 library-plan -> true false }T
cr .( tests/bridge/units-library.fs: done) cr bye
