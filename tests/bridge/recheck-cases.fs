\ The cases of recheck.fs that units.fs asks again, by the other way (handed-way.fs); included
\ by both.
include ../support/heap-watch.fs
include support.fs
include leaks.fs
require ../../src/bridge/recheck.fs
require ../../src/bridge/settled.fs
require ../../src/bridge/units-check.fs

lf-bridge-private order+
wordlist dup order+ set-current   \ the test's own names first
include module-double.fs
include final-double.fs
include base-double.fs

\ ---- A file over the world of module-double.fs.
variable final   variable public'   \ and the public part of its module, or 0
: world{ ( -- )
  recheck-free ks-close refusals-free  0 public' !  world{ true exported-pass ;
\ The pass that no second check follows (--trust-imports).
: unfollowed ( -- ) false exported-pass lone-pass ;
: imports'? ( cinfo -- flag ) cinfo-nm field-of scalar? 0= ;
: own-of ( list -- list' )
  0 box swap [: ( own cinfo -- own' )
    dup dup scalar? if drop true else imports'? then if drop else dup inc swap list-cons then ;] list-each ;
: kenv' ( -- kenv ) env @ own-of env @ 0 environment ;
: adds ( decl -- )
  env @ ref swap add dup obj-tag if took env ! else drop then ;
[defined] by-hand-over [if]   \ units.fs: the same tests, by the other way
  include handed-way.fs
[else]
  : second-check ( env kenv -- outcome ) recheck ;
  : hidden# ( n -- n' ) drop recheck-hidden# ;   \ n: what it must be
  : settled ( -- flag )
    s" refused before" msg-new invalid  final @ ['] imports-real public' @ settle ;
  false constant equal-put-differs?
[then]
: ends ( -- outcome ) kenv' final ! final @ dup second-check ;

\ ---- What it says of a name: 0 accepted, the code of its refusal, -1 nothing (lf-env-view:
\ the kernel's reports read the slots of the last snapshot).
variable found
: refused-as ( name -- a-addr | 0 )
  0 swap refusals 0 ?do i refusal@ refusal-name @ over name-eq if nip i refusal@ swap then
  loop drop ;
: slot-of ( name -- d | -1 )
  -1 found ! [: ( name d cinfo -- name ) cinfo-nm 2 pick name-eq if found ! else drop then ;]
  ks-each drop found @ ;
: verdict-of ( name -- code )
  dup refused-as ?dup if nip refusal-code @ exit then
  lf-env-view drop slot-of dup 0< if exit then lf-env-accepted nip ;
: verdict ( c-addr u -- code ) nm verdict-of ;
: why? ( c-addr u c-addr2 u2 -- flag )
  2>r nm refused-as dup if refusal-text @ string-text 2r> search nip nip else 2r> 2drop then ;
: axioms# ( c-addr u -- n )
  lf-env-view drop  nm slot-of  0 found !  [: ( d -- ) drop 1 found +! ;] lf-env-axiom-deps drop  found @ ;

\ ---- The module P: an axiom A, hidA : A, hidT : A := hidA; the file sees A, and hidT as an
\ axiom. as-hidT: hidT otherwise in the private part.
: P ( -- mod ) s" P" nm ;
ax-A ci constant a-info
: seen-hidT ( -- cinfo ) s" hidT" A 0 ax ci ;
: hidA ( -- cinfo ) s" hidA" A 0 ax ci ;
: main-P ( -- md ) a-info ref seen-hidT 2 md-part ;
: as-hidT ( cinfo -- ) >r world{ P main-P a-info ref hidA r> 3 md-part module+ ;
: real-hidT ( -- cinfo ) s" hidT" A s" hidA" cst thm ci ;
: by-hidT ( c-addr u -- decl ) A s" hidT" cst thm ;
: fine ( -- decl ) s" fine" type0 prop 1 def ;

\ Accepted over the hidden proof: the axioms are the real ones, A and hidA, not hidT.
real-hidT as-hidT s" t" by-hidT adds
T{ s" t" verdict s" t" axioms# -> 0 2 }T                      \ pass 1: over hidT, an axiom
T{ ends recheck-why s" t" verdict s" t" axioms# 1 hidden# -> outcome-ok 0 0 2 1 }T
T{ s" hidT" nm slot-of s" fine" verdict -> -1 -1 }T
T{ recheck-free recheck-hidden# recheck-why -> 0 0 }T
\ An example, which the final environment lacks, and what it rests on; a declaration that
\ Lean went back over is not checked again.
real-hidT as-hidT  env @ ref s" lost" by-hidT adds env !
env @ ref  s" h" by-hidT adds  s" _example" A s" h" cst thm adds  env !
T{ ends s" lost" verdict s" h" verdict s" _example" verdict -> outcome-ok -1 0 0 }T
\ A file with an own Eq, `init_quot` (each of the four checked again, over what it names) and,
\ after it, a block, which does not use that Eq.
: eq-decl ( -- decl )
  s" u" one 2  Eq.refl  s" u" param eq-refl-type  ctor-decl none list-cons
  s" Eq" nm  s" u" param eq-type  rot type-decl none list-cons  0 block-of ;
: unit-decl ( -- decl )
  none 0  s" U" nm s" mk" nm. s" U" cst ctor-decl none list-cons
  s" U" nm prop rot type-decl none list-cons  0 block-of ;
: quot-codes ( -- Quot mk lift ind ) 4 0 do i quot-texts texts-at dotted verdict-of loop ;
real-hidT as-hidT  eq-decl adds  4 box adds  unit-decl adds
T{ ends s" Eq" verdict quot-codes s" U" verdict -> outcome-ok 0 0 0 0 0 0 }T
\ Each refused, and what uses it; the rest goes on.
: with-user ( -- outcome )
  s" t" by-hidT adds  s" u" A s" t" cst thm adds  fine adds  ends ;
: refused-with ( c-addr u -- outcome code flag code flag code )
  2>r with-user s" t" verdict s" t" 2r> why?
  s" u" verdict s" u" s" it uses 't', which was refused" why?  s" fine" verdict ;
s" hidT" A prop thm ci as-hidT                                 \ a false proof
T{ s" it uses the imported 'hidT'" refused-with -> outcome-ok 1 true 1 true 0 }T
s" hidT" A s" gone" cst thm ci as-hidT                         \ of a constant that is nowhere
T{ s" t" by-hidT adds ends s" t" verdict 0> -> outcome-ok true }T
: differ ( -- c-addr u ) s" the exported and the private part of 'hidT' (module P) differ" ;
s" hidT" prop A thm ci as-hidT                                 \ of another type
T{ differ refused-with -> outcome-ok 4 true 4 true 0 }T
: with-param ( -- cinfo )
  s" hidT" nm s" u" one A cval s" hidA" cst none thm-val 2 cinfo-new ;
with-param as-hidT                                             \ of other universe parameters
T{ differ refused-with -> outcome-ok 4 true 4 true 0 }T
hidA as-hidT                                                   \ not there
T{ s" the private part of its module P lacks hidT; rebuild the module, and if this stays do not trust it" refused-with
   -> outcome-ok 4 true 4 true 0 }T
s" hidT" A s" hidA" cst 0 def ci as-hidT                       \ an unsafe definition, a partial one
T{ differ refused-with -> outcome-ok 4 true 4 true 0 }T
s" hidT" A s" hidA" cst 2 def ci as-hidT
T{ differ refused-with -> outcome-ok 4 true 4 true 0 }T
s" hidT" A 0 ax ci as-hidT                                     \ an axiom there too
T{ with-user s" t" verdict s" t" axioms# -> outcome-ok 0 2 }T
\ What the file sees with its body must be that very object.
: exposed ( -- cinfo ) s" d" prop A 1 def ci ;
: with-d ( real -- )
  >r world{ P a-info ref exposed 2 md-part a-info ref r> 2 md-part module+  s" e" prop s" d" cst 1 def adds ;
exposed with-d
T{ ends s" e" verdict s" e" s" part of 'd' (module P) differ" why? -> outcome-ok 4 true }T
\ Also of a constant that the file does not name: hidT : d, and d is A for the file.
s" d" prop A 1 def ci constant seen-d
: indirect ( real -- )
  >r world{ P a-info ref seen-d ref s" hidT" s" d" cst 0 ax ci 3 md-part
  a-info ref r> s" hidT" s" d" cst 0 ax ci 3 md-part module+  s" t" by-hidT adds ;
s" d" prop s" hidA" cst 1 def ci indirect
T{ ends s" t" verdict s" t" s" the exported and the private part of 'd' (module P) differ" why?
   -> outcome-ok 4 true }T
seen-d ref indirect
T{ ends s" t" verdict -> outcome-ok 0 }T
\ Nor is it accepted when Lean code of the file put another d into the finished file's
\ imports, which t reaches through hidT alone (review lib2 M2); as the real one, it is.
: forged-d ( value -- )   \ Prop := value
  >r s" d" prop r> 1 def ci forged !  s" d" nm forged-as !  imports-anew ;
seen-d ref indirect  s" hidA" cst forged-d
T{ ends s" t" verdict s" t" s" the exported and the private part of 'd' (module P) differ" why?
   -> outcome-ok 4 true }T
0 forged !
seen-d ref indirect  imports-anew
T{ ends s" t" verdict -> outcome-ok 0 }T
\ A part that was imported whole (`import all`) is its own private part.
world{ P a-info ref real-hidT hidA 3 md-part dup inc dup module+  s" t" by-hidT adds
T{ ends s" t" verdict 0 hidden# -> outcome-ok 0 0 }T

\ A body the file sees that uses a constant it does not see: a name in pass 1, for which no module
\ is read, the real constant in pass 2; an axiom in the pass that nothing follows. adds-seeing gives
\ the add the Environment with its header, as Lean does; without one, or with parts that do not
\ pair, that pass refuses it as a limit of LeanForth's.
: adds-seeing ( decl -- ) kenv' swap add took hd dup inc env @ list-cons env ! ;
: with-e1 ( -- )
  s" e1" A s" hid2" cst 1 def ci s" hid2" A s" hidA" cst thm ci {: e h :}
  world{ P a-info ref e 2 md-part a-info ref e ref h hidA 4 md-part module+ ;
: by-e1 ( -- decl ) s" t" A s" e1" cst thm ;
with-e1 by-e1 adds
T{ s" t" verdict s" t" axioms# mp-modules ends s" t" verdict s" t" axioms# 2 hidden#
   -> 0 1 0 outcome-ok 0 2 2 }T
with-e1 unfollowed by-e1 adds-seeing
T{ s" t" verdict s" t" axioms# ends s" t" verdict s" t" axioms# 2 hidden#
   -> 0 2 outcome-ok 0 2 2 }T
with-e1 unfollowed by-e1 adds
: parts-said? ( -- code flag )   \ why the hidden parts are not there
  s" t" verdict s" t" s" the modules of the final environment and their files do not pair" why? ;
T{ parts-said? -> 2 true }T
\ (The same for each later name: none is taken from modules that were not read.)
: with-e1-e2 ( -- )
  s" e1" A s" hid2" cst 1 def ci s" e2" A s" hidA" cst 1 def ci {: e e' :}
  world{ P a-info ref e ref e' ref 3 md-part  a-info ref e e' s" hid2" A s" hidA" cst thm ci hidA 5 md-part module+ ;
with-e1-e2 unfollowed by-e1 adds  s" u" A s" e2" cst thm adds
T{ parts-said? s" u" verdict s" u" s" do not pair" why? -> 2 true 2 true }T
with-e1 unfollowed by-e1 adds
: limit-said? ( -- code flag )
  s" t" verdict s" t" s" cannot check without the hidden parts of the imports" why? ;
with-e1 unfollowed  s" R" nm 1 main-P listed+
T{ kenv' by-e1 add obj-tag parts-said? -> 0 2 true }T
\ Another file sees no more than its Environment.
with-e1 full-view' false exported-pass
T{ kenv' by-e1 add obj-tag s" t" s" unknown constant 'hid2'" why? -> 0 true }T

\ Such a file is checked over whole imports alone: an Environment that shows them without
\ their hidden parts is refused before the kernel is asked, by either sign of it, and
\ no slot is made.
: refused-view? ( -- tag code flag slot )
  false exported-pass  kenv' s" t" by-hidT add obj-tag  s" t" verdict
  s" t" s" its imports were read without their hidden parts" why?  s" hidT" nm slot-of ;
real-hidT as-hidT
T{ refused-view? -> 0 2 true -1 }T
real-hidT as-hidT  0 flagged' !                                \ imported by its own code
T{ refused-view? -> 0 2 true -1 }T
real-hidT as-hidT  true whole' !
T{ refused-view? -> 0 2 true -1 }T
real-hidT as-hidT  full-view' false exported-pass
T{ kenv' s" t" by-hidT add obj-tag  s" t" verdict -> 1 0 }T
T{ 0 box kenv-header  s" x" nm kenv-header -> 0 0 }T

\ A private theorem that the file sees with its proof (backward.privateInPublic), which needs
\ the hidden body of hid: an axiom in pass 1. A public one keeps its proof; and a private
\ theorem of the file's own is the one it checked.
\ (A name whose first part is _private; here that part alone.)
: T ( -- e ) s" T" cst ;
: pT ( -- cinfo ) s" _private" T s" hidA" cst thm ci ;
: with-pT ( pT -- )
  {: seen-pT :} world{ P a-info ref hidA s" T" prop 0 ax ci seen-pT ref 4 md-part
  a-info ref hidA s" T" prop A 1 def ci seen-pT 4 md-part module+ ;
: by-pT ( -- decl ) s" t" T s" _private" cst thm ;
pT with-pT by-pT adds
T{ s" t" verdict  ends s" t" verdict s" t" axioms# -> 0 outcome-ok 0 2 }T
pT with-pT unfollowed by-pT adds-seeing                        \ (an axiom in the lone pass)
T{ s" t" verdict ks-assumed#  ends s" t" verdict s" t" axioms# -> 0 0 outcome-ok 0 2 }T
\ The public one, with its proof, needs the body of T: assumed in pass 1, with T, hidA and A, and
\ accepted over the real T in pass 2, whose session assumes nothing.
: by-p ( value -- ) s" p" T 3 roll thm ci with-pT  s" t" T s" p" cst thm adds ;
s" hidA" cst by-p
T{ s" t" verdict ks-assumed#  ends s" t" verdict s" t" axioms# ks-assumed#
   -> 0 4 outcome-ok 0 2 0 }T
\ Wrong whatever is hidden: pass 1 answers Lean's code as Lean's kernel does, and pass 2 rejects
\ what rests on it, saying where the fault is.
prop by-p
T{ s" t" verdict ends s" t" verdict
   s" t" s" the imported 'p', which LeanForth's kernel rejected; it is of the module P, and Lean does not check imports" why?
   -> 0 outcome-ok 1 true }T
\ (A name of no module is told without one; none is met so far, as it is refused before.)
: rejected-text ( name -- same? )
  cl-again  blame  outcome-rejected cl cl-status !
  import-text string-text need-text string-text compare 0=  cl-again ;
T{ s" gone" nm rejected-text  s" p" nm rejected-text -> true false }T
\ With no import to blame, a term of the declaration itself was refused: no name is made up.
: own-says? ( s c-addr u -- flag ) rot dup >r string-text compare 0= r> dec ;
: own-refused ( outcome -- s ) cl-again  cl cl-status !  need-text  cl-again ;
T{ outcome-invalid own-refused
   s" it holds a term of its own, which LeanForth's kernel refused as malformed" own-says?
   outcome-invalid own-refused drop  s" a reason" msg-new outcome-invalid cl-refuse  need-text
   s" it holds a term of its own: a reason" own-says?  cl-again -> true true }T
\ Without a second check it is refused, though this is said after pass 1 began.
s" hidA" cst  s" p" T 3 roll thm ci with-pT  unfollowed
T{ kenv' s" t" T s" p" cst thm add obj-tag  limit-said? ks-assumed# -> 0 2 true 0 }T
\ Nor in another file.
prop by-p  full-view' false exported-pass
T{ kenv' s" u" T s" p" cst thm add obj-tag ks-assumed# -> 1 2 }T
prop  s" p" T 3 roll thm ci with-pT  full-view' false exported-pass
T{ kenv' s" u" T s" p" cst thm add obj-tag  s" u" verdict ks-assumed# -> 0 1 0 }T
real-hidT as-hidT  s" _private" by-hidT adds  s" t" A s" _private" cst thm adds  s" u" by-hidT adds
T{ s" t" verdict s" t" axioms# ends s" t" verdict s" t" axioms# -> 0 2 outcome-ok 0 2 }T
real-hidT as-hidT unfollowed  s" _private" by-hidT adds-seeing  s" t" A s" _private" cst thm adds-seeing
T{ s" t" verdict s" t" axioms# ends s" t" verdict s" t" axioms# -> 0 2 outcome-ok 0 2 }T
T{ 0 box private?  s" x" nm s" _private" name-dot private?  s" _private" nm s" x" name-dot private?
   -> false false true }T

\ ---- A question of Lean's code in pass 1 (bridge/ask.fs) changes nothing for the declarations:
\ the hidden constants are looked for in the modules of the file's own imports, whoever asks
\ first and whatever header the Environment asked about has.
get-current lean-code set-current
: Lean.LocalContext.find? ( lctx id -- opt ) dec dec 0 box ;
set-current
bridge-bind
\ (A question lets go of its Environment, which holds the world's List.)
: view ( -- kenv ) env @ inc kenv' ;
: asked ( kenv c-addr u -- flag ) cst 0 box swap kernel-check obj-tag 0<> ;
: constants! ( map kenv -- kenv ) tuck 0 rot ctor-set ;
: without-modules ( -- kenv )
  regions' @ modules' @ datas' @ {: r m d :}
  mk-empty-array regions' !  mk-empty-array modules' !  mk-empty-array datas' !
  view  r regions' !  m modules' !  d datas' ! ;
with-e1  view file!
T{ without-modules s" e1" asked  view by-e1 add obj-tag -> true 1 }T
with-e1  view file!
T{ view by-e1 add obj-tag  without-modules s" e1" asked -> 1 true }T
\ One of other imports, told by their map: refused, and nothing is looked for; also when the
\ session has the constant.
: other-map ( -- kenv ) 1 box 0 box 0 ctor-2 view constants! ;
with-e1  view file!
T{ other-map s" e1" asked rv rv-hidden @ kss-open? -> false 0 false }T
T{ view by-e1 add obj-tag  other-map s" e1" asked  other-map s" A" asked -> 1 false false }T
T{ view s" e1" asked  0 box 0 box 0 ctor-2 imports-of  0 box imports-of  view imports-of -> true 0 0 map1 }T
0 file!  io-refused-clear

\ The kernel's own refusal in pass 2: the proof is changed after pass 1 accepted it.
: changed ( -- ) env @ hd 0 ctor-get dup 1 ctor-get dec 1 prop ctor-set ;
real-hidT as-hidT  s" t" by-hidT adds changed  s" u" A s" t" cst thm adds
T{ ends s" t" verdict s" t" s" LeanForth's kernel refused it over the real constants" why?
   s" u" verdict -> outcome-ok 1 true 1 }T

\ ---- A constant that Lean code put into the environment: never an import's, though a hidden
\ one has its name.
: put ( cinfo -- ) env @ list-cons env ! ;
real-hidT as-hidT  hidA put  s" t" A s" hidA" cst thm adds
T{ ends s" t" verdict s" t" s" 'hidA', which Lean code put into the environment" why?
   -> outcome-ok 2 true }T
\ Put there for one declaration, then taken away: the name would now be the hidden one's.
\ Refused, even over a constant that looks the same; what does not use it goes on.
: kept-of ( decl list -- )   \ decl added to that Environment, then to env without the kernel
  env @ >r env ! adds env @ hd ref r> list-cons env ! ;
: with-other ( cinfo -- list ) env @ ref list-cons ;
: by-hidA ( -- decl ) s" t" A s" hidA" cst thm ;
: other-meant? ( c-addr u -- outcome code flag code )
  fine adds ends s" t" verdict  2swap s" t" 2swap why?  s" fine" verdict ;
real-hidT as-hidT  by-hidA hidA with-other kept-of
T{ s" it uses 'hidA', which was another constant when it was elaborated" other-meant?
   -> outcome-ok 2 true 0 }T
\ The same of a name the file sees: another object of it, alone or beside the file's.
: 'hidT'-other ( -- c-addr u ) s" it uses 'hidT', which was not this file's import when" ;
real-hidT as-hidT  s" t" by-hidT seen-hidT with-other kept-of
T{ 'hidT'-other other-meant? -> outcome-ok 2 true 0 }T
real-hidT as-hidT  s" t" by-hidT adds
seen-hidT s" hidT" nm met+   \ (the session itself takes no second object of a name)
T{ 'hidT'-other other-meant? -> outcome-ok 2 true 0 }T
\ A name that pass 1 never met is refused; one its Environment lacks is noted as nothing.
real-hidT as-hidT  s" t" by-hidT adds  env @ ks ks-kenv !
T{ s" gone" nm met-mine?  s" gone" nm meant nmap@  s" A" nm met-mine?  kenv' dup recheck
   s" A" nm as-met?  s" hidA" nm as-met? -> false false false outcome-ok true false }T
\ The constant noted is held, so that no address comes to mean another; recheck-free lets go.
: met-held ( -- u1 u2 )   \ whether the test alone holds it: while noted, and let go of
  hidA {: c :}  c s" held" nm met+  c is-exclusive  recheck-free  c is-exclusive  c dec ;
T{ met-held -> 0 1 }T
\ A name that Lean went back over and the file then gave to another constant is the file's.
real-hidT as-hidT  env @ ref  s" h" type0 prop 1 def adds  s" v" type0 s" h" cst 1 def adds
env !  s" h" by-hidT adds  s" t" A s" h" cst thm adds
T{ ends s" v" verdict s" h" verdict s" t" verdict -> outcome-ok -1 0 0 }T

\ An import that the file cannot see, whose name the finished file gives to another constant,
\ and what rests on it (settled.fs): t, and u over t. An equal theorem of the name is the same;
\ without a constant of the name nothing changed.
: rests-on-changed ( cinfo|0 -- outcome flag flag )
  real-hidT as-hidT  s" t" by-hidT adds  s" u" A s" t" cst thm adds  ?dup if put then
  ends  settled drop
  s" t" nm slot-of changed-under 0< 0=  s" u" nm slot-of changed-under 0< 0= ;
T{ s" hidA" prop A 1 def ci rests-on-changed -> outcome-ok true true }T
T{ 0 rests-on-changed -> outcome-ok false false }T
: proof-hidden ( cinfo -- flag )   \ hidT := hid2 := hidA, and the file has the cinfo too
  {: c :}  s" hid2" A s" hidA" cst thm ci {: h :}
  world{ P main-P a-info ref hidA h s" hidT" A s" hid2" cst thm ci 4 md-part module+
  s" t" by-hidT adds  c put  ends drop  settled drop
  s" t" nm slot-of changed-under 0< 0= ;
\ The public part of the file's own module (ADR 0024 R9): t shown as the axiom that hides its
\ proof, or of another type; then t, and u over it, are misshown. Read also after a refusal
\ that nothing cleared; a part of another shape is not read.
: settled-with ( md -- flag )
  {: md :}  real-hidT as-hidT  md public' !
  s" t" by-hidT adds  s" u" A s" t" cst thm adds  ends drop
  settled ;
: under? ( c-addr u -- flag ) nm slot-of misshown-under 0< 0= ;
: with-public ( md -- flag t? u? )   \ settle's answer, then what t and u rest on
  settled-with s" t" under? s" u" under? ;
: t-shown ( type -- md ) >r s" t" r> 0 ax ci 1 md-part ;
T{ A t-shown with-public  s" t" nm misshown? -> true false false false }T
T{ prop t-shown with-public  s" t" nm misshown?  s" u" nm misshown? -> true true true true false }T
T{ 3 box settled-with -> false }T
\ Names that are no constant of the file's: one that nothing has, one of an import.
: strays ( -- n ) 0 [: ( n name -- n' ) stray-lacking? if 10 else 1 then + ;] strays-each ;
T{ s" e" A 0 ax ci s" hidT" prop 0 ax ci 2 md-part with-public 2drop strays -> true 11 }T
T{ settled-free strays  s" t" nm misshown? -> 0 false }T
\ A name that no module has is another constant's: refused, not taken.
T{ s" nowhere" nm hidA other-there? -> true }T
T{ s" hid2" A s" hidA" cst thm ci proof-hidden  s" hid2" prop A 1 def ci proof-hidden
   -> equal-put-differs? true }T

\ ---- Two constants of one name.
: clash-text ( -- c-addr u ) s" two constants named 'hidA', in this file and in P" ;
real-hidT as-hidT  s" hidA" prop A 1 def adds  s" t" by-hidT adds  fine adds
T{ ends s" hidA" verdict s" hidA" clash-text why? s" t" verdict s" fine" verdict
   -> outcome-ok 2 true 0 0 }T
\ Equal theorems: the file's is checked, and what uses the name in the file rests on it or on
\ the import's.
: hid2 ( -- cinfo ) s" hid2" A s" hidA" cst thm ci ;
: twins ( -- )   \ the file sees hidA, not P's hid2
  hidA {: h :} world{  P a-info ref h 2 md-part a-info ref h ref hid2 3 md-part module+
  s" hid2" A s" hidA" cst thm adds  s" t" A s" hid2" cst thm adds ;
twins
T{ ends s" hid2" verdict s" t" verdict s" t" axioms# -> outcome-ok 0 0 2 }T
: Q ( -- mod ) s" Q" nm ;
\ What rests on the import's one is no part of the file's check, before or after it.
: hid3 ( -- cinfo ) s" hid3" A s" hid2" cst thm ci ;
: on-twin ( -- )
  hidA {: h :} world{  P a-info ref h s" hid3" A 0 ax ci 3 md-part
  a-info ref h ref hid2 hid3 4 md-part module+
  s" w" A s" hid3" cst thm adds  s" hid2" A s" hidA" cst thm adds ;
on-twin
T{ ends s" w" verdict s" hid2" verdict s" hid2" axioms# -> outcome-ok 0 0 2 }T
\ Equal: one type and one list of the theorems declared together.
: thm-with ( all -- cinfo ) >r s" hidT" nm none A cval s" hidA" cst r> thm-val 2 cinfo-new ;
\ What the file saw of an import beside the private part's: theorems of equal type, of
\ another type, and a theorem beside an axiom of its type.
T{ s" hidT" one thm-with s" hidT" one thm-with agrees?
   s" hidT" A s" x" cst thm ci s" hidT" prop s" x" cst thm ci agrees?
   s" hidT" A s" x" cst thm ci s" hidT" A 0 ax ci agrees? -> true false false }T
T{ s" hidT" one thm-with s" hidT" one thm-with same-theorem?
   s" hidT" one thm-with s" hidA" one thm-with same-theorem? -> true false }T
\ Two equal theorems in two modules, one of them with a false proof: the name is that of the
\ module where the file sees it.
real-hidT as-hidT  Q 0 md-part s" hidT" A prop thm ci 1 md-part module+  s" t" by-hidT adds
T{ ends s" t" verdict s" t" axioms# -> outcome-ok 0 2 }T
\ Two proofs of one theorem, P's by the axiom hidA and Q's by the axiom cheat: the file rests
\ on that of the object that Lean's environment has, the last read, though its map of the
\ modules' numbers names the first (ADR 0025, B-k). So the axioms are that one's.
: P-hidT+ ( -- ) P main-P a-info ref hidA real-hidT 3 md-part module+ ;
: cheat-proof ( -- cinfo1 cinfo2 ) s" cheat" A 0 ax ci  s" hidT" A s" cheat" cst thm ci ;
: Q-hidT+ ( -- ) Q seen-hidT 1 md-part cheat-proof 2 md-part module+ ;
: rests-on ( -- P's? Q's? ) s" hidA" nm ks-library-of 0<>  s" cheat" nm ks-library-of 0<> ;
: two-proofs ( -- outcome code P's? Q's? )
  s" t" by-hidT adds  ends s" t" verdict rests-on ;
T{ world{ P-hidT+ Q-hidT+ two-proofs -> outcome-ok 0 false true }T
T{ world{ Q-hidT+ P-hidT+ two-proofs -> outcome-ok 0 true false }T
\ A third module has it too, and does not show it: the file has the second's.
: R-hidT+ ( -- ) s" R" nm 0 md-part s" hidR" A 0 ax ci s" hidT" A s" hidR" cst thm ci 2 md-part module+ ;
T{ world{ P-hidT+ Q-hidT+ R-hidT+ two-proofs -> outcome-ok 0 false true }T
T{ world{ Q-hidT+ P-hidT+ R-hidT+ two-proofs -> outcome-ok 0 true false }T
\ In two modules the file does not see: refused where the name is used, both named.
real-hidT as-hidT  Q 0 md-part s" hidA" prop A 1 def ci 1 md-part module+  s" t" by-hidT adds  fine adds
T{ ends s" t" verdict s" t" s" two constants named 'hidA', in P and Q" why? s" fine" verdict
   -> outcome-ok 2 true 0 }T

\ ---- A module that Lean left out: read when a hidden constant is in none of the others.
: hidD ( -- cinfo ) s" hidD" type0 s" A" cst 1 def ci ;
\ (Both parts name the same imports, as Lean writes them.)
: P-over-Plain ( main-consts private-consts -- )
  {: main private :}  s" Plain" nm import-of 1 exprs {: i :}
  P i counted main 1 md-of  i private 1 md-of module+ ;
: left-out ( -- )
  world{ s" hidD" type0 0 ax ci 1 exprs  hidD 1 exprs P-over-Plain
  s" e" type0 s" hidD" cst 1 def adds  fine adds ;
left-out
T{ ends s" e" verdict s" e" axioms# 1 hidden# mp-modules -> outcome-ok 0 0 1 2 }T
\ The module's memory is let go after the session that holds its constants, never before: by
\ recheck-free, and by the check itself when pass 1 had read the module (the body that the
\ file sees of v names A, which is in Plain alone).
lf-rt-private order+
: spoil-read ( -- )
  mp mp-regions @ hd dup region-buffer swap region-size@ heap-spoil ;
previous
: by-plain-A ( -- )
  s" v" type0 s" A" cst 1 def ci {: v :}
  world{ v ref 1 exprs  v ref 1 exprs P-over-Plain  unfollowed
  s" e" type0 s" v" cst 1 def adds-seeing ;
left-out
T{ ends spoil-read recheck-free ks-close heap-spoiled -> outcome-ok 0 }T
by-plain-A
T{ mp-modules spoil-read ends heap-spoiled s" e" verdict -> 2 outcome-ok 0 0 }T
[undefined] by-hand-over [if]   \ (units.fs: the whole file is refused)
\ (Of a file whose left-out module cannot be read, what uses no import is still checked.)
left-out  missing on
T{ ends s" e" verdict s" e" s" no such module" why? s" fine" verdict -> outcome-ok 2 true 0 }T
[then]

\ A name that is two constants' only by that module: refused, both named, whether another name
\ needs the module or not (ADR 0024 R7: the import that uses it can mean either).
: consts ( list -- a ) mk-empty-array swap [: ( a cinfo -- a' ) dup inc array-push ;] list-each ;
: over-Plain ( shared hidD -- ) {: shared d :}
  world{ shared ref s" hidD" type0 0 ax ci with consts  shared d with consts P-over-Plain ;
: P-with-A ( -- )
  none quotient s" A" type0 0 ax ci with  s" hidD" type0 s" gone" cst 1 def ci over-Plain ;
P-with-A  s" e" type0 s" A" cst 1 def adds
T{ ends s" e" verdict s" e" s" two constants named 'A', in P and Plain" why?
   -> outcome-ok 2 true }T
P-with-A  s" e" type0 s" A" cst 1 def adds  s" e2" type0 s" hidD" cst 1 def adds  fine adds
T{ ends s" e" verdict s" e" s" two constants named 'A', in P and Plain" why?
   s" e2" verdict s" e2" s" unknown constant 'gone'" why? s" fine" verdict
   -> outcome-ok 2 true 4 true 0 }T

\ That module read, and no name of two: what was checked stands.
none quotient hidD over-Plain  s" e" type0 s" hidD" cst 1 def adds
T{ ends s" e" verdict 1 hidden# mp-modules -> outcome-ok 0 1 2 }T
\ A constant of the file's that only that module has too (A): found, also when no other name
\ needs the module.
none quotient hidD over-Plain  s" A" type0 0 ax adds
T{ ends s" A" verdict s" A" s" two constants named 'A', in this file and in Plain" why?
   -> outcome-ok 2 true }T
none quotient hidD over-Plain  s" A" type0 0 ax adds  s" e" type0 s" hidD" cst 1 def adds
T{ ends s" A" verdict s" A" s" two constants named 'A', in this file and in Plain" why?
   -> outcome-ok 2 true }T
\ A name looked up in one module: another's than its first; one without it; one without data.
real-hidT as-hidT  Q 0 md-part hidA 1 md-part module+  s" NoData" nm 0 0 box listed+
s" t" by-hidT adds
: found-name ( cinfo true | false -- flag )
  if cinfo-nm s" hidA" nm name-eq 0<> else false then ;
T{ ends  s" hidA" nm 1 mp-find-in found-name  s" hidT" nm 1 mp-find-in  s" hidA" nm 2 mp-find-in
   mp-free mp-modules -> outcome-ok true false false 0 }T

\ ---- Inductive blocks: each checked whole again, with what its constructors use, and refused
\ when the kernel's flags of it are no longer those it was added with.
: arrow ( e1 e2 -- e ) 2>r s" x" nm 2r> 0 expr-mk-forall ;
: N ( -- e ) s" N" cst ;   : M ( -- e ) s" M" cst ;
: ctor-of ( type name-a name-u type-a type-u -- ctor ) nm -rot nm. swap 0 ctor-2 ;
: new-type ( name ctors -- decl )
  type0 swap 0 ctor-3 none list-cons 0 box swap none -rot kind-induct 3 1 ctor-n 3 cells 0 byte ;
\ inductive N : Type | z | s : N -> N    inductive M : Type | mk : N -> N -> M | k : M -> N -> M
: N-block ( -- decl )
  s" N" nm  N s" z" s" N" ctor-of  N N arrow s" s" s" N" ctor-of  list2 new-type ;
: M-block ( -- decl )
  s" M" nm  N N M arrow arrow s" mk" s" M" ctor-of  M N M arrow arrow s" k" s" M" ctor-of
  list2 new-type ;
: blocks ( -- ) hidD over-Plain N-block adds M-block adds  s" e" type0 M 1 def adds ;
none quotient hidD over-Plain unfollowed
T{ kenv' N-block add obj-tag s" N" verdict -> 1 0 }T
none quotient blocks
T{ s" M" verdict ends s" N" verdict s" M" verdict s" e" verdict -> 0 outcome-ok 0 0 0 }T
: val-in-env ( c-addr u -- val )
  nm env @ [: ( name cinfo -- name cinfo | name 0 ) dup cinfo-nm 2 pick name-eq 0= if drop 0 then ;]
  list-first nip cinfo-val ;
: other-flag ( -- ) s" N" val-in-env 6 cells 2dup ctor-get-uint8 0= 1 and ctor-set-uint8 ;
none quotient blocks other-flag
T{ ends s" N" verdict s" M" verdict s" M" s" it uses 'N', which was refused" why?
   -> outcome-ok 1 1 true }T
\ The refusal of a unit names all it declares, itself first, but for the recursors.
: name-text+ ( s name -- s' ) msg-name+ s"  " msg+ ;
: refused-with? ( c-addr u c-addr2 u2 -- flag )   \ the names of the unit's refusal, each and a space
  2swap nm refused-as refusal-names @  s" " msg-new swap ['] name-text+ list-each {: s :}
  s string-text compare 0=  s dec ;
T{ s" M" s" M M.mk M.k " refused-with?  s" N" s" N N.z N.s " refused-with? -> true true }T
\ `init_quot` over an Eq of the imports, which no Environment of Lean's allows: Eq, which the
\ four rest on and no term of `Quot` names, is checked before them.
none eq-ind with eq-refl with eq-rec with hidD over-Plain  4 box adds
T{ ends quot-codes -> outcome-ok 0 0 0 0 }T

\ ---- Unsafe and partial declarations (ADR 0023): checked again as the relaxed ones they
\ are, a mutual declaration whole, and never accepted.
: class ( c-addr u -- class ) nm lf-env-view drop slot-of lf-env-relaxed ;
\ An unsafe block, relaxed whatever its flags, is refused too when they are not the kernel's.
none quotient hidD over-Plain N-block loosened adds
T{ ends s" N" class refusals -> outcome-ok lf-safety-unsafe 0 }T
none quotient hidD over-Plain N-block loosened adds other-flag
T{ ends s" N" s" refused it over the real constants" why? -> outcome-ok true }T
: cst-self ( c-addr u -- decl ) 2dup cst A swap 0 def ;   \ unsafe def T : A := T
: two-parts ( -- decl )   \ mutual partial def p : A := q, q : A := p
  s" p" A s" q" cst 2 def decl-val dup inc  s" q" A s" p" cst 2 def decl-val dup inc
  list2 5 ctor-1 ;
: relaxed-file ( -- )
  real-hidT as-hidT  s" U" A 1 ax adds  s" uf" cst-self adds  two-parts adds
  s" t" by-hidT adds ;
relaxed-file
T{ s" p" class ends s" U" class s" uf" class s" p" class s" q" class s" t" class s" t" verdict
   refusals -> lf-safety-partial outcome-ok lf-safety-unsafe dup lf-safety-partial dup 0 0 0 }T
T{ s" uf" verdict s" p" verdict or 0= -> false }T
\ One that uses another and is no longer unsafe itself: the kernel refuses it.
relaxed-file  s" v" A s" U" cst 0 def adds
: made-safe ( -- ) env @ hd 0 ctor-get 4 cells 1 ctor-set-uint8 ;
made-safe
T{ ends s" v" verdict s" v" s" LeanForth's kernel refused it over the real constants" why?
   -> outcome-ok 1 true }T
\ An import's safe constant that rests on an unsafe or partial one, hidden from the file: what
\ uses it is refused, behind a theorem and behind a body that the file sees.
: withheld-text ( -- c-addr u )
  s" the constant 'bad' is unsafe or partial, and a safe constant uses it" ;
: over-bad ( bad -- )   \ hidT : A := bad in the private part
  {: b :} world{ P main-P a-info ref b s" hidT" A s" bad" cst thm ci 3 md-part module+
  s" t" by-hidT adds ;
: bad-said ( -- outcome code flag ) ends s" t" verdict s" t" withheld-text why? ;
s" bad" A 1 ax ci over-bad                        T{ bad-said -> outcome-ok 4 true }T
s" bad" A s" a" cst 2 def ci over-bad             T{ bad-said -> outcome-ok 4 true }T
\ The axiom that stands for a hidden constant in pass 1 has its mark, as Lean's addDecl gives it.
: axiom-marked? ( cinfo -- flag )   \ dropped
  dup as-axiom swap dec  dup axiom? 0= abort" no axiom"  dup cinfo-unsafe? swap dec ;
: bad-def ( safety -- cinfo ) >r s" bad" A s" a" cst r> def ci ;
: bad-ax ( unsafe -- cinfo ) >r s" bad" A r> ax ci ;
: bad-opaque ( unsafe -- cinfo )
  >r s" bad" nm none A cval s" a" cst none 0 3 1 ctor-n r> kind-opaque 0 flagged
  kind-opaque cinfo-new ;
T{ 0 bad-def axiom-marked? 1 bad-def axiom-marked? 2 bad-def axiom-marked? -> true false true }T
T{ 0 bad-ax axiom-marked? 1 bad-ax axiom-marked? 0 bad-opaque axiom-marked? 1 bad-opaque axiom-marked?
   s" bad" A s" a" cst thm ci axiom-marked? -> false true false true false }T
: bad-type ( unsafe -- cinfo )
  >r s" bad" nm none type0 cval 0 0 s" bad" nm none list-cons none 0 false false ind-new
  r> info-induct 1 flagged info-induct cinfo-new ;
T{ 0 bad-type axiom-marked? 1 bad-type axiom-marked? -> false true }T
1 bad-ax constant b1   2 bad-def constant b2
T{ :noname b1 as-axiom dec ; leaked-by  :noname b2 as-axiom dec ; leaked-by -> 0 0 }T
\ When a body that the file sees uses it, it is a name in pass 1, and pass 2 refuses; the pass that
\ nothing follows refuses it itself, for the same reason.
: seen-over ( bad -- )   \ the file sees e : A := bad, and not bad
  {: b :} s" e" A s" bad" cst 1 def ci {: e :}
  world{ P a-info ref e 2 md-part a-info ref e ref b 3 md-part module+ ;
: over-e-by ( decl c-addr u -- code flag )   \ what pass 1 says of the declaration so named
  2>r env @ inc kenv' swap add dup obj-tag if took hd dup inc env @ list-cons env ! else drop then
  2r> 2dup verdict -rot withheld-text why? ;
: over-e ( -- code flag ) s" t" A s" e" cst thm s" t" over-e-by ;
: e-ends ( bad -- code flag code' )   \ what pass 1 says, and the code after pass 2
  seen-over over-e ends drop s" t" verdict ;
T{ 1 bad-ax e-ends  0 bad-def e-ends  2 bad-def e-ends  1 bad-opaque e-ends  0 bad-ax e-ends
   -> 0 false 4 0 false 4 0 false 4 0 false 4 0 false 0 }T
1 bad-ax seen-over      T{ unfollowed over-e -> 4 true }T
0 bad-def seen-over     T{ unfollowed over-e -> 4 true }T
2 bad-def seen-over     T{ unfollowed over-e -> 4 true }T
1 bad-opaque seen-over  T{ unfollowed over-e -> 4 true }T
0 bad-ax seen-over      T{ unfollowed over-e -> 0 false }T
\ Asked once more, or by an unsafe declaration that does not name it, it is refused the same way.
0 bad-def seen-over  unfollowed
T{ over-e s" t2" A s" e" cst thm s" t2" over-e-by s" t3" A s" e" cst 0 def s" t3" over-e-by
   -> 4 true 4 true 4 true }T
\ The file's own unsafe and partial declarations may use an import's (ADR 0027): checked in
\ both passes, relaxed. The file sees such a constant as an axiom with its mark; the real one
\ is what counts, so a wrong body is found by pass 2.
: a-hidden ( -- cinfo ) s" a" A 0 ax ci ;
: bad-seen ( real -- )   \ the file sees `bad` as an unsafe axiom
  {: b :} world{ P a-info ref 1 bad-ax 2 md-part  a-info ref a-hidden b 3 md-part module+ ;
: u-adds ( decl -- ) s" u" over-e-by 2drop ;
: bad-user ( safety -- ) >r s" u" A s" bad" cst r> def u-adds ;
: u-after ( -- outcome code class refused )   \ (a relaxed slot is rejected: 1)
  ends s" u" verdict s" u" class refusals ;
: takes-bad ( real -- outcome code class refused ) bad-seen 0 bad-user u-after ;
T{ 0 bad-def takes-bad     -> outcome-ok 1 lf-safety-unsafe 0 }T
T{ 2 bad-def takes-bad     -> outcome-ok 1 lf-safety-unsafe 0 }T
T{ 1 bad-ax takes-bad      -> outcome-ok 1 lf-safety-unsafe 0 }T
T{ 1 bad-opaque takes-bad  -> outcome-ok 1 lf-safety-unsafe 0 }T
: wrong-bad ( -- cinfo ) s" bad" A A 0 def ci ;
wrong-bad bad-seen  0 bad-user
T{ s" u" class u-after nip s" u" s" it uses the imported 'bad', which LeanForth's kernel rejected" why?
   -> lf-safety-unsafe outcome-ok 1 1 true }T
\ So for a type as for a value: bad : Type := Prop, and u : bad is an unsafe axiom.
: T-seen ( -- )
  world{ P a-info ref s" bad" type0 1 ax ci 2 md-part
  a-info ref s" bad" type0 prop 0 def ci 2 md-part module+ ;
T-seen  s" u" s" bad" cst 1 ax u-adds
T{ ends s" u" class refusals -> outcome-ok lf-safety-unsafe 0 }T
\ A safe one is refused in pass 1, and so has no place in pass 2; what is beside it goes on.
0 bad-def bad-seen  1 bad-user
T{ s" u" verdict s" u" s" it uses unsafe declaration 'bad'" why? -> 1 true }T
\ An unsafe body that the file sees, over an unsafe constant that it does not see. (Over a
\ hidden partial one a partial body is a limit of the pass that nothing follows: the axiom for it
\ is unsafe.)
: loose-e ( bad safety -- )
  {: b sf :} s" e" A s" bad" cst sf def ci {: e :}
  world{ P a-info ref e 2 md-part a-info ref a-hidden e ref b 4 md-part module+ ;
: u-over-e ( -- ) s" u" A s" e" cst 0 def u-adds ;
T{ 0 bad-def 0 loose-e u-over-e u-after -> outcome-ok 1 lf-safety-unsafe 0 }T
T{ 2 bad-def 0 loose-e u-over-e u-after -> outcome-ok 1 lf-safety-unsafe 0 }T
T{ 2 bad-def 2 loose-e u-over-e u-after -> outcome-ok 1 lf-safety-unsafe 0 }T
T{ 0 bad-def 0 loose-e unfollowed u-over-e s" u" class refusals -> lf-safety-unsafe 0 }T
2 bad-def 2 loose-e unfollowed u-over-e
T{ s" u" verdict s" u" s" it uses the imported 'e', which LeanForth cannot check without the hidden" why?
   -> 2 true }T
\ Behind another constant that the file does not see, whose body pass 1 does not read, it is
\ pass 2 that finds it.
: behind ( -- )   \ e := mid, mid := bad
  s" e" A s" mid" cst 1 def ci {: e :}
  world{ P a-info ref e 2 md-part
  a-info ref e ref s" mid" A s" bad" cst 1 def ci 1 bad-ax 4 md-part module+ ;
behind
T{ over-e bad-said -> 0 false outcome-ok 4 true }T
\ When the file sees both, and no other module has the name, the import is at fault. And one of the
\ file's own that is unsafe is not what an import means that a module's hidden one is right for.
: both-seen ( -- )
  s" e" A s" bad" cst 1 def ci {: e :}
  world{ P a-info ref 1 bad-ax e ref 3 md-part a-info ref 1 bad-ax e 3 md-part module+ ;
both-seen T{ over-e mp-modules -> 4 true 1 }T
: own-and-hidden? ( -- flag ) s" t" s" two constants named 'bad', in this file and in P" why? ;
0 bad-ax seen-over  s" bad" A 1 ax s" bad" over-e-by 2drop
T{ over-e own-and-hidden? -> 2 false true }T
0 bad-ax seen-over  unfollowed  s" bad" A 1 ax s" bad" over-e-by 2drop
T{ over-e own-and-hidden? -> 2 false true }T
\ An import whose bad no module has means the file's, which code of the file put there.
: own-alone ( -- )
  s" e" A s" bad" cst 1 def ci {: e :}
  world{ P a-info ref e ref 2 md-part a-info ref e 2 md-part module+ ;
own-alone  s" bad" A 1 ax s" bad" over-e-by 2drop  T{ over-e -> 4 true }T
\ Two modules have a hidden constant of that name, one of them marked: which one the body
\ means is not known, so the import is not called wrong.
: twice-bad ( cinfo cinfo2 -- )   \ the file sees e : A := bad in P; bad is in Q too
  {: c d :} s" e" A s" bad" cst 1 def ci {: e :}
  world{ s" Q" nm 0 md-part d 1 md-part module+
  P a-info ref e 2 md-part a-info ref e ref c 3 md-part module+ ;
: two-said? ( -- flag ) s" t" s" two constants named 'bad', in Q and P" why? ;
0 bad-ax 1 bad-ax twice-bad  T{ over-e ends s" t" verdict two-said? -> 0 false outcome-ok 2 true }T
0 bad-ax 1 bad-ax twice-bad  unfollowed T{ over-e two-said? -> 2 false true }T
1 bad-ax 0 bad-ax twice-bad  T{ over-e ends s" t" verdict two-said? -> 0 false outcome-ok 2 true }T
\ So too when the other one is in a module that Lean left out (Plain, which has a safe A): it is
\ read before an import is blamed, by pass 2 and by the pass that nothing follows, whether the file
\ sees the marked one or not. Pass 1 reads none: one that the file does not see is a name there, and
\ one that it sees is the marked one, as Lean's Environment has it.
: Q-with-A ( seen? unsafe -- )
  s" A" type0 3 roll ax ci {: seen? a :}
  s" Q" nm  seen? if a ref 1 else 0 then md-part  a 1 md-part module+ ;
: Plain's-A ( v mid|0 -- )   \ P shows v and hides mid
  {: v mid :}  none quotient v with dup inc dup consts
  swap mid ?dup if with then consts P-over-Plain ;
: v-over ( c-addr u -- cinfo ) 2>r s" v" type0 2r> cst 1 def ci ;
: mid-A ( -- cinfo ) s" mid" type0 s" A" cst 1 def ci ;
: over-v ( -- code flag flag )   \ as over-e; and the true reason said
  s" t" type0 s" v" cst 1 def s" t" over-e-by  s" t" s" two constants named 'A', in Q and Plain" why? ;
: marked-A? ( -- flag )
  s" t" s" the constant 'A' is unsafe or partial, and a safe constant uses it" why? ;
: v-refused? ( -- outcome code flag )
  ends s" t" verdict s" t" s" two constants named 'A', in Q and Plain" why? ;
world{ false 1 Q-with-A  s" A" v-over 0 Plain's-A
T{ over-v mp-modules v-refused? marked-A? -> 0 false false 0 outcome-ok 2 true false }T
world{ false 1 Q-with-A  s" A" v-over 0 Plain's-A  unfollowed
T{ over-v marked-A? mp-modules -> 2 false true false 3 }T
world{ true 1 Q-with-A  s" A" v-over 0 Plain's-A
T{ over-v marked-A? mp-modules -> 2 false true false 3 }T
world{ true 1 Q-with-A  s" A" v-over 0 Plain's-A  missing on
T{ over-v marked-A? s" t" s" no such module" why? -> 2 false false false true }T
world{ true 1 Q-with-A  s" A" v-over 0 Plain's-A  unfollowed
T{ over-v marked-A? -> 2 false true false }T
world{ false 1 Q-with-A  s" mid" v-over mid-A Plain's-A
T{ over-v v-refused? marked-A? -> 0 false false outcome-ok 2 true false }T
T{ s" t" s" Lean does not check imports" why? -> false }T   \ this one is not rejected
\ The file's own unsafe declaration that names the one it sees: the refusal is about A, by name.
: own-over-A ( -- code flag )   \ as over-e
  s" t" type0 s" A" cst 0 def s" t" over-e-by ;
: A-said? ( c-addr u -- flag ) 2>r s" t" 2r> why? ;
world{ true 1 Q-with-A  s" A" v-over 0 Plain's-A
T{ own-over-A 2drop s" t" class  ends  s" two constants named 'A', in Q and Plain" A-said?
   -> lf-safety-unsafe outcome-ok true }T
world{ true 1 Q-with-A  s" A" v-over 0 Plain's-A  unfollowed
T{ own-over-A s" it uses the imported 'A': two constants named 'A', in Q and Plain" A-said? -> 2 false true }T
world{ true 1 Q-with-A  s" A" v-over 0 Plain's-A  unfollowed  missing on
T{ own-over-A s" it uses the imported 'A': no such module" A-said? -> 2 false true }T
\ So too when the session is open already, and A is the first name that the reading is asked for.
world{ true 1 Q-with-A  s" A" v-over 0 Plain's-A  fine adds-seeing  unfollowed  missing on
T{ own-over-A s" it uses the imported 'A': no such module" A-said? -> 2 false true }T
\ With a safe A in Q the check that counts refuses it too: v may mean Plain's. So too when the file
\ sees Q's A, and behind another constant.
world{ false 0 Q-with-A  s" A" v-over 0 Plain's-A
T{ over-v v-refused? -> 0 false false outcome-ok 2 true }T
world{ true 0 Q-with-A  s" A" v-over 0 Plain's-A
T{ over-v mp-modules v-refused? -> 0 false false 0 outcome-ok 2 true }T
world{ false 0 Q-with-A  s" mid" v-over mid-A Plain's-A
T{ over-v v-refused? -> 0 false false outcome-ok 2 true }T
\ Pass 1 alone (--trust-imports) refuses it itself, but for what it does not look behind.
world{ false 0 Q-with-A  s" A" v-over 0 Plain's-A  unfollowed
T{ over-v -> 2 false true }T
world{ true 0 Q-with-A  s" A" v-over 0 Plain's-A  unfollowed
T{ over-v -> 2 false true }T
world{ false 0 Q-with-A  s" mid" v-over mid-A Plain's-A  unfollowed
T{ over-v -> 0 false false }T
world{ true 0 Q-with-A  s" A" v-over 0 Plain's-A  unfollowed  missing on
T{ over-v s" t" s" no such module" why? -> 2 false false true }T
\ What the closure refused before is no reason why the modules cannot be read: a type whose
\ constructors are an axiom and a missing name, and after it v over A, which are two.
: odd-type ( -- cinfo )
  s" I" nm none type0 cval 0 0 s" I" nm none list-cons  s" k" nm s" gone" nm list2
  0 false false ind-new  0 info-induct 1 flagged info-induct cinfo-new ;
: I-and-v ( -- )   \ P shows both and k
  none quotient odd-type with s" k" s" I" cst 0 ax ci with s" A" v-over with
  dup consts swap consts P-over-Plain ;
world{ false 1 Q-with-A  I-and-v  unfollowed
T{ s" i" type0 s" I" cst 1 def s" i" over-e-by  over-v mp-modules -> 2 false 2 false true 3 }T
\ A module that cannot be read: which A is meant is not known, so no import is blamed.
world{ false 1 Q-with-A  s" A" v-over 0 Plain's-A  unfollowed  missing on
T{ over-v marked-A? s" t" s" no such module" why?
   -> 2 false false false true }T
\ The same for the next constant that names it, when no module is read any more.
: v-and-mid ( -- )   \ P shows both, each over A
  none quotient s" A" v-over with mid-A with  dup consts swap consts P-over-Plain ;
world{ false 1 Q-with-A  v-and-mid  unfollowed  missing on
T{ over-v  s" t2" type0 s" mid" cst 1 def s" t2" over-e-by
   s" t2" s" the constant 'A' is unsafe or partial, and a safe constant uses it" why?
   -> 2 false false 2 false false }T
[undefined] by-hand-over [if]   \ (units.fs: the whole file is refused)
world{ false 1 Q-with-A  s" mid" v-over mid-A Plain's-A  missing on
T{ over-v ends s" t" verdict s" t" s" no such module" why? marked-A?
   -> 0 false false outcome-ok 2 true false }T
[then]

\ ---- The modules and their regions: a module without data has none; anything else that does
\ not pair is refused, whole.
real-hidT as-hidT  s" NoData" nm 0 0 box listed+  s" t" by-hidT adds
T{ ends s" t" verdict -> outcome-ok 0 }T
[undefined] by-hand-over [if]
: unpaired ( -- outcome flag n )
  s" t" by-hidT adds ends recheck-why ?dup if string-text s" do not pair" search nip nip
  else false then s" t" verdict ;
real-hidT as-hidT  s" NoFile" nm 1 main-P listed+
T{ unpaired -> outcome-invalid true -1 }T
real-hidT as-hidT  s" R" nm 1 main-P listed+  main-P region+
T{ unpaired -> outcome-invalid true -1 }T
real-hidT as-hidT  s" R" nm 1 main-P listed+  7 box region+
T{ unpaired -> outcome-invalid true -1 }T
[then]
\ A file that is not a `module`: one part, all of it seen.
: plain-md ( consts n -- md ) exprs mk-empty-array swap 0 md-of ;
: plain+ ( md -- ) dup inc dup region+ s" L" nm 1 rot listed+ ;
world{ a-info ref hidA real-hidT 3 plain-md dup md-constants swap plain+ ' sees array-each
s" t" by-hidT adds
T{ ends s" t" verdict 0 hidden# -> outcome-ok 0 0 }T
\ Module data whose names and constants are not of one number: nothing is checked.
real-hidT as-hidT  Q 0 md-part main-P dup 1 mk-empty-array ctor-set module+  s" t" by-hidT adds
T{ ends s" t" verdict recheck-why 0<> -> outcome-invalid -1 true }T

: not-rejected? ( code -- flag ) exit-rejected <> ;
