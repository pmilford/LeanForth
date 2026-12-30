\ Unit tests of src/bridge/kept.fs (ADR 0029): which proofs get a row, in which module; what a
\ row then does in a check; a copy's message about them, whole and damaged.
include support.fs
include kept-world.fs
require ../support/store-faults.fs

\ ---- A row: the day, that it is one, the axioms.
T{ 5 100 row-of-day dup row-day swap row-axioms -> 100 5 }T
T{ 0 100 row-of-day row-good?  100 8 lshift row-good?  0 100 row-of-day 8 or row-good?
   1 32 lshift 128 or row-good?  0 0 row-of-day row-good? -> true false false false false }T

\ ---- The modules. X has Eq, idT with a right proof, no with a wrong one; Y imports X and rests
\ on idT, and nope on no; Z imports nothing and rests on X's idT all the same; axT is right by
\ an axiom of its own.
: X ( -- a ) s" X" nm 1 imports-of ;
: X-module ( -- )
  0 imports-of base s" idT" proof1 by array-push s" no" prop by array-push  s" X" module ;
: Y-module ( -- )
  X  s" useT" s" idT" by-name s" nope" s" no" by-name 2 exprs  s" Y" module ;
: Z-module ( -- ) 0 imports-of s" zT" s" idT" by-name 1 exprs s" Z" module ;
: A-module ( -- )
  X  s" axA" PP 0 ax ci  s" axT" s" axA" by-name  2 exprs  s" AA" module ;
: all-modules ( -- flag ) index-begun X-module Y-module Z-module A-module index-ended ;
: everything ( -- imports ) s" X" nm s" Y" nm s" Z" nm s" AA" nm 4 imports-of ;
\ An expression that uses the constants named, each once.
: use2 ( c-addr u c-addr' u' -- e ) 2>r cst 2r> cst app ;

T{ all-modules  mp-modules  kept-any? -> true 4 false }T
\ Each module has a key, and no two the same.
: same-key? ( m m' -- flag ) kept-key sha-digest-bytes rot kept-key sha-digest-bytes compare 0= ;
T{ 0 kept-key 0<> 3 kept-key 0<>  0 1 same-key? 0 0 same-key? 1 3 same-key? -> true true false true false }T
\ A module's key changes with that of one it imports: Y over an X with another name.
create key-before sha-digest-bytes allot
: Y-over ( c-addr u -- )   \ Y alone over a module of that name
  2>r index-begun  0 imports-of base 2r@ module
  2r> nm 1 imports-of 0 exprs s" Y" module  index-ended drop  1 kept-key key-before sha-digest-bytes move ;
: Y-key-is? ( c-addr u -- flag )
  s" X" Y-over  key-before sha-digest-bytes pad swap move  Y-over
  key-before sha-digest-bytes pad over compare 0= ;
T{ s" X" Y-key-is?  s" X2" Y-key-is? -> true false }T
\ None for a module that imports one nobody has, nor for one that imports that.
T{ index-begun  s" Nowhere" nm 1 imports-of 0 exprs s" F" module
   s" F" nm 1 imports-of 0 exprs s" G" module  index-ended  0 kept-key 1 kept-key -> true 0 0 }T
\ Odd modules: one that imports two that nobody has, one whose imports are no Array, one
\ without data. None has a key, no constant of theirs has a row, and nothing reaches through.
: odd-modules ( -- )
  index-begun  s" No" nm s" Nor" nm 2 imports-of s" f" proof1 by 1 exprs s" F" module
  0 box s" g" proof1 by 1 exprs s" G" module  s" H" nm 0 mp-known
  s" F" nm s" G" nm 2 imports-of 0 exprs s" J" module  index-ended drop ;
T{ odd-modules 0 kept-key 1 kept-key 2 kept-key 3 kept-key  2 module-rows#  0 0 150 128 or row-put
   -> 0 0 0 0 0 false }T
T{ odd-modules reach-made  0 0 reaches? 1 1 reaches? 2 2 reaches? 0 1 reaches? 2 3 reaches? kept-any?
   -> true true false false false false }T
\ Which files are a module's, by its data: here three parts; none, of data that no file has.
T{ index-begun  s" RegionFixture" nm s" tests/rt/fixtures/RegionFixture.olean" mk-string file-data
   mp-files-of  no-imports none consts-of 0 md-of mp-files-of -> 0 3 0 0 }T
\ A constant of a module without a key has no home there.
T{ odd-modules 0 0 0 place-of homed-at kp kp-homes slab-live? -> false }T
\ Sums of files that are not the modules' give no keys.
: one-sum ( -- ) no-sums sums-free no-sums sums-begin drop
  s" tests/bridge/kept.fs" 2dup no-sums sums-about  2dup slurp-file no-sums sums+
  no-sums sums-end drop ;
T{ index-begun X-module mp-index-all one-sum no-sums kept-keys -> false }T
T{ index-begun  s" PlainModule" nm s" tests/bridge/fixtures/PlainModule.olean" mk-string file-data drop
   mp-index-all one-sum  no-sums sums# mp-files# =  no-sums kept-keys -> true false }T
\ A file read after the sums has none: the module read from it gets no key, those before do.
: file-module ( name-addr name-u path-addr path-u -- )
  2swap nm dup 2swap mk-string file-data mp-known ;
: plain-file ( -- c-addr u ) s" tests/bridge/fixtures/PlainModule.olean" ;
: plain-summed ( -- )
  no-sums sums-free no-sums sums-begin drop
  plain-file 2dup slurp-file no-sums sums+  no-sums sums-end drop ;
: keyed? ( m -- flag ) kept-key 0<> ;
T{ index-begun  s" PlainModule" plain-file file-module  plain-summed
   s" KeptModule" s" tests/bridge/fixtures/KeptModule.olean" file-module  mp-index-all
   mp-files# no-sums sums# - 0>  no-sums kept-keys  0 keyed? 1 keyed? -> true true true false }T

\ ---- Which proofs get a row. The right ones, at the place that has them and in no other.
: checked-with ( imports e -- flag ) planned  rows-checked rows-taken ;
T{ all-modules drop  s" X" nm s" Y" nm 2 imports-of  s" useT" s" nope" use2 checked-with  kept-any?
   s" idT" day-of-row s" useT" day-of-row s" no" row-of s" nope" row-of -> true true 7 0 7 0 0 0 }T
\ Only theorems: Eq was accepted and has none.
T{ s" Eq" row-of  s" idT" 0 row-in  s" useT" 1 row-in 0<> -> 0 7 8 lshift 128 or true }T
\ So has a definition none, in a module of its own, but the theorem over it.
: D-module ( -- )
  X  s" dd" prop PP 1 def ci  s" useD" s" dd" cst proof1 thm ci  2 exprs  s" D" module ;
T{ index-begun X-module D-module index-ended  s" D" nm 1 imports-of  s" useD" cst checked-with
   s" useD" row-of 0<>  s" dd" nm ks-library-of 0<>  s" dd" row-of -> true true true true 0 }T
\ Z's own imports do not hold what zT rests on: the kernel accepts it here, and there is no row.
\ axT rests on an axiom that is not Lean's: no row either.
T{ all-modules drop  everything s" zT" s" axT" use2 checked-with
   s" zT" nm ks-library-of 0<> s" zT" row-of s" axT" row-of s" idT" row-of 0<> -> true true 0 0 true }T

\ ---- What closed means (K4). An equal theorem of a module that the user's own module does
\ not import does not close it; its own does, though the session took the other's.
: W-module ( -- ) 0 imports-of s" idT" proof1 by 1 exprs s" W" module ;
: V-module ( -- ) s" W" nm 1 imports-of s" v" s" idT" by-name 1 exprs s" V" module ;
T{ index-begun X-module W-module V-module index-ended  s" X" nm s" V" nm 2 imports-of  s" v" cst checked-with
   s" idT" 0 row-in 0<> s" idT" 1 row-in 0<> s" v" 2 row-in 0<> -> true true true true true }T
\ With another proof in W the one that was taken alone has a row, and v only where that is
\ what it rests on: the view finds the later module's.
: W2-module ( -- ) 0 imports-of s" idT" proof2 by 1 exprs s" W" module ;
: one-of-two ( mods -- idT-in-X idT-in-W v )
  >r index-begun X-module W2-module V-module index-ended drop  r> s" v" cst checked-with drop
  s" idT" 0 row-in 0<> s" idT" 1 row-in 0<> s" v" 2 row-in 0<> ;
T{ s" X" nm s" V" nm 2 imports-of one-of-two -> false true true }T
T{ s" V" nm s" X" nm 2 imports-of one-of-two -> true false false }T
\ Two proofs of which the view sees one: nothing is missing though neither has a row.
: seen-alone ( imports -- flag )
  index-begun X-module W2-module V-module index-ended drop  mp-view drop kept-doubles? ;
T{ s" X" nm 1 imports-of seen-alone  s" X" nm s" V" nm 2 imports-of seen-alone -> true false }T
\ A block: its theorem's row needs every member at home in the module.
: Unit ( -- e ) s" Unit" cst ;   : Unit.mk ( -- n ) s" Unit" nm s" mk" nm. ;
: mk' ( -- e ) Unit.mk none expr-mk-const ;
: Unit-ind ( -- cinfo ) s" Unit" nm none type0 0 0 Unit.mk 0 box list-cons induct ;
: Unit-ctor ( -- cinfo ) Unit.mk none Unit s" Unit" nm 0 0 ctor ;
: motive ( -- e ) Unit u sort all ;
: Unit-rec ( -- cinfo )
  s" Unit" nm s" rec" nm. s" u" one  motive 0 bv mk' app Unit 2 bv 0 bv app all all all
  s" Unit" nm 0 0  Unit.mk 0 motive 0 bv mk' app 0 bv lam lam rule 0 recursor ;
: Unit-T ( -- e ) Unit PP all ;                      \ Unit -> PP
: unitT ( -- cinfo ) s" unitT" Unit-T Unit prop 0 bv 0 bv lam lam lam thm ci ;
: B-module ( -- ) X  Unit-ind Unit-ctor Unit-rec unitT 4 exprs s" B" module ;
: Bless-module ( -- ) X  unitT 1 exprs s" C" module ;   \ the block is not among its imports
T{ index-begun X-module B-module index-ended  s" B" nm 1 imports-of s" unitT" cst checked-with  s" unitT" row-of 0<>
   -> true true true }T
T{ index-begun X-module B-module Bless-module index-ended
   s" B" nm s" C" nm 2 imports-of s" unitT" cst checked-with
   s" unitT" 1 row-in 0<> s" unitT" 2 row-in 0<> -> true true true false }T
\ Two modules with the very same type and other objects for its constructor: a file that
\ imports one gives no row to the other, and one that imports both gets no row.
: two-ctors ( -- )
  Unit-ind {: i :}  i inc  index-begun X-module
  X  i Unit-ctor Unit-rec unitT 4 exprs s" B" module
  X  i Unit-ctor Unit-rec unitT 4 exprs s" C" module  index-ended drop ;
T{ two-ctors  s" B" nm 1 imports-of s" unitT" cst checked-with
   s" unitT" 1 row-in 0<> s" unitT" 2 row-in 0<> -> true true false }T
T{ two-ctors  s" B" nm s" C" nm 2 imports-of s" unitT" cst checked-with
   s" unitT" 1 row-in s" unitT" 2 row-in  s" unitT" nm ks-library-of -> true 0 0 0 }T

\ ---- A row in use. A theorem with one goes to the kernel by its statement, what only its
\ proof needs is not asked for, and a row made then says what the first one said.
: with-rows ( -- )   \ X's idT has a row, Y's useT has none
  all-modules drop  X s" idT" cst checked-with drop  session-anew  kept-on ;
: stated-of? ( c-addr u -- flag )   \ -1 given by its statement, 0 checked, 1 no slot
  nm ks-library-of dup 0= if drop 1 exit then  1 [: ( cinfo x d -- cinfo x' )
    2 pick over ks-owner = if nip ks-stated? else drop then ;] ks-slots-each nip ;
: slots ( -- n ) lf-input-count kss-base# - ;
T{ with-rows kept-on? kept-any? -> true true }T
T{ everything s" useT" cst checked-with  s" idT" stated-of? s" useT" stated-of?  s" useT" day-of-row
   -> true true false 7 0 }T
T{ session-anew  everything s" useT" cst planned slots s" idT" nm ks-library-of -> true 1 0 }T
\ (Of a library's session it is counted apart.)
T{ session-anew  everything s" useT" cst planned library-stated#  s" a reason" kept-off
   session-anew  everything s" useT" cst planned library-stated#  kept-on -> true 1 true 0 }T
\ Without a row in use (kept-off) it is checked again, and there is no second row for it.
T{ session-anew  s" a reason" kept-off  everything s" useT" cst planned  s" idT" stated-of?  kept-on?
   kept-why s" a reason" compare -> true 0 false 0 }T
\ In use again: no reason is told any more.
T{ session-anew  s" a reason" kept-off  kept-on  kept-on? kept-why nip -> true 0 }T
\ And checked again its row stays as it was made, with that day.
T{ with-rows  8 kept-day!  s" a reason" kept-off  everything s" useT" cst checked-with
   s" idT" day-of-row s" useT" day-of-row -> true 7 0 8 0 }T
\ The proof that is wanted, and those that it rests on, are given whole.
: place-of-name ( c-addr u -- u' ) 0 -rot nm [: ( x cinfo place -- x' ) nip nip unbox ;] mp-seen-each ;
: all-rows ( -- )   \ idT and useT have one
  with-rows  everything s" useT" cst checked-with drop  session-anew ;
T{ all-rows everything s" useT" cst planned  s" useT" stated-of? s" idT" stated-of? kept-whole#
   -> true -1 1 0 }T
T{ session-anew  s" useT" place-of-name kept-whole  kept-whole#
   everything s" useT" cst planned  s" useT" stated-of? s" idT" stated-of? -> 2 true 0 0 }T

\ ---- A library's slot of another file's view. It was made from X's idT; a file that has
\ W's, an equal theorem, is told W's row; with none, or with another proof there, nothing is
\ known, which is not "no axioms".
: slot-of ( c-addr u -- d )
  nm ks-library-of  -1 [: ( c d x -- c d' ) dup ks-owner 3 pick = if nip else drop then ;]
  ks-slots-each nip ;
: two-views ( row W-xt -- )
  session-anew  index-begun X-module execute V-module index-ended drop  {: r :}
  0 module-rows# 2 - 0 1 20 row-of-day row-put drop
  1 module-rows# 1- 1 r row-put drop  kept-on
  s" X" nm 1 imports-of s" idT" cst planned drop  s" V" nm 1 imports-of mp-view drop ;
: idT-row ( -- row axioms ) s" idT" slot-of dup slot-row 0 rot slot-axioms ;
T{ 5 30 row-of-day ' W-module two-views  s" idT" stated-of? idT-row -> -1 5 30 row-of-day 5 }T
T{ 0 ' W-module two-views  s" idT" stated-of? idT-row -> -1 0 other-axiom }T
T{ 5 30 row-of-day ' W2-module two-views  s" idT" stated-of? idT-row -> -1 0 other-axiom }T
T{ lf-input-count slot-row -> 0 }T

\ ---- A copy's message, heard by another table of the same modules.
/slab context-record: told
: told$ ( -- c-addr u ) told slab-data ;
: message ( -- ) told slab-free  1 dup slab-limit-max told slab-init throw
  told rows-told  s" the report" told slab-append throw ;
: rows-anew ( -- ) no-sums kept-keys drop ;   \ the same keys, no rows
: heard ( c-addr u -- c-addr u -1 | 0 ) rows-heard ;
: rows-back? ( -- flag ) s" idT" row-of 0<> s" useT" row-of 0<> and ;
: told-rows ( -- )
  all-modules drop  everything s" useT" cst planned drop rows-checked  message  rows-anew ;
: the-report? ( c-addr u flag -- flag ) >r s" the report" compare 0= r> and ;
T{ told-rows kept-any?  told$ heard the-report? rows-back? asked-any? -> false true true false }T
\ Cut off anywhere in its first part it is malformed, and so with a count that is too big.
: cut-refused? ( -- flag )
  true told$ nip s" the report" nip - 0 ?do
    rows-anew told$ drop i heard if 2drop drop false then loop ;
T{ told-rows cut-refused? -> true }T
: with-cell ( x k -- flag )   \ the message with x as its k-th cell
  told-rows  cells told$ drop + !  told$ heard dup if nip nip then ;
T{ -1 0 with-cell  1000 0 with-cell  -1 1 with-cell  1000 1 with-cell -> false false false false }T
\ A place that is none, or a row that is none: refused.
T{ -1 3 with-cell  max-n 3 with-cell  1 4 with-cell  0 4 with-cell -> false false false false }T
\ Places asked for, and that there are more.
: asked-message ( more -- )
  told slab-free  1 dup slab-limit-max told slab-init throw
  told 0 cell+put 1 cell+put swap cell+put s" idT" place-of-name cell+put drop ;
T{ with-rows  false asked-message told$ heard nip nip  asked-any? asked-all? asked-places nip
   -> true true true 1 }T
T{ asked-places drop @ s" idT" place-of-name = -> true }T
T{ true asked-message told$ heard nip nip  asked-any? asked-all? -> true true false }T

\ ---- A proof that the kernel needs (K6). Bx : Prop with Bx.mk : PP -> Bx; thmB := Bx.mk idT;
\ useB : PP := (fun x : (Bx.rec (fun _ => Prop) (fun _ => PP) thmB) => x) idT, whose type
\ the kernel can only compute from thmB's proof.
: Bx ( -- e ) s" Bx" cst ;   : Bx.mk ( -- n ) s" Bx" nm s" mk" nm. ;
: boxed ( e -- e' ) Bx.mk none expr-mk-const swap app ;
: Bx-ind ( -- cinfo ) s" Bx" nm none prop 0 0 Bx.mk 0 box list-cons induct ;
: Bx-ctor ( -- cinfo ) Bx.mk none PP Bx all s" Bx" nm 0 1 ctor ;
: Bx-motive ( -- e ) Bx u sort all ;   : Bx-minor ( -- e ) PP 1 bv 0 bv boxed app all ;
: Bx-rec ( -- cinfo )
  s" Bx" nm s" rec" nm. s" u" one  Bx-motive Bx-minor Bx 2 bv 0 bv app all all all
  s" Bx" nm 0 0  Bx.mk 1 Bx-motive Bx-minor PP 1 bv 0 bv app lam lam lam rule 0 recursor ;
: thmB ( -- cinfo ) s" thmB" Bx s" idT" cst boxed thm ci ;
: from-thmB ( -- e )
  s" Bx" nm s" rec" nm. zero succ 0 box list-cons expr-mk-const
  Bx prop lam app  PP PP lam app  s" thmB" cst app ;
: useB ( -- cinfo ) s" useB" PP from-thmB 0 bv lam s" idT" cst app thm ci ;
: needing ( -- )   \ thmB has a row, useB none
  index-begun X-module  X Bx-ind Bx-ctor Bx-rec thmB 4 exprs s" B" module
  s" B" nm 1 imports-of useB 1 exprs s" U" module  index-ended drop
  s" B" nm 1 imports-of s" thmB" cst checked-with drop  session-anew  kept-on ;
: useB-planned ( -- ) s" U" nm 1 imports-of s" useB" cst planned drop ;
: useB-there? ( -- flag ) s" useB" nm ks-library-of 0<> ;
T{ needing useB-planned  s" thmB" row-of 0<> s" thmB" stated-of? useB-there? -> true -1 false }T
\ The copy says which proof it was, and with it the second look accepts.
T{ message asked-any? asked-all? asked-places nip asked-places drop @ s" thmB" place-of-name =
   -> true true 1 true }T
T{ session-anew  s" thmB" place-of-name kept-whole  useB-planned s" thmB" stated-of? useB-there?
   message asked-any? -> 0 true false }T
\ More proofs asked for than the kernel notes: then not all are known. (The one that it asked
\ for, whose name's number is still noted, stands for as many as there is room for.)
: crowded ( -- )
  0 lf-whnf-asked@  lf-whnf-asked-most 0 do dup i lf-whnf-asked-at ! loop drop
  lf-whnf-asked-most 1+ lf-whnf-state lf-whnfrec-asked ! ;
T{ needing useB-planned crowded asked-noted message  asked-any? asked-all? asked-places nip
   -> true false 1 }T
\ A name asked for twice is said once; one whose constant has no row is not said at all.
T{ needing useB-planned  s" thmB" nm asked-note  message asked-places nip -> 1 }T
T{ asked-none s" useB" nm name-asked kp kp-asked slab-count  s" thmB" nm name-asked kp kp-asked slab-count
   -> 0 1 }T
\ The note itself: each number once, as many as there is room for, and that there were more.
: asked-70 ( -- ) lf-whnf-asked-none 70 0 do i 100 + dup lf-whnf-asked+ lf-whnf-asked+ loop ;
T{ asked-70 lf-whnf-asked# lf-whnf-asked-most -  0 lf-whnf-asked@  lf-whnf-asked-most 1- lf-whnf-asked@
   -> 1 100 163 }T
T{ lf-whnf-asked-none 5 lf-whnf-asked+ 6 lf-whnf-asked+ 5 lf-whnf-asked+ lf-whnf-asked# -> 2 }T

\ ---- What is not made: no session, a broken one, one that assumed an import, no keys.
T{ all-modules rows-checked kp kp-new slab-count -> true 0 }T
kept-gone
T{ rows-checked  message told$ nip  3 cells s" the report" nip + -> 3 cells 10 + dup }T
T{ kept-on? -> false }T
\ A process that goes on: what it accepted itself has rows, used from now on, and none is
\ left to hand over. (Without a theorem accepted there is none, and rows stay unused.)
T{ all-modules drop session-anew rows-kept-here kept-on? kept-any? -> false false }T
T{ X s" idT" cst planned rows-kept-here  kept-on? kept-any? kp kp-new slab-count
   -> true true true 0 }T
\ Nor for what the session cannot vouch for: a theorem whose axioms cannot be told, one that
\ was not accepted, one that no module's constant stands for. (Slot 7 is idT, of module 0;
\ a use within its own block says nothing.)
: checked-again ( -- flag ) all-modules drop  s" X" nm 1 imports-of s" idT" cst checked-with ;
T{ checked-again  7 0 true 7 member-asked  7 0 true 7 use-asked -> true 7 0 true 7 0 true }T
\ What the kernel holds broken after the check: no row, not one that says "no axioms".
\ Broken after the view, a slot that uses an axiom has an unknown one.
: rows-of-broken ( -- code n )
  kp kp-new slab-count  term-seal-flip ['] rows-checked catch term-seal-flip
  kp kp-new slab-count rot - ;
T{ all-modules drop  s" X" nm 1 imports-of s" idT" cst planned  rows-of-broken -> true 0 0 }T
: axioms-of-broken ( d -- bits bits' )
  lf-env-view drop  0 over slot-axioms swap
  lf-env lf-env-pool seal-flip  0 swap ['] slot-axioms catch throw  lf-env lf-env-pool seal-flip ;
T{ 7 axioms-of-broken -> 0 other-axiom }T
\ A sound one has its row.
: ready ( -- ) all-modules drop  s" X" nm 1 imports-of s" idT" cst planned drop ;
: rows-made ( -- code n ) rows-none ['] rows-checked catch  kp kp-new slab-count ;
T{ ready rows-made -> 0 1 }T
[defined] replace-word [if]
: untold ( d -- 0 outcome ) drop 0 outcome-invalid ;
' untold ' lf-env-axioms replace-word
: axA-slot ( -- d )
  s" axA" nm ks-library-of  -1 [: ( c d x -- c d' ) dup ks-owner 3 pick = if nip else drop then ;]
  ks-slots-each nip ;
T{ all-modules drop s" AA" nm 1 imports-of s" axT" cst checked-with  0 axA-slot slot-axioms
   -> true other-axiom }T
: never ( d -- false ) drop false ;
' never ' ks-accepted? replace-word
T{ checked-again drop 7 0 true 7 member-asked -> 7 0 false }T
' never ' slot-object replace-word
T{ 0 7 same-there?  checked-again kept-any? -> false true false }T
T{ checked-again rows-possible? -> true true }T
\ Without a view of the slots none, though the session is in order: a THROW.
: unseen ( -- outcome ) outcome-invalid ;
' unseen ' lf-env-view replace-word
T{ rows-made -> unreadable 0 }T
\ Nor in a session that took an import on trust.
: one-assumed ( -- n ) 1 ;
' one-assumed ' ks-assumed# replace-word
T{ rows-possible? -> false }T
[then]
library-close
cr .( tests/bridge/kept.fs: all tests passed) cr bye
