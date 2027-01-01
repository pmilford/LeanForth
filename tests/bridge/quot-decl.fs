\ Unit tests of `init_quot` in the add path (docs/adr/0037-quotient-in-the-session.md):
\ src/bridge/quot-decl.fs's constants, the audit of Lean's own rules in add-decl.fs, the
\ four steps of session.fs, all or none, and the quotient as library steps of a session that
\ was opened without it. What pinned Lean says in the same cases: tests/kernel-calls.
include ../support/heap-watch.fs
include support.fs
include env-double.fs

lf-bridge-private order+
wordlist dup order+ set-current   \ the test's own names first
include base-double.fs

\ ---- The constants: those of base-double.fs up to binder names, which are quot.cpp's.
: made ( k -- cinfo ) quot-infos swap array-uget-borrowed ;
: same-constant? ( cinfo k -- flag )
  made {: a b :}  a cinfo-val b cinfo-val {: x y :}
  a cinfo-shaped? b cinfo-shaped? and  x quot-kind y quot-kind = and
  x val-name y val-name name-eq 0<> and  x val-params y val-params ['] name-eq lists= and
  x val-type y val-type expr-eqv 0<> and ;
T{ quot-type 0 same-constant? quot-mk 1 same-constant? quot-lift 2 same-constant?
   quot-ind 3 same-constant? -> true true true true }T
: binders ( e -- s )   \ each outer binder's name and kind
  s" " msg-new swap [: ( s pi -- s' )
    tuck binding-name msg-name+ swap binding-info msg-u+ s"  " msg+ ;] foralls-each ;
: binders? ( k c-addr u -- flag )
  rot made cinfo-val val-type binders string-text compare 0= ;
T{ 0 s" α1 r0 " binders? 1 s" α1 r0 a0 " binders? 2 s" α1 r1 β1 f0 a0 a0 " binders?
   3 s" α1 r1 β1 mk0 q0 " binders? -> true true true true }T
T{ zero eq-type binders string-text s" α1 a0 a0 " compare
   zero eq-refl-type binders string-text s" α1 a0 " compare -> 0 0 }T
T{ quot-names list-length quot-names tl tl hd s" lift" Quot. name-eq -> 4 1 }T

\ ---- The add. e: an Environment with Lean's Eq, which starts without the quotient.
none eq-ind with eq-refl with eq-rec with constant e
: init ( kenv -- r ) ref 4 box add ;
: has? ( kenv c-addr u -- flag ) dotted tuck scan-env 0<> swap dec ;
: four ( kenv -- n )   \ how many of the quotient's names it has
  0 4 0 do over i quot-texts texts-at has? if 1+ then loop nip ;
: last-code ( -- code lean? ) refusals 1- refusal@ dup refusal-code @ swap refusal-lean? ;
T{ e init took constant e' e' four e' quot-marked? kss-base# lf-input-count -> 4 true 1 8 }T
\ Each has a slot of its own, accepted, that is the very object in Lean's map.
: slot-of ( k -- d ) 4 + ;
: slot-owns? ( k -- flag )
  dup slot-of ks-owner swap quot-texts texts-at dotted e' swap scan-env = ;
T{ 0 slot-owns? 1 slot-owns? 2 slot-owns? 3 slot-owns? -> true true true true }T
T{ 4 slot-of 1- ks-library? 0 slot-of ks-library? 3 ks-library? -> false false true }T
\ Said again it changes nothing, and asks the kernel nothing.
T{ e' init took e' = ks-steps# e' init took drop ks-steps# = -> true true }T
\ A theorem by its reduction: Quot.lift f h (Quot.mk r a) = f a, here with f the identity on
\ Prop, which the kernel must reduce to see that a proof of A proves it.
: never ( -- e ) prop prop A lam lam ;
: lift-at ( h a -- e ) {: h a :}
  s" lift" Quot. zero succ zero succ list2 expr-mk-const
  prop app  never app  prop app  prop 0 bv lam app  h app
  s" mk" Quot. zero succ cst1 prop app never app a app app ;
: kept ( -- type )   \ (a b : Prop) -> r a b -> a = b, by an axiom h0
  prop prop A  s" Eq" nm zero succ cst1 prop app 2 bv app 1 bv app  all all all ;
: h0 ( -- decl ) s" h0" kept 0 ax ;
: lifted ( -- decl ) s" l" s" h0" cst A lift-at s" a" cst thm ;
: with-h0 ( kenv -- kenv' ) ref ax-A add took s" a" A 0 ax add took h0 add took ;
T{ e' with-h0 lifted add obj-tag -> 1 }T
\ Before `init_quot` there is no such constant (unknownConstant).
T{ e ref lifted add exc# -> 0 }T

\ ---- Two branches, each with its own.
T{ e init took dup four swap e' = -> 4 false }T

\ ---- What Lean refuses, in its order and words (quot.cpp 19-56).
: refused? ( kenv c-addr u -- flag )   \ by a rule of Lean's
  2>r init 2r> says?  last-code swap exit-rejected = and and ;
: wrong-eq? ( kenv c-addr u -- flag )
  s" failed to initialize quot module, " msg-new -rot msg+ string-text refused? ;
T{ none init exc# last-code -> 0 exit-rejected true }T
T{ none quot-type with init exc# -> 0 }T
: eq-axiom ( -- cinfo ) s" Eq" u sort rel all 0 ax ci ;
T{ none eq-axiom with s" environment does not have 'Eq' type" wrong-eq? -> true }T
: eq-with ( params type ctors -- cinfo )
  {: ps t cs :} s" Eq" nm ps t 2 1 cs induct ;
: eq-exc-of ( kenv -- exc | 0 )   \ the audit of Eq alone
  kd kd-kenv !  s" Eq" nm find+ eq-exc  0 kd kd-kenv ! ;
: refl-names ( -- list ) Eq.refl 0 box list-cons ;
: eq-as ( -- type ) u sort rel all ;
: over ( cinfo -- kenv ) none swap with eq-refl with eq-rec with ;
T{ u-v eq-as refl-names eq-with over
   s" unexpected number of universe params at 'Eq' type" wrong-eq? -> true }T
T{ none eq-as refl-names eq-with over
   s" unexpected number of universe params at 'Eq' type" wrong-eq? -> true }T
T{ s" u" one eq-as Eq.refl Eq.refl list2 eq-with over
   s" unexpected number of constructors for 'Eq' type" wrong-eq? -> true }T
T{ s" u" one eq-as none eq-with over
   s" unexpected number of constructors for 'Eq' type" wrong-eq? -> true }T
T{ s" u" one u succ sort rel all refl-names eq-with over
   s" 'Eq' has an expected type" wrong-eq? -> true }T
\ Metadata counts; binder names and kinds (base-double.fs has others) and the parameter's
\ name do not.
T{ s" u" one 0 box u sort expr-mk-mdata rel all refl-names eq-with over
   s" 'Eq' has an expected type" wrong-eq? -> true }T
: renamed-eq ( -- cinfo ) s" w" one s" w" param eq-type refl-names eq-with ;
: renamed-refl ( -- cinfo ) Eq.refl s" w" one s" w" param eq-refl-type s" Eq" nm 2 0 ctor ;
T{ none renamed-eq with renamed-refl with eq-exc-of -> 0 }T
\ Nor does the constructor's name: it is the one that Eq names.
: other-refl ( -- cinfo ) s" other" nm s" u" one s" u" param eq-refl-type s" Eq" nm 2 0 ctor ;
: renamed-refl-eq ( -- cinfo ) s" u" one eq-as s" other" nm 0 box list-cons eq-with ;
T{ none renamed-refl-eq with other-refl with eq-exc-of -> 0 }T
: refl-as ( type -- cinfo ) Eq.refl s" u" one rot s" Eq" nm 2 0 ctor ;
: over-refl ( cinfo -- kenv ) none eq-ind with swap with eq-rec with ;
T{ u sort 0 bv 1 bv 1 bv 0 bv u eq-of all all refl-as over-refl
   s" unexpected type for 'Eq' type constructor" wrong-eq? -> true }T
T{ none eq-ind with init exc# -> 0 }T   \ unknownConstant of the constructor
\ A constructor without a universe parameter, which only Lean code can put there.
T{ Eq.refl none prop s" Eq" nm 2 0 ctor over-refl
   s" unexpected type for 'Eq' type constructor" wrong-eq? -> true }T
\ What is no constant's object at all.
: shapeless ( -- cinfo ) eq-ind dup 0 ctor-get 6 cells 7 ctor-set-uint8 ;
T{ shapeless over s" environment does not have 'Eq' type" wrong-eq? -> true }T
\ Each of the four names taken, in Lean's order: alreadyDeclared, with that name.
: named-axiom ( k -- cinfo )
  quot-texts texts-at dotted none prop cval 0 axiom-val 0 cinfo-new ;
: declared-name? ( kenv k -- flag )
  >r init dup exc# 1 = swap 0 ctor-get 1 ctor-get r> quot-texts texts-at dotted name-eq 0<> and ;
T{ e ref 0 named-axiom with 0 declared-name?  e ref 1 named-axiom with 1 declared-name?
   e ref 2 named-axiom with 2 declared-name?  e ref 3 named-axiom with 3 declared-name?
   -> true true true true }T
T{ e ref 3 named-axiom with 1 named-axiom with 1 declared-name? -> true }T
\ The flag of an Environment that has it is believed: nothing is added.
T{ none quot-mark swap list-cons dup init took = -> true }T
\ Eq unsafe: LeanForth's own limit, status 2, where Lean accepts.
: unsafe-eq ( -- cinfo ) eq-ind dup 0 ctor-get 6 cells 1+ 1 ctor-set-uint8 ;
T{ unsafe-eq over init s" over an unsafe 'Eq' is not supported" says? last-code
   -> true exit-undecided false }T
\ An import's Eq that the kernel refuses (its recursor without the K rule).
: odd-rec ( -- cinfo ) eq-rec dup 0 ctor-get 7 cells 0 ctor-set-uint8 ;
T{ ks-close none eq-ind with eq-refl with odd-rec with dup init
   s" it uses the imported 'Eq'" says? swap four last-code -> true 0 exit-rejected false }T
ks-close

\ ---- The steps: all four or none, whichever fails.
: run-four ( cinfos fuel -- outcome ) e ks-enter drop ks-need-eq ks-run-quot ks-leave ;
: one-other ( cinfo k -- cinfos )   \ the four, but cinfo in the place of the k-th
  {: c k :} mk-empty-array 4 0 do i k = if c else i made dup inc then array-push loop ;
: owned# ( -- n ) 0 [: ( d cinfo -- ) 2drop 1+ ;] ks-each ;
T{ quot-infos default-fuel run-four owned# ks-slot -> outcome-ok 0 4 }T   \ (no owner before ks-keep)
: wrong-type ( k -- cinfo )   \ accepted by the kernel, with a warning
  {: k :} k made cinfo-val dup val-name counted swap val-params counted type0 cval-new
  k quotv-new info-quot cinfo-new ;
: wrong-at ( k -- outcome ) dup wrong-type swap one-other default-fuel run-four ;
T{ 0 wrong-at 1 wrong-at 2 wrong-at 3 wrong-at
   -> outcome-invalid outcome-invalid outcome-invalid outcome-invalid }T
: axiom-at ( k -- outcome ) dup named-axiom swap one-other default-fuel run-four ok? ;
T{ 1 axiom-at 2 axiom-at 3 axiom-at -> false false false }T
\ One of them twice.
T{ 0 made dup inc 1 one-other default-fuel run-four ok? -> false }T
\ A step that ended relaxed, which the kernel gives no quotient's constant, is none of the
\ four, and the add does not take it for one that stood; nor is one of another slot.
: relaxed-step ( -- outcome ) true ks ks-relaxed ! outcome-unsupported -1 quot-taken ;
T{ relaxed-step ks-relaxed? -> outcome-invalid false }T
T{ outcome-exhausted -1 quot-taken -> outcome-exhausted }T
\ (The set is not grown by it either: a growth that fails would let it go.)
T{ quot-infos default-fuel run-four  ks-warned?  outcome-ok ks-slot 1+ quot-taken
   ks ks-user-set @ 0<> -> outcome-ok false outcome-invalid true }T
\ Each step asks for the slot after the last one: one that the session did not count comes
\ between here, as nothing does today, and the step is none.
: stepped ( k -- outcome ) default-fuel quot-infos rot quot-step ;
: second-step ( n -- outcome )   \ after the first, and with n added to the last slot
  e ks-enter drop ks-need-eq  0 stepped drop  ks ks-last +!  1 stepped  ks-leave ;
T{ 0 second-step  -1 second-step -> outcome-ok outcome-invalid }T
\ A set that cannot grow (by a slot that it holds already) is let go, and says so.
T{ quot-infos default-fuel run-four  ks ks-user-set @ 0<>
   ks-slot 1 ks ks-user-set set-grown  ks ks-user-set @ -> outcome-ok true outcome-invalid 0 }T
\ `init_quot` has no type or value of its own that a search through a declaration's could find.
: found-any ( e -- e ) ;
T{ 4 box kd kd-decl ! ' found-any decl-first  0 box kd kd-decl ! -> 0 }T
\ No fuel for the first; the session goes on after all of these.
T{ quot-infos 0 run-four -> outcome-exhausted }T
T{ e init took four -> 4 }T
\ Every allocation refused in turn, the session open: Lean's memory answer, never one, two
\ or three of them and no slot with an owner; and the next `init_quot` gives four.
variable owned-before
: e-init ( -- r ) owned# owned-before ! e init ;
: four-or-none ( r -- flag )   \ an answer of init
  dup obj-tag if took four 4 = else drop last-code drop exit-limit = owned# owned-before @ <= and then ;
T{ ' e-init ' four-or-none rt-internal-panic heap-throw-sweep swap 0> -> 0 true }T
T{ ks-close ' e-init ' four-or-none rt-internal-panic heap-throw-sweep swap 0> -> 0 true }T
T{ e init took four -> 4 }T
\ Fuel of 0, 1, 2 ...: used up with none of them, until there is enough for four.
: fuelled ( n -- outcome ) quot-infos dup rot run-four swap dec ;
: enough ( -- n )
  owned# owned-before !  0 begin dup fuelled ok? 0= while 1+ repeat ;
T{ enough dup 0> swap 1- fuelled owned# owned-before @ = -> true outcome-exhausted true }T

\ ---- As library steps, in a session opened without the quotient.
ks-close
none quotient constant full
: needs ( kenv c-addr u -- outcome )
  dotted none expr-mk-const swap ks-enter drop ks-need cl-outcome cl-again ks-leave ;
: base-one ( flag -- ) ks-close ks-assumes! none ax-A add drop ;
T{ false base-one full s" Quot.ind" needs kss-base# lf-input-count -> outcome-ok 1 9 }T
\ Its base refused before, they get that outcome.
none eq-ind with eq-refl with odd-rec with
quot-type with quot-mk with quot-lift with quot-ind with constant odd
T{ ks-close odd s" Quot.ind" needs ok? kss-base# -> false 1 }T
\ An import's Quot.lift of another type; an Eq of another form.
none eq-ind with eq-refl with eq-rec with quot-type with quot-mk with
2 wrong-type with quot-ind with constant forged
none u-v eq-as refl-names eq-with with eq-refl with eq-rec with
quot-type with quot-mk with quot-lift with quot-ind with constant other-eq
T{ false base-one forged s" Quot.mk" needs ok?  false base-one other-eq s" Quot" needs ok?
   -> false false }T
\ Over an unsafe Eq, which Lean allows: not supported, and no fault of the import.
none unsafe-eq with eq-refl with eq-rec with
quot-type with quot-mk with quot-lift with quot-ind with constant loose-eq
T{ false base-one loose-eq s" Quot.mk" needs  true base-one loose-eq s" Quot.mk" needs
   -> outcome-unsupported dup }T
\ Imports assumed: these are not (the audit alone would take both), nor is Eq.
T{ true base-one full s" Quot.lift" needs ks-assumed# -> outcome-ok 0 }T
T{ true base-one forged s" Quot.mk" needs ok?  true base-one other-eq s" Quot" needs ok?
   -> false false }T
: assumed-any? ( -- flag ) false lf-input-count 0 do i ks-assumed? or loop ;
T{ true base-one full s" Quot.lift" needs assumed-any? -> outcome-ok false }T
\ `init_quot` itself over an assumed import's Eq is checked as ever.
T{ true base-one e init took four -> 4 }T
ks-close  false ks-assumes!

cr .( bridge/quot-decl: done) cr
bye
