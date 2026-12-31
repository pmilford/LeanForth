\ Unit tests of src/bridge/taken.fs and of session.fs's ks-go-on: which steps of a session a
\ file may take, that the kernel then checks over those alone, and that what was not taken is
\ checked again, here in one process (elab --all does it in a copy).
include support.fs
include env-double.fs
require ../../src/bridge/taken.fs
lf-bridge-private order+
wordlist dup order+ set-current
include base-double.fs

\ The library: a : Prop; p : a (an axiom); q : a := p; r : a := q; s : Prop := a; and, using
\ none of them, z : Prop.
: a. ( -- e ) s" a" cst ;
none quotient
s" a" prop 0 ax ci with  s" p" a. 0 ax ci with
s" q" a. s" p" cst thm ci with  s" r" a. s" q" cst thm ci with
s" s" prop a. 1 def ci with  s" z" prop 0 ax ci with  constant kenv'
: needs ( c-addr u -- ) cst ks-need ;
: library ( -- )
  ks-close kenv' ks-enter throw  s" r" needs s" s" needs s" z" needs  ks-leave ;
: first-of ( c-addr u -- d | -1 ) nm ks-step-before if nip else -1 then ;

variable no-slot   variable asked#   \ the slot that may not be taken; how many were asked
: may? ( d -- flag ) 1 asked# +!  no-slot @ <> ;
\ One file that needs r and s, in two passes; slot d is not to be taken.
: both-needed ( -- ) s" r" needs s" s" needs ;
: first-pass ( d -- )
  no-slot !  0 asked# !  library ks-go-on  kenv' ks-enter throw
  ['] may? taking  false ['] take? ks-closure  both-needed ;
: second-pass ( -- outcome )
  taken-listed ks-set-ready  true ['] take? ks-closure  both-needed cl-outcome outcome-and ;
: file ( d -- outcome ) first-pass second-pass ;
: slots-usable ( -- n ) 0 [: drop 1+ ;] ks-slots-each ;
: usable? ( d -- flag ) false [: ( d flag d' -- d flag' ) 2 pick = or ;] ks-slots-each nip ;
: taken? ( c-addr u -- flag ) first-of usable? ;
: proof ( -- decl ) s" mine" a. s" r" cst thm ;
: added? ( decl -- flag ) >r kenv' ref 0 0 r> 0 box add-decl obj-tag 1 = ;
: known? ( c-addr u -- flag ) nm ks-library-of 0<> ;

\ The base has 7 slots; then a p q r s z.
library
T{ kss-base# lf-input-count -> 7 13 }T
T{ library ks-go-on s" a" first-of s" r" first-of s" z" first-of s" Eq" first-of s" none" first-of
   -> 7 10 12 0 -1 }T
\ Until something is taken only the base may be used, and no name is known.
T{ slots-usable s" a" known? 7 ks-before? 12 ks-before? 13 ks-before? -> 7 false true true false }T

\ All may be taken: r and s, with a, p and q, and not z. Nothing is checked again, each slot was
\ asked once, and a theorem over r is accepted.
T{ -1 file lf-input-count slots-usable asked# @ -> outcome-ok 13 12 5 }T
T{ s" a" taken? s" q" taken? s" r" taken? s" s" taken? s" z" taken? -> true true true true false }T
T{ s" r" known? s" p" known? s" Eq" known? s" z" known? -> true true true false }T
T{ proof added? lf-input-count slots-usable -> true 14 13 }T
\ What the kernel has but the file did not take is checked anew when it is needed after all.
T{ -1 file s" z" needs cl-outcome lf-input-count s" z" first-of usable? 13 usable? -> outcome-ok outcome-ok 14 false true }T
\ q may not be taken: neither may r, that rests on it; a, p and s are. Both are checked again.
T{ 9 file lf-input-count s" p" taken? s" s" taken? s" q" taken? s" r" taken?
   -> outcome-ok 15 true true false false }T
T{ proof added? -> true }T
\ a may not: nothing that names it is; all five are checked again.
T{ 7 file lf-input-count slots-usable -> outcome-ok 18 12 }T
\ r alone may not: s and q are taken still.
T{ 10 file lf-input-count s" q" taken? s" r" taken? -> outcome-ok 14 true false }T
\ The base is one step: refused in one slot, nothing of it, and nothing that uses it.
T{ -1 first-pass base-may?  3 first-pass base-may? -> true false }T
\ After the list no step more is taken, though it may be.
: late ( -- flag )
  -1 no-slot !  library ks-go-on kenv' ks-enter throw  ['] may? taking
  taken-listed  kenv' s" z" nm scan-env take? ;
T{ late -> false }T
\ The first pass writes nothing.
T{ 7 first-pass lf-input-count cl-outcome -> 13 outcome-ok }T
\ In the copy that goes on, a step of the library's kind (z, checked anew) runs no hook: only
\ the library process looks after copies there.
variable hooks
: hooked ( -- ) 1 hooks +! ;
: library-hooked ( -- n )   \ how many steps ran it there
  hooks off  ks-close kenv' ks-enter throw  ['] hooked ks-after!  s" r" needs s" z" needs
  ks-leave hooks @ ;
: z-anew ( -- n )   \ how many slots more
  7 no-slot !  lf-input-count  ks-go-on kenv' ks-enter throw  ['] may? taking  taken-listed
  true ['] take? ks-closure  s" z" needs  lf-input-count swap - ;
T{ library-hooked  z-anew  cl-outcome hooks @ -> 5 1 outcome-ok 5 }T

\ ---- What the kernel looked up for a step, though nothing in it names it, may be taken too,
\ or the step may not: Char.ofNat, for the characters of a literal. (With Char a proposition
\ any two are equal, so `same : "a" = String.ofList [c]` holds.)
: ax. ( n params type -- cinfo ) cval 0 axiom-val 0 decl ci ;
: pre. ( c-addr u c-addr2 u2 -- n ) 2>r nm 2r> nm. ;
: Char' ( -- e ) s" Char" cst ;   : String' ( -- e ) s" String" cst ;
: List-of ( type l -- e ) s" List" nm swap cst1 swap app ;
: u-one ( -- list ) s" u" one ;
: of-c ( -- e )
  s" String" s" ofList" pre. none expr-mk-const
  s" List" s" cons" pre. zero cst1 Char' app s" c" cst app
  s" List" s" nil" pre. zero cst1 Char' app app app ;
: same ( -- cinfo )
  s" same" String' s" a" str-lit of-c zero succ eq-of
  s" Eq" s" refl" pre. zero succ cst1 String' app s" a" str-lit app thm ci ;
none quotient  s" Nat" type0 0 ax ci with  s" Char" prop 0 ax ci with  s" String" type0 0 ax ci with
s" Char" s" ofNat" pre. none s" Nat" cst Char' all ax. with
s" List" nm u-one prop type0 all ax. with
s" List" s" nil" pre. u-one prop 0 bv u List-of all ax. with
s" List" s" cons" pre. u-one prop 0 bv 1 bv u List-of 2 bv u List-of all all all ax. with
s" String" s" ofList" pre. none Char' zero List-of String' all ax. with
s" c" Char' 0 ax ci with  same with constant texts'
: slot-n ( name -- d ) ks-step-before 0= abort" no slot" nip ;
: ofNat# ( -- d ) s" Char" s" ofNat" pre. slot-n ;
: over-texts ( d -- outcome )   \ a file that needs same, and may not take slot d
  no-slot !  ks-go-on texts' ks-enter throw  ['] may? taking  false ['] take? ks-closure
  s" same" needs  taken-listed ks-set-ready  true ['] take? ks-closure
  s" same" needs cl-outcome outcome-and ;
: texts-library ( -- ) ks-close texts' ks-enter throw s" same" needs ks-leave ;
: slot-before ( c-addr u -- d ) ks-go-on nm slot-n texts-library ;
texts-library  s" same" slot-before constant same#
: named-in-same? ( d -- flag ) false same# [: ( d flag d' -- d flag' ) 2 pick = or ;] ks-deps nip ;
: looked-in-same? ( d -- flag ) false same# [: ( d flag d' -- d flag' ) 2 pick = or ;] ks-looked nip ;
ks-go-on ofNat# constant ofNat-slot  texts-library
T{ ofNat-slot named-in-same? ofNat-slot looked-in-same? -> false true }T
T{ -1 over-texts same# usable? ofNat-slot usable? lf-input-count same# - -> outcome-ok true true 1 }T
texts-library
T{ ofNat-slot over-texts same# usable? ofNat-slot usable? lf-input-count same# - -> outcome-ok false false 3 }T
\ A session begun without Eq and the quotient, as a build's is: its base, one definition whose name
\ no file can write, may be used whatever the file says of its slots, and what was taken is used.
none s" a" prop 0 ax ci with  s" p" a. 0 ax ci with  constant bare'
: bare-file ( d -- outcome )
  no-slot !  ks-close bare' ks-enter throw s" p" needs ks-leave
  ks-go-on bare' ks-enter throw  ['] may? taking  false ['] take? ks-closure  s" p" needs
  taken-listed ks-set-ready  true ['] take? ks-closure  s" p" needs cl-outcome outcome-and ;
T{ -1 bare-file ks-own-base? base-may? lf-input-count s" p" taken? -> outcome-ok true true 3 true }T
T{ 0 bare-file base-may? lf-input-count -> outcome-ok true 3 }T
\ Let go twice: no harm.
T{ taking-free taking-free ks-close kss-open? -> false }T
." taken: done" cr bye
