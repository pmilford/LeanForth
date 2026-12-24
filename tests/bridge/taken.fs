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
\ Let go twice: no harm.
T{ taking-free taking-free ks-close kss-open? -> false }T
." taken: done" cr bye
