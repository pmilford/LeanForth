\ Unit tests of src/bridge/module-view.fs: one index over modules made here, and what a view
\ of it finds, beside what module-parts.fs finds when only those modules are read.
include ../support/heap-watch.fs
include support.fs
require ../../src/bridge/recheck.fs
require ../../src/bridge/module-view.fs
lf-bridge-private order+
wordlist dup order+ set-current
include module-double.fs
include base-double.fs
bridge-bind

\ ---- The modules. A: n := Prop, t : Prop-typed theorem; B: another n; C imports A; D imports C
\ and T, which has the theorem t again; E imports B and D; F imports a module nobody has; G
\ imports F; H has a constant under another's name.
: imports-of ( mod1 .. modn n -- a )
  exprs mk-empty-array swap [: ( a mod -- a' ) counted import-of array-push ;] array-each ;
: consts ( c1 .. cn n -- a ) exprs ;
: known ( imports consts c-addr u -- ) 2>r 0 md-of 2r> nm swap mp-known ;
: nam-A ( -- c ) s" n" type0 prop 1 def ci ;
: nam-B ( -- c ) s" n" type0 A 1 def ci ;
: tA ( -- c ) s" t" A s" pA" cst thm ci ;
: tT ( -- c ) s" t" A s" pT" cst thm ci ;
variable clashed   variable clash-at
: clash ( name number -- ) clash-at ! drop 1 clashed +! ;
: no-import ( -- imports ) 0 imports-of ;
: all-known ( -- )
  mp-closure  0 ['] 2drop ['] clash mp-start  0 clashed !
  no-import nam-A tA 2 consts s" A" known
  no-import nam-B 1 consts s" B" known
  s" A" nm 1 imports-of s" c" type0 prop 1 def ci 1 consts s" C" known
  no-import tT 1 consts s" T" known
  s" C" nm s" T" nm 2 imports-of 0 consts s" D" known
  s" B" nm s" D" nm 2 imports-of 0 consts s" E" known
  s" Nowhere" nm 1 imports-of s" f" type0 prop 1 def ci 1 consts s" F" known
  s" F" nm 1 imports-of 0 consts s" G" known

  mk-empty-array s" z" nm array-push  s" y" type0 prop 1 def ci 1 consts
  no-import -rot  mk-empty-array mk-empty-array 0 5 1 alloc-ctor
  4 field! 3 field! 2 field! 1 field! 0 field! 5 cells 0 flag-at s" H" nm swap mp-known ;
: made ( -- ) all-known mp-index-all ;
: view ( mod1 .. modn n -- flag ) 0 clashed !  imports-of mp-view ;
: A? ( c-addr u -- mod ) nm ;
: home-is ( c-addr u -- number ) nm mp-home ;
: found? ( c-addr u -- flag ) nm mp-find dup if nip then ;
: seen# ( c-addr u -- n ) 0 -rot nm [: ( n cinfo place -- n' ) 2drop 1+ ;] mp-seen-each ;

made
T{ mp-modules  s" n" home-is  s" n" seen#  0 mp-sees? -> 9 0 2 true }T   \ no view: all, the first found
\ A module's imports and what they reach, by whatever way.
T{ s" A" nm 1 view  s" n" home-is s" t" home-is s" c" found?  clashed @ -> true 0 0 false 0 }T
T{ s" B" nm 1 view  s" n" home-is s" t" found?  s" n" seen# -> true 1 false 1 }T
T{ s" C" nm 1 view  s" n" home-is s" c" home-is  1 mp-sees? 2 mp-sees? -> true 0 2 false true }T
\ Two equal theorems: the one that mp-read reads last, by the order of the imports, whatever
\ their order in the index (review of 2026-12-24, point 3b); both are seen, no clash.
T{ s" A" nm s" T" nm 2 view  s" t" home-is  s" T" nm s" A" nm 2 view  s" t" home-is
   -> true 3 true 0 }T
T{ s" D" nm 1 view  s" t" home-is s" t" seen#  clashed @ -> true 3 2 0 }T
\ Two others of one name: told once, with one of their modules.
T{ s" E" nm 1 view  s" n" seen#  clashed @ clash-at @ -> true 2 1 0 }T
T{ s" A" nm s" B" nm 2 view clashed @ -> true 1 }T
\ A module that the view does not have gives nothing, though it is asked for by its number
\ (point 3a).
T{ s" A" nm 1 view  s" n" nm 1 mp-find-in  s" n" nm 0 mp-find-in nip  mp-view-free
   -> true false true }T
made
\ What is in no view: a module nobody has, one that imports it, one that reaches it, one whose
\ constants are refused, and what is no array or no import. Then nothing is found.
T{ s" Nowhere" nm 1 view  s" F" nm 1 view  s" G" nm 1 view  s" H" nm 1 view -> false false false false }T
T{ s" A" nm s" F" nm 2 view  s" n" found? s" t" found? 0 mp-sees? -> false false false false }T
T{ 5 box mp-view  mk-empty-array 5 box array-push mp-view -> false false }T
T{ 0 view s" n" found? -> true false }T
\ A module met twice on the way is gone into once; a name of three modules keeps three
\ places, and is told once in a view however many of them differ.
: three ( -- )
  all-known  no-import s" n" type0 prop 1 def ci tT 2 consts s" I" known
  s" A" nm s" C" nm s" B" nm s" I" nm 4 imports-of 0 consts s" J" known  mp-index-all ;
three
T{ s" J" nm 1 view  s" n" seen# s" t" seen# s" t" home-is  -> true 3 2 9 }T
T{ s" C" nm s" A" nm 2 view s" t" seen# s" n" home-is clashed @ -> true 1 0 0 }T
\ A constant of the main part that the module does not have is refused here too, though
\ module-agrees has asked before.
: main-lacks ( -- )   \ module 0 has n, its main part another name
  made  s" z" type0 prop 1 def ci 1 consts no-import swap 0 md-of dup counted 0 md@ outers! ;
T{ main-lacks 0 mp-main 0 md@ = cl-ok? 0 main-agrees cl-ok? cl-again -> false true false }T
made
\ The view ends: all again; let go: the index of module-parts.fs alone.
T{ mp-many? s" B" nm 1 view mp-view-free  s" n" home-is s" n" seen# mp-many? -> true true 0 1 false }T
\ Without mp-view-free: the index gone, there is no view of it.
made
T{ s" B" nm 1 view mp-many? mp-free mp-many? s" n" nm mp-find 0 mp-sees? -> true true false false true }T
\ ---- Theorems that two modules prove otherwise. Base has the axioms pA and pT, a
\ definition d that rests on pA, and an inductive type I with a constructor whose type names
\ pA. P and Q prove t : A by one of these each, or by a constant that nobody has. (e := A rests on A alone.)
\ J and K are one mutual block, and the constructor of K alone names pT; J.r and J.c show K
\ only as the type that they belong to.
: J-K ( -- list ) s" J" nm s" K" nm list2 ;
: in-block ( cinfo -- cinfo ) dup cinfo-val 3 J-K ctor-set ;
: J-ind ( -- cinfo ) s" J" nm none type0 0 0 0 box induct in-block ;
: K-ind ( -- cinfo )
  s" K" nm none type0 0 0  s" K" nm s" mk" nm. 0 box list-cons induct in-block ;
: K-ctor ( -- cinfo ) s" K" nm s" mk" nm. none  s" K" cst s" pT" cst app  s" K" nm 0 0 ctor ;
: J-rec ( -- cinfo )
  s" Jr" nm none type0 s" K" nm 0 0  s" K" nm s" mk" nm. 0 type0 rule  0 recursor ;
: J-ctor ( -- cinfo ) s" Jc" nm none type0 s" K" nm 0 0 ctor ;
: base-consts ( -- a )
  s" A" prop 0 ax ci  s" pA" A 0 ax ci  s" pT" A 0 ax ci  s" d" A s" pA" cst 1 def ci
  s" I" nm none type0 0 0  s" I" nm s" mk" nm. 0 box list-cons induct
  s" I" nm s" mk" nm. none  s" I" cst s" pA" cst app  s" I" nm 0 0 ctor
  s" e" prop A 1 def ci  J-ind K-ind K-ctor J-rec J-ctor  12 consts ;
: by ( proof-addr proof-u -- cinfo ) cst >r s" t" A r> thm ci ;
: proving ( proof-addr proof-u c-addr u -- )   \ the module c-addr u, whose t is by that
  2>r by  s" Base" nm 1 imports-of swap 1 consts 2r> known ;
: proofs-known ( -- )
  mp-closure 0 ['] 2drop ['] clash mp-start  no-import base-consts s" Base" known ;
: two-by ( addr1 u1 addr2 u2 -- flag )   \ whether the axioms of these two differ
  2>r 2>r proofs-known 2r> s" P" proving 2r> s" Q" proving
  mp-index-all mp-proofs-compared  s" P" nm s" Q" nm 2 view drop mp-two-proofs? ;
T{ s" pA" s" pA" two-by  s" pA" s" pT" two-by  s" pA" s" d" two-by  s" pT" s" d" two-by
   -> false true false true }T
T{ s" pA" s" I" two-by  s" pT" s" I" two-by -> false true }T
\ All that the kernel checks for a constant is looked at: of a type the other types of its
\ block with their constructors, and so of a recursor and of a constructor.
T{ s" pT" s" J" two-by  s" pA" s" J" two-by -> false true }T
T{ s" pT" s" Jr" two-by  s" pA" s" Jr" two-by  s" pT" s" Jc" two-by  s" pA" s" Jc" two-by
   -> false true false true }T
\ An unlike one between two alike is not forgotten.
: three-by ( -- n )
  proofs-known s" pA" s" P" proving s" pT" s" Q" proving s" pA" s" R" proving
  mp-index-all mp-proofs-compared  vw vw-unlike @ array-size ;
T{ three-by -> 1 }T
\ Whoever has somebody to look after is called after each of the four modules and after the
\ one name, until that is taken back.
variable looks   : look ( -- ) 1 looks +! ;
T{ ' look mp-meanwhile! three-by looks @  0 mp-meanwhile! three-by looks @ -> 1 5 1 5 }T
\ A module read before both may have another constant of the name: they are compared all the
\ same (second re-check of 2026-12-24, R4), and which of them a view has is asked of it.
: other-first ( addr1 u1 addr2 u2 -- unlike? clashes )   \ t in O is no theorem of A
  2>r 2>r proofs-known  no-import s" t" type0 0 ax ci 1 consts s" O" known
  2r> s" P" proving 2r> s" Q" proving  mp-index-all mp-proofs-compared
  s" P" nm s" Q" nm 2 view drop  mp-two-proofs? clashed @ ;
T{ s" pA" s" pT" other-first  s" pA" s" pA" other-first -> true 0 false 0 }T
T{ s" O" nm s" P" nm 2 view clashed @ -> true 1 }T
\ So it is below a proof: P's t is by f, which an earlier module has otherwise. Which f is
\ meant is not known, so P's axioms are not those of the f found, which are none.
: f-by ( e c-addr u -- )   \ the module c-addr u, whose f : A is that
  2>r >r s" f" A r> 1 def ci  s" Base" nm 1 imports-of swap 1 consts 2r> known ;
: below-other ( addr u -- flag )   \ whether the axioms of t by f and of t by that differ
  2>r proofs-known    no-import s" f" prop A 1 def ci 1 consts s" O" known
  s" pA" cst s" OP" f-by
  s" f" by 1 consts s" OP" nm 1 imports-of swap s" P" known  2r> s" Q" proving
  mp-index-all mp-proofs-compared  s" P" nm s" Q" nm 2 view drop mp-two-proofs? ;
T{ s" e" below-other  s" f" below-other -> true false }T
\ What cannot be followed counts as other axioms, whichever of the two it is.
T{ s" pA" s" nobody's" two-by  s" nobody's" s" pA" two-by  cl-ok? -> true true true }T
\ Only in a view with both; and never without one, or before the comparison.
T{ s" pA" s" pT" two-by  s" P" nm 1 view mp-two-proofs?  s" Q" nm 1 view mp-two-proofs?
   mp-view-free mp-two-proofs? -> true true false true false false }T
\ A theorem over one of two proofs is not judged by the axioms of either: R's t2 is by t, S's
\ by pA, which one of t's proofs is too, or by t and pA (by way of d).
: over-t ( e addr u -- )   \ the module addr u, whose t2 is by e
  2>r >r s" t2" A r> thm ci  s" P" nm 1 imports-of swap 1 consts 2r> known ;
: t2-by ( e1 e2 -- n )   \ how many theorems are unlike
  2>r proofs-known s" pA" s" P" proving s" pT" s" Q" proving
  2r> swap s" R" over-t s" S" over-t mp-index-all mp-proofs-compared vw vw-unlike @ array-size ;
T{ s" t" cst s" pA" cst t2-by  s" pT" cst s" pA" cst t2-by  s" t" cst s" t" cst s" d" cst app t2-by
   -> 2 2 2 }T
mp-view-free mp-free
\ No module at all.
T{ mp-closure 0 ' 2drop ' clash mp-start mp-index-all  0 view s" n" found? -> true false }T
mp-view-free mp-free
\ More modules than a cell has bits, each importing the one before: the last reaches all.
: chain ( n -- )
  mp-closure 0 ['] 2drop ['] clash mp-start
  0 ?do i if s" M" nm i 1- box name-mk-num 1 imports-of else no-import then
    0 consts 0 md-of s" M" nm i box name-mk-num swap mp-known loop mp-index-all ;
T{ 200 chain  s" M" nm 199 box name-mk-num 1 view  0 mp-sees? 130 mp-sees? 199 mp-sees?
   s" M" nm 100 box name-mk-num 1 view  100 mp-sees? 101 mp-sees? 199 mp-sees?
   -> true true true true true true false false }T
mp-view-free mp-free cl-free
cr .( tests/bridge/module-view.fs: all tests passed) cr bye
