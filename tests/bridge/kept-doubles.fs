\ Unit tests of src/bridge/kept-doubles.fs (ADR 0029 K5): which theorems of two proofs a file
\ reaches, by whatever way, and that each proof of them has a row afterwards or the answer is no.
include support.fs
include kept-world.fs

\ X has idT by proof1. W has it by another proof, given here; V imports W and has v := idT.
: X-module ( -- ) 0 imports-of base s" idT" proof1 by array-push s" sure" proof1 by array-push  s" X" module ;
: W-module ( cinfos -- ) 0 imports-of swap s" W" module ;
: V-module ( -- )
  s" W" nm 1 imports-of  s" v" s" idT" by-name s" free" proof1 by 2 exprs s" V" module ;
: world ( cinfos -- )   \ W's constants
  index-begun X-module W-module V-module index-ended drop
  s" X" nm s" V" nm 2 imports-of mp-view drop  kept-on ;
: right-W ( -- ) s" idT" proof2 by 1 exprs world ;
: wrong-W ( -- ) s" idT" prop by 1 exprs world ;
: names ( c-addr u -- ) nm mk-empty-array swap array-push cl-names ;
: from-v ( -- ) s" v" names ;     : from-free ( -- ) s" free" names ;
: from-own ( -- ) s" v" names s" mine" names ;   \ a name that no module has: the file's own
: two-rows ( c-addr u -- flag flag ) 2dup 0 row-in 0<> -rot 1 row-in 0<> ;

T{ right-W kept-doubles?  ' from-v doubles-settled  s" idT" two-rows  kept-doubles? kss-open?
   -> false true true true true false }T
\ Not reached: nothing is checked, though they lack a row.
T{ right-W ' from-free doubles-settled  kept-any? s" idT" two-rows -> true false false false }T
\ A name of the file's own is passed by.
T{ right-W ' from-own doubles-settled  s" idT" two-rows -> true true true }T
\ Reached only through the other type of a mutual block: M's s uses SA, and the constructor
\ of SB beside it names idT (the review of 2026-12-27, V1).
: SA-SB ( -- list ) s" SA" nm s" SB" nm list2 ;
: in-block ( cinfo -- cinfo ) dup cinfo-val 3 SA-SB ctor-set ;
: SB-b ( -- name ) s" SB" nm s" b" nm. ;
: M-module ( -- )
  s" W" nm 1 imports-of  s" SA" nm none type0 0 0 0 box induct in-block
  s" SB" nm none type0 0 0 SB-b 0 box list-cons induct in-block
  SB-b none  s" SB" cst s" idT" cst app  s" SB" nm 0 0 ctor
  s" s" type0 s" SA" cst 1 def ci  4 exprs s" M" module ;
: blocks ( cinfos -- )
  index-begun X-module W-module M-module index-ended drop
  s" X" nm s" M" nm 2 imports-of mp-view drop  kept-on ;
: from-s ( -- ) s" s" names ;
T{ s" idT" proof2 by 1 exprs blocks ' from-s doubles-settled  s" idT" two-rows -> true true true }T
T{ s" idT" prop by 1 exprs blocks ' from-s doubles-settled  s" idT" two-rows -> false true false }T
\ All have one: no more work, and none is looked for.
: not-asked ( -- ) -4999 throw ;
T{ right-W ' from-v doubles-settled  ' not-asked doubles-settled -> true true }T
\ A wrong one has none, and the answer is no; the right one's row stays.
T{ wrong-W ' from-v doubles-settled  s" idT" two-rows -> false true false }T
\ Reached through a theorem that has a row itself, whose proof the kernel would not see.
: v-kept ( -- )
  s" X" nm s" V" nm 2 imports-of s" v" cst planned drop rows-checked rows-taken  ks-close ;
T{ right-W v-kept  s" v" 2 row-in 0<>  s" idT" two-rows and  ' from-v doubles-settled s" idT" two-rows
   -> true false true true true }T
\ Reached only through the proof that the view does not find first: W's idS := idT, X's idS
\ by itself; the file uses idS alone.
: X2-module ( -- )
  0 imports-of base s" idT" proof1 by array-push s" idS" proof1 by array-push  s" X" module ;
: S-module ( -- ) 0 imports-of s" idS" proof2 by 1 exprs s" S" module ;
: chained ( -- )
  index-begun  X2-module  s" idT" proof2 by s" idS" s" idT" by-name 2 exprs W-module  S-module
  index-ended drop  s" X" nm s" W" nm s" S" nm 3 imports-of mp-view drop  kept-on ;
: from-idS ( -- ) s" idS" names ;
T{ chained ' from-idS doubles-settled  s" idT" two-rows s" idS" two-rows s" idS" 2 row-in 0<>
   -> true true true true true true }T
\ In T, which imports W alone, idS := idT means W's idT, though X's is found before it.
: T-module ( -- ) s" W" nm 1 imports-of s" idS" s" idT" by-name 1 exprs s" T" module ;
: beside ( -- )
  index-begun  s" idT" proof2 by 1 exprs W-module  T-module  X2-module
  index-ended drop  s" X" nm s" T" nm 2 imports-of mp-view drop  kept-on ;
T{ beside ' from-idS doubles-settled  s" idT" 0 row-in 0<> s" idT" 2 row-in 0<>
   s" idS" 1 row-in 0<> s" idS" 2 row-in 0<>  -> true true true true true }T
\ In a module that has no such theorem and imports none a name means what the view finds.
T{ beside  ' from-idS doubles-settled  1 ktp ktp-round !  s" idT" nm round-finds 0<>
   0 ktp ktp-round !  s" idS" nm round-place s" idS" nm round-finds 0<> -> true true 0 true }T
\ A session that was open is closed first; an open one stays when there is nothing to check.
: planned-v ( -- ) s" X" nm s" V" nm 2 imports-of s" v" cst planned drop ;
T{ right-W planned-v kss-open? ' from-free doubles-settled kss-open? -> true true true }T
T{ ' from-v doubles-settled kss-open? -> true false }T
\ A walk that meets what cannot be read: no.
: from-refused ( -- ) s" v" names  s" stop" msg-new outcome-invalid cl-refuse ;
T{ right-W ' from-refused doubles-settled cl-ok? -> false true }T
\ A session that cannot be opened: no.
[defined] replace-word [if]
: not-entered ( x -- x outcome ) outcome-exhausted ;
' not-entered ' ks-enter replace-word
T{ right-W ' from-v doubles-settled kept-any? -> false false }T
[then]
library-close
cr .( tests/bridge/kept-doubles.fs: all tests passed) cr bye
