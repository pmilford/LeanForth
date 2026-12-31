\ Three small seeds loaded by the index beside them (load-indexed.fs, ADR 0036) or whole
\ (load.fs): the same functions, constants, order of initialisers and exported names.
\ seed-index.fs and seed-index-whole.fs include it with by-index? true and false.
include ../support/tester.fs
include ../support/checks.fs
include ../support/scratch.fs
require ../support/capture.fs
require ../support/pin-seeds.fs
require ../../src/load/rt.fs
require ../../src/il/load.fs
require ../../src/il/load-indexed.fs
require ../../src/il/index-make.fs
require ../../src/il/image.fs
lf-rt >order

\ ---- Runtime words of the test: three actions that say in what order they ran.
variable ran
: ran+ ( n -- ) ran @ 10 * + ran ! ;
get-current lf-rt set-current
: action ( n -- r ) dup ran+ box >r 0 1 0 alloc-ctor r> over 0 ctor-put ;
: il-ix-mark1 ( w -- r ) drop 1 action ;
: il-ix-mark2 ( w -- r ) drop 2 action ;
: il-ix-mark3 ( w -- r ) drop 3 action ;
\ (Its work: 1,000 heartbeats; then it can fail.)
variable work-fails
: il-ix-work ( r -- r ) heartbeats@ 1000 + heartbeats! work-fails @ throw ;
set-current

\ ---- The seeds, written to scratch files.
create sbuf 20000 allot  variable s#
: text+ ( c-addr u -- ) tuck sbuf s# @ + swap move s# +! ;
: l+ ( c-addr u -- ) text+ s\" \n" text+ ;
: seed{ ( -- ) 0 s# ! s" lfseed 2 4.35.0 eb6cafb7290e8bd5f2937522d8d804f58f02bafc unit" l+ ;
: spit ( addr n c-addr u -- ) w/o bin create-file throw >r r@ write-file throw r> close-file throw ;
: }seed ( c-addr u -- ) 2>r sbuf s# @ 2r> spit ;
s" ix-a.seed" scratch-file 2constant name-a  s" ix-b.seed" scratch-file 2constant name-b
s" ix-c.seed" scratch-file 2constant name-c  s" ix-seeds.index" scratch-file 2constant index-name
: seed-name ( k -- c-addr u )
  case 0 of name-a endof 1 of name-b endof drop name-c 0 endcase ;
: seed-a ( -- ) seed{ s" M Ix.A 0" l+ s" I initialize_Ix_A" l+ s" L Ix.k" l+
  s" E Ix.add tobj 2 1 1 tobj 2 1 tobj 1 standard all lean_nat_add" l+
  s" E Ix.work tobj 1 1 1 tobj 1 standard all lean_il_ix_work" l+  s" L Ix.closed" l+
  s" F Ix.closed tobj 0" l+ s" V 1 tobj num 9" l+ s" V 2 tobj fap Ix.work 1 1" l+ s" R 2" l+
  s" F Ix.worked tobj 0" l+ s" V 1 tobj num 8" l+ s" V 2 tobj fap Ix.work 1 1" l+ s" R 2" l+
  s" F Ix.k tobj 0" l+ s" V 1 tobj num 7" l+ s" R 1" l+
  s" F Ix.twice tobj 1 1 1 tobj" l+ s" V 2 tobj fap Ix.add 2 1 1" l+ s" R 2" l+
  s" X Ix.twice lean_il_ix_twice" l+ s" Y Ix.twice 1 Nat Nat" l+
  s" F Ix.late tobj 0" l+ s" V 1 tobj num 21" l+ s" V 2 tobj fap Ix.twice 1 1" l+ s" R 2" l+
  s" F Ix.text obj 0" l+ s" V 1 obj str ab" l+ s" R 1" l+
  s" F Ix.a%20b tobj 1 1 1 tobj" l+ s" R 1" l+
  s" B Ix.a%20b Ix.twice" l+ s" end 1 7 2" l+ 0 seed-name }seed ;
\ (Two of the initialised constants are named in the other order than declared.)
: seed-b ( -- ) seed{ s" M Ix.B 1 Ix.A" l+ s" Q Ix.v1 0" l+ s" Q Ix.v2 0" l+
  s" E Ix.mark1 obj 1 1 1 obj 1 standard all lean_il_ix_mark1" l+
  s" E Ix.mark2 obj 1 1 1 obj 1 standard all lean_il_ix_mark2" l+
  s" E Ix.mark3 obj 1 1 1 obj 1 standard all lean_il_ix_mark3" l+
  s" F Ix.reads tobj 1 1 1 tobj" l+ s" V 2 tobj fap Ix.v1 0" l+ s" V 3 tobj fap Ix.v2 0" l+
  s" V 4 tobj fap Ix.add 2 2 3" l+ s" R 4" l+ s" X Ix.reads lean_il_ix_reads" l+
  s" F Ix.init1 obj 1 1 1 obj" l+ s" V 2 obj fap Ix.mark1 1 1" l+ s" R 2" l+
  s" F Ix.v1 tobj 0" l+ s" V 1 tobj num 100" l+ s" R 1" l+
  s" F Ix.init2 obj 1 1 1 obj" l+ s" V 2 obj fap Ix.mark2 1 1" l+ s" R 2" l+
  s" F Ix.v2 tobj 0" l+ s" V 1 tobj num 200" l+ s" R 1" l+
  s" F Ix.io obj 1 1 1 obj" l+ s" V 2 obj fap Ix.mark3 1 1" l+ s" R 2" l+
  s" N init Ix.v2 Ix.init2" l+ s" N init Ix.io %" l+ s" N builtin Ix.v1 Ix.init1" l+
  s" end 1 6 3" l+ 1 seed-name }seed ;
\ (Ix.apart: a function that nothing names, for the tests of a changed seed.)
: seed-c ( digit-addr digit-u -- ) seed{ s" M Ix.C 2 Ix.A Ix.B" l+
  s" F Ix.sum tobj 1 1 1 tobj" l+ s" V 2 tobj fap Ix.late 0" l+ s" V 3 tobj fap Ix.k 0" l+
  s" V 4 tobj fap Ix.add 2 2 3" l+ s" V 5 tobj fap Ix.twice 1 1" l+
  s" V 6 tobj fap Ix.add 2 4 5" l+ s" R 6" l+
  s" F Ix.apart tobj 1 1 1 tobj" l+ s" V 2 tobj num " text+ l+ s" R 2" l+
  s" end 1 2 0" l+ 2 seed-name }seed ;
seed-a seed-b s" 5" seed-c
: make ( -- outcome ) ['] seed-name index-name index-make ;
\ The index that is there taken for the one that LeanForth knows (seed-index.fs).
: pin ( -- ) index-name slurp-file drop 4096 index-pinned span-sha256 ;
' seed-name pin-seeds   \ (the seeds as they are now, too)

\ ---- Loaded, one way or the other.
1000000 load-new drop constant ld
: whole ( -- outcome ) outcome-ok 3 0 do drop i seed-name false ld load-seed loop ;
: indexed ( -- why outcome ) ['] seed-name index-name ld load-indexed ;
: value-of ( c-addr u -- v ) info-find constant-value ;
: call1 ( n c-addr u -- n' ) il-find swap box swap execute unbox ;
: work-of ( c-addr u -- v beats ) heartbeats@ -rot value-of unbox heartbeats@ rot - ;
: cases ( -- )
  T{ ld load-init ran @ -> outcome-ok 123 }T              \ in the order of the declarations
  T{ s" Ix.v1" value-of unbox s" Ix.v2" value-of unbox 0 s" Ix.reads" call1 -> 1 2 3 }T
  \ (Ix.sum first: its two constants are not computed yet when its code is made.)
  T{ 4 s" Ix.sum" call1  s" Ix.late" value-of unbox s" Ix.k" value-of unbox -> 57 42 7 }T
  T{ 5 s" Ix.a b" call1 5 s" Ix.apart" call1 -> 5 5 }T
  \ A closed term's work counts for what reads it first, as in Lean; a constant's never.
  T{ s" Ix.closed" work-of s" Ix.closed" work-of -> 9 1000 9 0 }T
  T{ s" Ix.worked" work-of s" Ix.worked" work-of -> 8 0 8 0 }T
  T{ s" Ix.text" value-of dup rc@ swap string-text s" ab" compare -> 0 0 }T
  T{ s" Ix.text" value-of s" Ix.text" value-of = -> true }T     \ computed once
  \ (A name of the same murmur64a hash as Ix.k, which a file could have.)
  T{ s" lxtgivxiquseoiimMbQNqdt3" info-find -> 0 }T
  T{ s" Ix.none" info-find s" Ix.twice" info-find info-sig @ 0<> -> 0 true }T
  T{ s" initialize_Ix_A" init-symbol? s" initialize_Ix_B" init-symbol? -> init-held 0 }T
  T{ ld load-bound -> 2 }T ;
