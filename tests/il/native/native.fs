\ Tests of src/il/native/: what the random programs (test_il_native.py) do not reach. The
\ execution tokens that all functions of Lean have; a frame of more than one page; a
\ recursion without end, caught, and what still works after it; a function refused, whose
\ Forth word serves the callers made before and after; a full region; and that the words put
\ in place are those the random programs use. A Gforth without this machine code runs the
\ same programs as Forth words.
\ T{ }T checks results and data-stack depth.
include ../../support/tester.fs
include ../../support/checks.fs
include ../../support/scratch.fs
require ../../../src/load/rt.fs
require ../../../src/il/load.fs
require ../../../src/il/native/compile.fs
include ./unused.fs

lf-il order+  lf-rt order+
lean-functions-native
lean-functions? constant machine-code?
native-host? [if]
lf-native order+  T{ machine-code? -> native-engine? }T  order-
[then]
lean-functions-tried

\ ---- A program written to a scratch file.
variable seed#   create text 400000 allot   variable text#
: text+ ( c-addr u -- ) tuck text text# @ + swap move text# +! ;
: trimmed ( -- ) text text# @ -trailing nip text# ! ;
: l+ ( c-addr u -- ) text+ trimmed s\" \n" text+ ;   \ the end of a line
: n+ ( n -- ) 0 <# bl hold #s #> text+ ;
: seed{ ( -- )
  0 text# ! s" lfseed 2 4.35.0 eb6cafb7290e8bd5f2937522d8d804f58f02bafc unit" l+ ;
: }seed ( -- c-addr u )
  1 seed# +!  seed# @ 0 <# #s #> scratch-file 2dup w/o create-file throw >r
  text text# @ r@ write-file throw  r> close-file throw ;
2000000 load-new throw constant ld
: loaded ( c-addr u -- outcome ) true ld load-seed ;
: lean' ( "name" -- xt ) parse-name il-find dup 0= abort" no such word" ;
: caught1 ( x xt -- code ) catch nip ;
: externs+ ( -- )
  s" E N.add tobj 2 1 1 tobj 2 1 tobj 1 standard all lean_nat_add" l+
  s" E N.sub tobj 2 1 1 tobj 2 1 tobj 1 standard all lean_nat_sub" l+
  s" E N.eq u8 2 1 1 tobj 2 1 tobj 1 standard all lean_nat_dec_eq" l+ ;

\ N.wide x: x + 1 .. x + 600, all alive, then their sum.
600 constant many
: sum+ ( i -- )   \ variable 2000 + i: the sum up to variable i + 2
  s" V " text+ dup 2001 + n+ s" tobj fap N.add 2 " text+ dup 2000 + n+ 2 + n+ s" " l+ ;
: value+ ( i -- )
  s" V " text+ dup 1000 + n+ s" tobj num " text+ dup 1+ n+ s" " l+
  s" V " text+ dup 2 + n+ s" tobj fap N.add 2 1 " text+ 1000 + n+ s" " l+ ;
: wide+ ( -- )
  s" F N.wide tobj 1 1 1 tobj" l+  many 0 do i value+ loop
  s" V 2000 tobj num 0" l+  many 0 do i sum+ loop  s" R " text+ many 2000 + n+ s" " l+ ;
\ N.deep x: 1 + N.deep (x + 1), without end; N.down x: x, by x calls.
: deep+ ( -- )
  s" F N.deep tobj 1 1 1 tobj" l+  s" V 2 tobj num 1" l+  s" V 3 tobj fap N.add 2 1 2" l+
  s" V 4 tobj fap N.deep 1 3" l+  s" V 5 tobj fap N.add 2 4 2" l+  s" R 5" l+
  s" F N.down tobj 1 1 1 tobj" l+  s" V 2 tobj num 0" l+  s" V 3 u8 fap N.eq 2 1 2" l+
  s" C Bool 3 u8 2" l+  s" A Bool.true 1 0 0 0" l+  s" R 1" l+  s" O" l+
  s" V 4 tobj num 1" l+  s" V 5 tobj fap N.sub 2 1 4" l+  s" V 6 tobj fap N.down 1 5" l+
  s" V 7 tobj fap N.add 2 6 4" l+  s" R 7" l+ ;
\ N.turn n x y z: x, y, z change places n times by a call of itself in tail position.
: turn+ ( -- )
  s" F N.turn tobj 4 1 1 tobj 2 1 tobj 3 1 tobj 4 1 tobj" l+  s" V 5 tobj num 0" l+
  s" V 6 u8 fap N.eq 2 1 5" l+  s" C Bool 6 u8 2" l+  s" A Bool.true 1 0 0 0" l+
  s" V 7 tobj fap N.sub 2 2 3" l+  s" V 8 tobj fap N.add 2 7 4" l+  s" R 8" l+  s" O" l+
  s" V 9 tobj num 1" l+  s" V 10 tobj fap N.sub 2 1 9" l+
  s" V 11 tobj fap N.turn 4 10 3 4 2" l+  s" R 11" l+ ;
\ N.first takes 17; N.over applies a closure of it to 17 at once, which only emit.fs does.
\ N.before calls N.over; both are compiled at the first call of N.before.
: seventeen+ ( -- ) 17 0 do s" 1 " text+ loop s" " l+ ;
: first+ ( -- )
  s" F N.first tobj 17 " text+ 17 0 do i 1+ n+ s" 1 tobj " text+ loop s" " l+  s" R 1" l+ ;
: over+ ( -- )
  s" F N.before tobj 1 1 1 tobj" l+  s" V 2 tobj fap N.over 1 1" l+  s" R 2" l+  first+
  s" F N.over tobj 1 1 1 tobj" l+  s" V 2 obj pap N.first 0" l+
  s" V 3 tobj ap 2 17 " text+ seventeen+  s" R 3" l+
  s" F N.after tobj 1 1 1 tobj" l+  s" V 2 tobj fap N.over 1 1" l+  s" R 2" l+ ;
T{ seed{ s" M N 0" l+ externs+ wide+ deep+ turn+ over+ s" end 1 8 3" l+ }seed loaded
   -> outcome-ok }T

\ ---- An execution token: by EXECUTE, compiled, by CATCH, in a closure.
lean' N.down constant down
: compiled ( x -- x' ) [ down compile, ] ;
: known ( x -- x' ) [ down ] literal execute ;
T{ 3 box down execute  4 box compiled  5 box known -> 3 box 4 box 5 box }T
T{ 6 box down catch -> 6 box 0 }T
T{ 7 box down 1 0 alloc-closure apply-1 -> 7 box }T

\ ---- A frame of 600 variables and more.
: wide-sum ( x -- n ) many * many 1+ many * 2/ + ;
T{ 5 box lean' N.wide execute  5 box lean' N.wide execute -> 5 wide-sum box dup }T

\ ---- Parameters that change places: (x - y) + z of each order.
lean' N.turn constant turn
: turned ( n -- n' ) box 100 box 30 box 7 box turn execute unbox ;
T{ 0 turned 1 turned 2 turned 3 turned -> 77 123 30 77 }T

\ ---- Without end: a THROW, and the stacks as they were.
lean' N.deep constant deep
: endless ( -- code ) 1 box deep caught1 ;
T{ endless 0<  endless 0< -> true true }T
T{ 1000 box down execute -> 1000 box }T

\ ---- What emit.fs has to do.
T{ 9 box lean' N.before execute  9 box lean' N.after execute -> 9 box 9 box }T
machine-code? [if]
lf-native order+ lf-il-native order+
T{ lean' N.before native-entry? lean' N.after native-entry? -> true true }T
T{ lean' N.wide native-entry? down native-entry? -> true true }T
order- order-
[then]

\ ---- A region with its last quarter left, for the ways into the engine: from then on Forth
\ words, called by what is there and calling it.
machine-code? [if]
lf-native order+
: filled ( -- end ) code-end @  code-here code-size 4 / + code-end ! ;
: emptied ( end -- ) code-end ! ;
order-
T{ seed{ s" M P 0" l+
   s" F P.one tobj 1 1 1 tobj" l+  s" V 2 tobj fap N.down 1 1" l+  s" R 2" l+
   s" F P.two tobj 1 1 1 tobj" l+  s" V 2 tobj fap P.one 1 1" l+  s" R 2" l+
   s" end 1 2 0" l+ }seed loaded -> outcome-ok }T
filled
T{ 8 box lean' P.two execute  lean-functions? -> 8 box false }T
emptied
lf-native order+ lf-il-native order+
T{ lean' P.two native-entry? lean' P.one native-entry? -> false false }T
order- order-
lean-functions-tried
[then]
T{ lean-functions? lean-functions-threaded lean-functions? -> machine-code? false }T
.( il/native.fs: all tests passed) cr bye
