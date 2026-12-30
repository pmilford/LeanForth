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
: wide-body+ ( -- )
  many 0 do i value+ loop
  s" V 2000 tobj num 0" l+  many 0 do i sum+ loop  s" R " text+ many 2000 + n+ s" " l+ ;
: wide+ ( -- ) s" F N.wide tobj 1 1 1 tobj" l+  wide-body+ ;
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
\ N.swap n x y z: as N.turn, but z stays in its place while x and y change theirs.
: swap+ ( -- )
  s" F N.swap tobj 4 1 1 tobj 2 1 tobj 3 1 tobj 4 1 tobj" l+  s" V 5 tobj num 0" l+
  s" V 6 u8 fap N.eq 2 1 5" l+  s" C Bool 6 u8 2" l+  s" A Bool.true 1 0 0 0" l+
  s" V 7 tobj fap N.sub 2 2 3" l+  s" V 8 tobj fap N.add 2 7 4" l+  s" R 8" l+  s" O" l+
  s" V 9 tobj num 1" l+  s" V 10 tobj fap N.sub 2 1 9" l+
  s" V 11 tobj fap N.swap 4 10 3 2 4" l+  s" R 11" l+ ;
\ N.gone x: a jump that gives nothing to a parameter that nothing reads (N.lost x: that
\ gives it a variable), and an extern that does not take what it is given; N.big: a constructor of more
\ than 4,096 bytes, 600 of its fields usize.
: gone+ ( -- )
  s" E N.second tobj 3 1 1 void 2 1 tobj 3 1 tobj 1 standard all lean_nat_add" l+
  s" F N.gone tobj 1 1 1 tobj" l+  s" J 1 1 2 0 tobj" l+
  s" V 3 tobj fap N.second 3 1 1 1" l+  s" R 3" l+  s" G 1 1 _" l+
  s" F N.lost tobj 1 1 1 tobj" l+  s" J 1 1 2 0 tobj" l+
  s" V 3 tobj fap N.second 3 1 1 1" l+  s" R 3" l+  s" G 1 1 1" l+ ;
: largest+ ( -- )
  s" F N.big tobj 1 1 1 tobj" l+  s" V 2 tobj num 7" l+
  s" V 3 obj ctor N.B 0 1 600 0 1 2" l+  s" V 4 tobj proj 0 3" l+  s" R 4" l+ ;
\ N.nth x: x, by a call with twelve arguments, more than there is room for unless they are
\ counted first.
: params+ ( -- ) s" F N.pick u64 12 " text+ 12 0 do i 1+ n+ s" 1 u64 " text+ loop s" " l+ ;
: many+ ( -- )
  params+  s" R 12" l+
  s" F N.nth u64 1 1 1 u64" l+  s" V 2 u64 num 3" l+
  s" V 3 u64 fap N.pick 12 2 2 2 2 2 2 2 2 2 2 2 1" l+  s" R 3" l+ ;
\ N.gap x: 0, but for a number that is not 0 as N.wide: that arm's variables have homes in the
\ frame of both.
: gap+ ( -- )
  s" F N.gap tobj 1 1 1 tobj" l+  s" V 5000 tobj num 0" l+
  s" V 5001 u8 fap N.eq 2 1 5000" l+  s" C Bool 5001 u8 2" l+
  s" A Bool.true 1 0 0 0" l+  s" R 5000" l+  s" O" l+  wide-body+ ;
\ Fields of a few bytes: N.read x: a Float32 field, the bits of x, beside a field of ones;
\ N.pad x, N.junk x: a constructor with one byte, that of x, in the memory of another.
: floats+ ( -- )
  s" E N.of float32 1 1 0 u32 1 standard all lean_float32_of_bits" l+
  s" E N.bits u32 1 1 0 float32 1 standard all lean_float32_to_bits" l+ ;
: read+ ( -- )
  s" F N.read tobj 1 1 0 u32" l+  s" V 2 float32 fap N.of 1 1" l+
  s" V 3 obj ctor T.f 1 0 0 8 0" l+  s" W 3 0 0 2 float32" l+
  s" V 4 u32 num 4294967295" l+  s" W 3 0 4 4 u32" l+
  s" V 5 float32 sproj 0 0 3" l+  s" V 6 u32 fap N.bits 1 5" l+
  s" V 7 tobj box u32 6" l+  s" R 7" l+ ;
: pad+ ( -- )
  s" F N.pad obj 1 1 0 u8" l+  s" V 2 obj ctor T.f 1 0 0 1 0" l+
  s" W 2 0 0 1 u8" l+  s" R 2" l+
  s" F N.junk obj 1 1 0 u64" l+  s" V 2 obj ctor T.f 1 0 0 8 0" l+
  s" W 2 0 0 1 u64" l+  s" R 2" l+ ;
\ N.which x: 10, 20 or 30 for the first, second or third constructor of a type that Lean
\ takes for one of objects alone (obj), which a number is given for here.
: arm+ ( n -- )   \ the arm of constructor n, or the last one, for the rest
  dup 2 < if s" A T.c" text+ dup n+ dup n+ s" 0 0 0" l+ else s" O" l+ then
  s" V " text+ dup 10 + n+ s" tobj num " text+ dup 1+ 10 * n+ s" " l+
  s" R " text+ 10 + n+ s" " l+ ;
: which+ ( -- )
  s" F N.which tobj 1 1 1 obj" l+  s" C T 1 obj 3" l+  3 0 do i arm+ loop ;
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
T{ seed{ s" M N 0" l+ externs+ floats+ wide+ many+ gap+ read+ pad+ which+ deep+ turn+ swap+ gone+ largest+ over+
   s" end 1 19 6" l+ }seed loaded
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
T{ 41 lean' N.nth execute -> 41 }T
T{ 5 box lean' N.wide execute  5 box lean' N.wide execute -> 5 wide-sum box dup }T

\ ---- Fields of a few bytes, without their neighbours; and the bytes after the last are 0.
lean' N.junk constant junk   lean' N.pad constant pad'
: padded ( n -- x ) -1 junk execute dec  pad' execute dup cell+ @ swap dec ;
T{ 1065353216 lean' N.read execute unbox  200 padded -> 1065353216 200 }T

\ ---- A number where the type says object: its constructor is the number, as in Lean's C.
lean' N.which constant which
T{ 0 box which execute  1 box which execute  2 box which execute -> 10 box 20 box 30 box }T

\ ---- A frame touches each half page of the data stack that it takes, also when the way
\ taken writes nothing there: a longer step could pass the guard page under the stack.
2048 constant half   many cells half / constant halves
: marked ( a-addr -- ) halves 2 + half * tuck - swap -1 fill ;
: bare? ( a-addr -- flag )   \ nothing was written to the half page under it
  true swap half - half bounds do i @ -1 = and cell +loop ;
: bares ( a-addr -- n ) 0 swap halves 0 do dup i half * - bare? rot swap - swap loop drop ;
lean' N.gap constant gap
: untouched ( -- x n )   \ (the cells next to the stack's end are in use here)
  sp@ 256 - dup marked >r  0 box gap execute  r> bares ;
T{ 5 box gap execute  0 box gap execute -> 5 wide-sum box 0 box }T
machine-code? [if] T{ halves  untouched -> 2 0 box 0 }T [then]

\ ---- Parameters that change places: (x - y) + z of each order.
lean' N.turn constant turn
: turned ( n -- n' ) box 100 box 30 box 7 box turn execute unbox ;
T{ 0 turned 1 turned 2 turned 3 turned -> 77 123 30 77 }T
lean' N.swap constant swaps
: swapped ( n -- n' ) box 100 box 30 box 7 box swaps execute unbox ;
T{ 0 swapped 1 swapped 2 swapped -> 77 7 77 }T
T{ 8 box lean' N.gone execute  8 box lean' N.lost execute  8 box lean' N.big execute
   -> 16 box dup 7 box }T

\ ---- Without end: a THROW, and the stacks as they were.
lean' N.deep constant deep
: endless ( -- code ) 1 box deep caught1 ;
T{ endless 0<  endless 0< -> true true }T
T{ 100 box down execute -> 100 box }T

\ ---- What emit.fs has to do.
T{ 9 box lean' N.before execute  9 box lean' N.after execute -> 9 box 9 box }T
machine-code? [if]
lf-native order+ lf-il-native order+
T{ lean' N.before native-entry? lean' N.after native-entry? -> true true }T
T{ lean' N.wide native-entry?  lean' N.nth native-entry?  down native-entry?
   -> true true true }T
order- order-
[then]

\ ---- For the parts that follow: P.two calls P.one; P.kept is made and not run; P.over,
\ P.last and P.same are refused, as N.over.
T{ seed{ s" M P 0" l+  s" F P.kept tobj 1 1 1 tobj" l+  s" R 1" l+
   s" F P.one tobj 1 1 1 tobj" l+  s" V 2 tobj fap N.down 1 1" l+  s" R 2" l+
   s" F P.two tobj 1 1 1 tobj" l+  s" V 2 tobj fap P.one 1 1" l+  s" R 2" l+
   s" F P.over tobj 1 1 1 tobj" l+  s" V 2 obj pap N.first 0" l+
   s" V 3 tobj ap 2 17 " text+ seventeen+  s" R 3" l+
   s" F P.last tobj 1 1 1 tobj" l+  s" V 2 obj pap N.first 0" l+
   s" V 3 tobj ap 2 17 " text+ seventeen+  s" R 3" l+
   s" F P.same tobj 1 1 1 tobj" l+  s" V 2 obj pap N.first 0" l+
   s" V 3 tobj ap 2 17 " text+ seventeen+  s" R 3" l+
   s" end 1 6 0" l+ }seed loaded -> outcome-ok }T
native-host? [if]
\ ---- Small parts by themselves, on an engine not known too: a record's entry, or a Forth
\ word there, which is refused; an entry compiled, and its cell; the address of a body.
lf-il-private order+ lf-native order+ lf-il-native order+
create a-record /lean-info allot   a-record /lean-info erase
entry-new constant new-entry
: uses-entry ( .. -- .. ) [ new-entry compile, ] ;
: entry-for ( xt -- xt' 0 | x code ) a-record info-xt !  a-record ['] its-entry catch ;
T{ new-entry entry-for  ' noop entry-for nip  new-entry entry-code -> new-entry 0 native-unknown 0 }T
T{ s" N.down" info-find body-made 0<> -> true }T
get-current  lf-rt set-current  : at-once ( -- ) ; immediate  set-current
T{ s" at-once" ' runtime catch nip nip 0<> -> true }T   \ (no immediate word can be called)

\ ---- A function made and not run; then a region with its last quarter left, for the ways
\ into the engine: from then on Forth words, called by what is there and calling it; and a
\ region with nothing left, where a stub is a deferred word. (On an engine not known only
\ Forth words may run: so its stubs are deferred words from the start.)
: chosen-here ( -- )
  machine-code-chosen  native-engine? 0= if ['] deferred-stub is function-stub then ;
: leaving ( n -- end ) code-end @  code-here rot + code-end ! ;
: room-back ( end -- ) code-end ! ;
: entry? ( c-addr u -- flag ) info-find made info-xt @ native-entry? ;
chosen-here
0 bodies-refused !
T{ s" P.kept" entry?  lean-functions?  bodies-refused @ -> true true 0 }T
T{ s" P.over" entry?  bodies-refused @  7 box lean' P.over execute -> false 1 7 box }T
\ A function refused has given back what it took of its emitter's arena before its Forth word
\ is made, and no function is being made afterwards.
variable its-arena
: arena-noted ( em decl -- em decl ) over em-arena @ its-arena ! ;
: native-noted ( em decl -- ) arena-noted native-or-threaded ;
: threaded-noted ( em decl -- ) arena-noted compile-threaded ;
: arena-after ( c-addr u xt -- n )   \ how much of it is taken when that name is made
  is compile-decl  info-find made drop  its-arena @ arena-used @ ;
T{ s" P.last" ' native-noted arena-after  s" P.same" ' threaded-noted arena-after =
   bodies-refused @  now-made @ -> true 2 0 }T
chosen-here
\ More arguments than there is room for, which only a wrong count of them would give.
create no-room /lean-work allot   no-room /lean-work erase
: too-many ( -- code ) 0 ['] number+ catch nip ;
T{ ' too-many no-room now-made cell-with -> emit-throw-base why-other - }T
code-size 4 / leaving
0 bodies-refused !
T{ 8 box lean' P.two execute  bodies-refused @  lean-functions? -> 8 box 2 true }T
room-back
T{ s" P.two" entry?  s" P.one" entry? -> false false }T
chosen-here  0 a-record info-xt !  0 leaving
T{ a-record native-stub  a-record info-xt @ dup 0<> swap native-entry? -> true false }T
room-back
order- order- order-
lean-functions-tried
[then]
.( il/native.fs: all tests passed) cr bye
