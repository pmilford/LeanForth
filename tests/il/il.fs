\ Unit tests of src/il/ (the translation route's part P2) on the real
\ runtime (src/rt, part P1, src/load/rt.fs), in the classes of
\ docs/development/TEST_COVERAGE_REVIEW.md: the arena (il.fs), the frame
\ primitives (frame.fs), the declaration table and runtime words
\ (decls.fs), the seed reader (seed-read.fs), the emitter (emit.fs) and
\ the loader with module initialisation (load.fs). Seeds are written to a
\ scratch file: one with every statement and expression form the fixture
\ of Run.lean lacks, run word by word; one for each reason a declaration
\ does not compile; one for each kind of malformed seed, which must fail
\ closed (invalid, or full past a limit) at its line. The fixture seed of
\ tests/il/fixtures (made by scripts/il_fixtures.py) is loaded as well.
include ../support/tester.fs
include ../support/checks.fs
include ../support/scratch.fs
require ../support/capture.fs
require ../../src/load/rt.fs
\ A test ALLOCATE for the IL modules loaded below (the runtime keeps the
\ real one): it refuses every request once allocs-left (-1: never) has run
\ down, for the refusal sweep at the end.
variable allocs-left  -1 allocs-left !
: allocate ( u -- addr ior ) allocs-left @ 0= if drop 0 -59 exit then
  allocs-left @ 0> if -1 allocs-left +! then allocate ;
\ A seed-close that counts, for the texts that load-free gives back.
require ../../src/il/seed-read.fs
variable closes
get-current  lf-il order+  lf-il set-current
: seed-close ( seed -- ) 1 closes +! seed-close ;
order-  set-current
require ../../src/il/load.fs
[defined] forms-as-machine-code [if] include ./native/tried.fs [then]   \ native/forms.fs
require ../../src/il/image.fs
lf-rt >order

\ ---- il.fs: the arena
64 il-arena-new drop constant ar
: allot-at ( n -- offset ) ar il-allot ar arena-base @ - ;
T{ 16 allot-at 40 allot-at -> 0 16 }T
T{ 16 ar ' il-allot catch nip nip seed-caught -> outcome-full }T
T{ ar il-empty 64 allot-at -> 0 }T
T{ ar il-empty ar arena-base @ 64 -1 fill 8 ar il-allot @ -> 0 }T
\ A text: its count and its bytes, copied; the empty one; none without room for the count too.
T{ ar il-empty s" abcdefghij" ar il-text cell-count s" abcdefghij" compare -> 0 }T
T{ s" " ar il-text cell-count nip ar arena-used @ -> 0 32 }T
T{ s" 0123456789012345678901234" ar ' il-text catch nip nip nip seed-caught -> outcome-full }T
T{ -1 il-arena-new nip -> outcome-full }T
T{ outcome-invalid ' seed-fail catch nip seed-caught -> outcome-invalid }T
: other-code ( -- code ) -1 ['] seed-caught catch nip ;
T{ other-code -> -1 }T
ar il-arena-free

\ ---- frame.fs: the header's example, and a frame without parameters
:noname [ 2 3 frame-enter, 0 frame@, 1 frame@, ] + [ 2 frame!, 2 frame@,
  3 frame-leave, ] ; constant f-add
T{ 3 4 f-add execute -> 7 }T
:noname [ 0 1 frame-enter, ] 5 [ 0 frame!, 0 frame@, 1 frame-leave, ] ; constant f-five
T{ f-five execute -> 5 }T
:noname [ 1 1 frame-enter, 0 frame@, 1 frame-leave, ] ; constant f-id
T{ 9 f-id execute -> 9 }T

\ ---- decls.fs: names, records and runtime words
create nb 256 allot
create long-name 300 allot  long-name 300 char a fill
T{ s" lean_nat_add" nb rt-name drop s" nat-add" compare -> 0 }T
T{ s" my_c_word" nb rt-name drop s" my-c-word" compare -> 0 }T
T{ s" lean_" nb rt-name drop nip -> 0 }T
T{ s" lea" nb rt-name drop s" lea" compare -> 0 }T
T{ long-name 255 nb rt-name nip nip -> true }T
T{ long-name 256 nb rt-name -> false }T   \ never cut short (review tr-p2 sec. 6)
T{ s" lean_" drop long-name 5 move long-name 260 nb rt-name nip nip -> true }T
T{ s" Il.test.none" info-find -> 0 }T
T{ s" Il.test.x" info-make s" Il.test.x" info-find = -> true }T
T{ s" Il.test.x" info-make s" Il.test.x" info-make = -> true }T
T{ s" Il.test.x" info-make info-name@ s" Il.test.x" compare -> 0 }T
T{ s" Il.test.x" info-make info-kind @ -> info-none }T
get-current lf-rt set-current
: il-test-imm ( -- ) 43 postpone literal ; immediate   \ a boxed scalar
\ An inline runtime word that refuses to compile (any THROW of its own).
: il-test-refuse ( -- ) -1 throw ; immediate
set-current
: missing-names ( -- n ) rt-missing drop ;
: missing-uses ( -- n ) rt-missing nip ;
missing-names constant names-before
s" il-test-missing" rt-need
s" il-test-missing" rt-need
T{ missing-names names-before - -> 1 }T
missing-uses constant uses-before
T{ s" il-test-missing" rt-xt nip missing-uses uses-before - -> false 1 }T
T{ s" il-test-missing" rt-xt drop ' execute catch nip -> rt-missing-throw }T
T{ s" il-never-needed" ' rt-xt catch nip nip -> rt-unknown-throw }T
T{ s" box" rt-xt nip -> false }T
T{ s" il-test-imm" rt-xt nip -> true }T
T{ s" il-test-imm" rt-callable execute -> 43 }T
T{ s" box" rt-callable 3 swap execute -> 7 }T
rt-needs il-test-a il-test-b
T{ s" il-test-a" lf-rt-missing search-wordlist nip s" il-test-b" lf-rt-missing
   search-wordlist nip -> -1 -1 }T
: use-imm ( -- n ) [rt] il-test-imm ;
: use-box ( n -- x ) [rt] box ;
: use-missing ( -- ) [rt] il-test-a ;
T{ use-imm 4 use-box -> 43 9 }T
T{ ' use-missing catch -> rt-missing-throw }T
variable seen
: saw ( uses c-addr u -- ) 2drop drop 1 seen +! ;
T{ 0 seen ! ' saw rt-missing-each seen @ missing-names = -> true }T

\ ---- seeds written to a scratch file
\ (each to its own: a seed's bodies are read from its file at their first use)
variable seed#
: unit-seed ( -- c-addr u ) seed# @ 0 <# #s #> scratch-file ;
create sbuf 200000 allot  variable s#
: text+ ( c-addr u -- ) tuck sbuf s# @ + swap move s# +! ;
: l+ ( c-addr u -- ) text+ s\" \n" text+ ;
\ The header of pinned Lean's seeds (seed-read.fs refuses another).
: head+ ( -- ) s" lfseed 2 4.35.0 eb6cafb7290e8bd5f2937522d8d804f58f02bafc unit" l+ ;
: seed{ ( -- ) 0 s# ! head+ ;
: }seed ( -- c-addr u )
  1 seed# +! unit-seed 2dup w/o create-file throw >r sbuf s# @ r@ write-file throw
  r> close-file throw ;
1000000 load-new drop constant ld
\ Every runtime word the emitter compiles is in src/rt: making the emitter
\ made no not-yet word but the test's own three.
T{ names-before missing-names -> 0 3 }T
: loaded ( c-addr u -- outcome ) true ld load-seed ;
: lean' ( "name" -- xt ) parse-name il-find dup 0= abort" no such word" ;
\ The THROW code of a call of xt on one argument (0 when it returns).
: caught1 ( x xt -- code ) catch nip ;

\ ---- every form the fixture lacks, run word by word
seed{
s" M Unit.A 0" l+
s" E Unit.natAdd tobj 2 1 1 tobj 2 1 tobj 1 standard all lean_nat_add" l+
s" E Unit.natSub tobj 2 1 1 tobj 2 1 tobj 1 standard all lean_nat_sub" l+
s" E Unit.natDecEq u8 2 1 1 tobj 2 1 tobj 1 standard all lean_nat_dec_eq" l+
s" E Unit.add2 tobj 3 1 1 erased 2 1 tobj 3 1 tobj 2 adhoc all standard c lean_nat_add" l+
s" F Unit.add3 tobj 1 1 1 tobj" l+  s" V 2 tobj num 3" l+
  s" V 3 tobj fap Unit.natAdd 2 1 2" l+  s" R 3" l+
s" F Unit.twice tobj 1 1 1 tobj" l+  s" V 2 tobj fap Unit.add2 3 _ 1 1" l+  s" R 2" l+
s" F Unit.count tobj 2 1 1 tobj 2 1 tobj" l+  s" V 3 tobj num 0" l+
  s" V 4 u8 fap Unit.natDecEq 2 1 3" l+  s" C Bool 4 u8 2" l+  s" A Bool.false 0 0 0 0" l+
  s" V 5 tobj num 1" l+  s" V 6 tobj fap Unit.natSub 2 1 5" l+  s" V 7 tobj fap Unit.natAdd 2 2 5" l+
  s" V 8 tobj fap Unit.count 2 6 7" l+  s" R 8" l+  s" A Bool.true 1 0 0 0" l+  s" R 2" l+
s" F Unit.pick tobj 1 1 1 tobj" l+  s" J 1 1 2 0 tobj" l+  s" V 3 tobj fap Unit.natAdd 2 2 2" l+
  s" R 3" l+  s" V 4 tobj num 0" l+  s" V 5 u8 fap Unit.natDecEq 2 1 4" l+  s" C Bool 5 u8 2" l+
  s" A Bool.false 0 0 0 0" l+  s" G 1 1 1" l+  s" A Bool.true 1 0 0 0" l+
  s" V 6 tobj num 10" l+  s" G 1 1 6" l+
s" F Unit.scalars u64 1 1 1 tobj" l+  s" V 2 obj ctor Unit.S 0 1 1 8 1 1" l+
  s" V 3 usize num 5" l+  s" U 2 1 3" l+  s" V 4 u64 num 9" l+  s" W 2 2 0 4 u64" l+
  s" V 5 usize uproj 1 2" l+  s" V 6 u64 sproj 2 0 2" l+  s" X 2" l+  s" R 6" l+
s" F Unit.usize usize 1 1 1 tobj" l+  s" V 2 obj ctor Unit.S 0 1 1 8 1 1" l+
  s" V 3 usize num 5" l+  s" U 2 1 3" l+  s" V 5 usize uproj 1 2" l+  s" R 5" l+
s" F Unit.tagged tobj 1 1 1 tobj" l+  s" V 2 obj ctor Unit.P 0 1 0 0 1 1" l+  s" T 2 3" l+
  s" C Unit.P 2 obj 2" l+  s" A Unit.P 3 1 0 0" l+  s" V 3 tobj num 30" l+  s" R 3" l+
  s" O" l+  s" V 4 tobj num 40" l+  s" R 4" l+
s" F Unit.reuse tobj 1 1 1 tobj" l+  s" V 2 obj ctor Unit.P 0 1 0 0 1 1" l+
  s" V 3 u8 isShared 2" l+  s" V 4 obj reset 1 2" l+
  s" V 5 obj reuse 4 Unit.P 1 1 0 0 1 1 1" l+  s" C Unit.P 5 obj 2" l+
  s" A Unit.P 1 1 0 0" l+  s" V 6 tobj proj 0 5" l+  s" R 6" l+  s" O" l+  s" Z" l+
s" F Unit.shared u8 1 1 1 tobj" l+  s" V 2 obj ctor Unit.P 0 1 0 0 1 1" l+
  s" I 2 1 1 0" l+  s" V 3 u8 isShared 2" l+  s" R 3" l+
s" F Unit.papply tobj 1 1 1 tobj" l+  s" V 2 obj pap Unit.add3 0" l+
  s" V 3 tobj ap 2 1 1" l+  s" R 3" l+
s" F Unit.never tobj 1 1 1 tobj" l+  s" Z" l+
s" F Unit.nocase tobj 1 1 1 tobj" l+  s" C Unit.P 1 obj 0" l+
s" F Unit.boxed tobj 1 1 1 u64" l+  s" V 2 tobj box u64 1" l+  s" R 2" l+
s" F Unit.unboxed u64 1 1 1 tobj" l+  s" V 2 u64 unbox 1" l+  s" R 2" l+
s" F Unit.seven tobj 0" l+  s" V 1 tobj num 7" l+  s" R 1" l+
s" F Unit.hello obj 0" l+  s" V 1 obj str hi%20there" l+  s" R 1" l+
s" F Unit.big tobj 0" l+  s" V 1 tobj num 99999999999999999999" l+  s" R 1" l+
s" F Unit.mkTen obj 1 1 1 obj" l+  s" V 2 tobj num 10" l+
  s" V 3 obj ctor EStateM.Result.ok 0 1 0 0 1 2" l+  s" R 3" l+
s" F Unit.ten tobj 0" l+  s" V 1 tobj num 0" l+  s" R 1" l+
s" E Unit.noC tobj 1 1 1 struct Unit.St 2 u8 u64 2 standard llvm lean_x opaque" l+
s" E Unit.imm tobj 0 1 standard all lean_il_test_imm" l+
s" F Unit.callImm tobj 0" l+  s" V 1 tobj fap Unit.imm 0" l+  s" R 1" l+
s" F Unit.unboxU8 u8 1 1 1 tobj" l+  s" V 2 u8 unbox 1" l+  s" R 2" l+
s" F Unit.maxU64 u64 0" l+  s" V 1 u64 num 18446744073709551615" l+  s" R 1" l+
s" F Unit.inc2 u8 1 1 1 tobj" l+  s" V 2 obj ctor Unit.P 0 1 0 0 1 1" l+
  s" I 2 2 1 0" l+  s" V 3 u8 isShared 2" l+  s" R 3" l+
s" F Unit.f32 tobj 1 1 1 tobj" l+  s" V 2 float32 sproj 0 0 1" l+  s" V 3 tobj num 0" l+
  s" R 3" l+
s" F Unit.reuse2 tobj 1 1 1 tobj" l+  s" V 2 obj ctor Unit.P 0 1 0 0 1 1" l+
  s" V 4 obj reset 1 2" l+  s" V 5 obj reuse 4 Unit.P 0 1 0 0 0 1 1" l+
  s" V 6 tobj proj 0 5" l+  s" R 6" l+
s" F Unit.ap17 tobj 1 1 1 tobj" l+
  s" V 2 tobj ap 1 17 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1" l+  s" R 2" l+
s" F Unit.sized obj 1 1 1 tobj" l+  s" V 2 obj ctor Unit.S2 0 1 2 8 1 1" l+
  s" V 3 usize num 5" l+  s" U 2 1 3" l+  s" U 2 2 3" l+  s" R 2" l+
\ review tr-p2: H1 (a void parameter left out), L1 (persistent counts), L2
\ (del of a scalar), L4 (16 and 17 arguments), L7 (a UInt64 past 2^63
\ boxed), M5 (reset of a shared object), M1 (isShared of a persistent one)
s" E Unit.addW tobj 3 1 1 tobj 2 1 tobj 3 0 void 1 standard all lean_nat_add" l+
s" F Unit.callW tobj 1 1 1 tobj" l+  s" V 2 tobj fap Unit.addW 3 1 1 _" l+  s" R 2" l+
s" F Unit.incPersistent u8 1 1 1 tobj" l+  s" V 2 obj ctor Unit.P 0 1 0 0 1 1" l+
  s" I 2 1 1 1" l+  s" V 3 u8 isShared 2" l+  s" R 3" l+
s" F Unit.decPersistent u8 1 1 1 tobj" l+  s" V 2 obj ctor Unit.P 0 1 0 0 1 1" l+
  s" I 2 1 1 0" l+  s" D 2 1 1 1" l+  s" V 3 u8 isShared 2" l+  s" R 3" l+
s" F Unit.delScalar tobj 1 1 1 tobj" l+  s" X 1" l+  s" R 1" l+
s" F Unit.first16 tobj 16 1 1 tobj 2 1 tobj 3 1 tobj 4 1 tobj 5 1 tobj 6 1 tobj 7 1 tobj 8 1 tobj 9 1 tobj 10 1 tobj 11 1 tobj 12 1 tobj 13 1 tobj 14 1 tobj 15 1 tobj 16 1 tobj" l+  s" R 1" l+
s" F Unit.ap16 tobj 1 1 1 tobj" l+  s" V 2 obj pap Unit.first16 0" l+
  s" V 3 tobj ap 2 16 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1" l+  s" R 3" l+
s" F Unit.apOver tobj 1 1 1 tobj" l+  s" V 2 obj pap Unit.first16 0" l+
  s" V 3 tobj ap 2 17 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1" l+  s" R 3" l+
s" F Unit.boxedBig tobj 0" l+  s" V 1 u64 num 18446744073709551615" l+
  s" V 2 tobj box u64 1" l+  s" R 2" l+
s" F Unit.keepOld tobj 1 1 1 tobj" l+  s" V 2 obj ctor Unit.P 0 1 0 0 1 1" l+
  s" I 2 1 1 0" l+  s" V 3 tobj num 5" l+  s" V 4 obj reset 1 2" l+
  s" V 5 obj reuse 4 Unit.P 0 1 0 0 0 1 3" l+  s" V 6 tobj proj 0 2" l+  s" R 6" l+
s" F Unit.pobj obj 0" l+  s" V 1 obj ctor Unit.P 0 1 0 0 1 _" l+  s" R 1" l+
s" F Unit.sharedConst u8 0" l+  s" V 1 obj fap Unit.pobj 0" l+  s" V 2 u8 isShared 1" l+
  s" R 2" l+
\ The last initialisations: Unit.bad's IO action fails, so Unit.afterBad is not
\ initialised, as EmitC's emitDeclInit returns at the first error (the review of the S1
\ fix round, M1).
s" F Unit.bad obj 1 1 1 obj" l+  s" V 2 obj ctor EStateM.Result.error 1 1 0 0 1 1" l+
  s" R 2" l+
s" F Unit.afterBad tobj 0" l+  s" V 1 tobj num 5" l+  s" R 1" l+
\ The forms that save a slot, a call or a jump: an object with a constructor without fields
\ first, last or before a default compared with its box; three alternatives on a scalar and
\ on an object; one alternative, which looks at nothing; a constructor without fields as a
\ value, a field and a jump's argument.
s" F Unit.enumFirst tobj 1 1 1 tobj" l+  s" C Unit.E 1 tobj 2" l+  s" A Unit.no 0 0 0 0" l+
  s" V 2 tobj num 10" l+  s" R 2" l+  s" A Unit.yes 1 1 0 0" l+  s" V 3 tobj proj 0 1" l+
  s" R 3" l+
s" F Unit.enumLast tobj 1 1 1 tobj" l+  s" C Unit.L 1 tobj 2" l+  s" A Unit.node 0 1 0 0" l+
  s" V 2 tobj proj 0 1" l+  s" R 2" l+  s" A Unit.leaf 1 0 0 0" l+  s" V 3 tobj num 20" l+
  s" R 3" l+
s" F Unit.enumElse tobj 1 1 1 tobj" l+  s" C Unit.L 1 tobj 2" l+  s" A Unit.leaf 1 0 0 0" l+
  s" V 2 tobj num 30" l+  s" R 2" l+  s" O" l+  s" V 3 tobj num 40" l+  s" R 3" l+
s" F Unit.three tobj 1 1 1 u8" l+  s" C Unit.T 1 u8 3" l+  s" A Unit.a 0 0 0 0" l+
  s" V 2 tobj num 100" l+  s" R 2" l+  s" A Unit.b 1 0 0 0" l+  s" V 3 tobj num 101" l+
  s" R 3" l+  s" A Unit.c 2 0 0 0" l+  s" V 4 tobj num 102" l+  s" R 4" l+
s" F Unit.threeObj tobj 1 1 1 tobj" l+  s" C Unit.T 1 tobj 3" l+  s" A Unit.a 0 0 0 0" l+
  s" V 2 tobj num 100" l+  s" R 2" l+  s" A Unit.b 1 1 0 0" l+  s" V 3 tobj proj 0 1" l+
  s" R 3" l+  s" O" l+  s" V 4 tobj num 102" l+  s" R 4" l+
s" F Unit.lone tobj 1 1 1 tobj" l+  s" C Unit.P 1 obj 1" l+  s" A Unit.P 0 1 0 0" l+
  s" V 2 tobj num 50" l+  s" R 2" l+
s" F Unit.enumValue tobj 1 1 1 tobj" l+  s" V 2 tobj ctor Unit.E 4 0 0 0 0" l+  s" R 2" l+
s" F Unit.enumField tobj 1 1 1 tobj" l+  s" V 2 tobj ctor Unit.E 4 0 0 0 0" l+
  s" V 3 obj ctor Unit.P 0 2 0 0 2 1 2" l+  s" V 4 tobj proj 1 3" l+  s" R 4" l+
\ Slots: the variables of the join point's body, of what comes before it and of each
\ alternative share theirs, the parameters keep their own; a value passed on by a jump.
s" F Unit.slots tobj 2 1 1 tobj 2 1 tobj" l+  s" J 1 1 3 0 tobj" l+
  s" V 4 tobj fap Unit.natAdd 2 3 3" l+  s" V 5 tobj fap Unit.natAdd 2 4 1" l+  s" R 5" l+
  s" V 6 tobj fap Unit.natAdd 2 1 2" l+  s" V 7 tobj fap Unit.natAdd 2 6 1" l+
  s" V 8 u8 fap Unit.natDecEq 2 7 2" l+  s" C Bool 8 u8 2" l+  s" A Bool.false 0 0 0 0" l+
  s" V 9 tobj fap Unit.natAdd 2 7 6" l+  s" G 1 1 9" l+  s" A Bool.true 1 0 0 0" l+
  s" V 11 tobj fap Unit.natAdd 2 6 7" l+  s" V 12 tobj fap Unit.natAdd 2 11 6" l+
  s" G 1 1 12" l+
s" F Unit.jump2 tobj 2 1 1 tobj 2 1 tobj" l+  s" J 1 2 3 0 tobj 4 0 tobj" l+
  s" V 5 tobj fap Unit.natSub 2 3 4" l+  s" R 5" l+
  s" V 6 tobj fap Unit.natAdd 2 1 1" l+  s" G 1 2 6 2" l+
\ A join point without parameters: its body's slots are free after it, but not the slot of a
\ variable from before it; and a value the next statement's jump does not pass.
s" F Unit.joinNone tobj 2 1 1 tobj 2 1 tobj" l+  s" V 3 tobj fap Unit.natAdd 2 1 2" l+
  s" J 1 0" l+  s" R 3" l+  s" V 4 tobj fap Unit.natAdd 2 3 3" l+
  s" V 5 u8 fap Unit.natDecEq 2 4 1" l+  s" G 1 0" l+
s" F Unit.jumpOther tobj 2 1 1 tobj 2 1 tobj" l+  s" J 1 1 3 0 tobj" l+  s" R 3" l+
  s" V 4 tobj fap Unit.natAdd 2 1 2" l+  s" G 1 1 2" l+
s" Y Unit.add3 1 Nat Nat" l+
s" X Unit.add3 Unit.add3" l+
s" B Unit.add3 Unit.add3" l+
s" N init Unit.ten Unit.mkTen" l+
s" N init Unit.bad %" l+
s" end 1 52 7" l+
}seed 2constant forms-seed
\ Runtime words shadowed for these tests (the later definition in lf-rt is
\ found): is-shared is lean_is_shared by the naming rule, which isShared
\ must not compile (review tr-p2 M1); apply-m THROWs, so a call of 16
\ arguments must compile apply-16 (closureMaxArgs, L4).
-4499 constant apply-m-throw
get-current lf-rt set-current
: is-shared ( o -- u8 ) -4498 throw ;
: apply-m ( f x1 .. xn n -- x ) apply-m-throw throw ;
set-current
\ Gforth 1.0's source positions are off while a body compiles and on again after it, a body
\ that fails too (a host without them: 0, always equal).
[defined] xt-location [if] : positions@ ( -- xt ) ['] xt-location defer@ ;
[else] : positions@ ( -- 0 ) 0 ; [then]
positions@ constant positions-before
: positions-in ( -- xt ) ['] positions@ without-positions ;
T{ positions-in dup 0= swap ' noop = or positions@ positions-before = -> true true }T
: thrown-in ( -- code ) -77 ['] throw ['] without-positions catch nip nip ;
T{ thrown-in positions@ positions-before = -> -77 true }T
T{ forms-seed loaded -> outcome-ok }T
T{ 5 box lean' Unit.add3 execute -> 8 box }T
T{ 6 box lean' Unit.twice execute -> 12 box }T
T{ 100000 box 0 box lean' Unit.count execute -> 100000 box }T
T{ 0 box lean' Unit.pick execute 4 box lean' Unit.pick execute -> 20 box 8 box }T
T{ 1 box lean' Unit.scalars execute 1 box lean' Unit.usize execute -> 9 5 }T
T{ 1 box lean' Unit.tagged execute -> 30 box }T
T{ 77 box lean' Unit.reuse execute -> 77 box }T
T{ 1 box lean' Unit.shared execute 0<> -> true }T
T{ 2 box lean' Unit.papply execute -> 5 box }T
T{ 1 box lean' Unit.never caught1 -> rt-internal-panic }T
T{ 1 box lean' Unit.nocase caught1 -> rt-internal-panic }T
T{ 3 lean' Unit.boxed execute unbox-uint64 -> 3 }T
T{ 3 box-uint64 lean' Unit.unboxed execute -> 3 }T
T{ lean' Unit.seven execute @ lean' Unit.ten execute @ -> 7 box 10 box }T
T{ lean' Unit.hello execute @ string-size -> 9 }T
T{ ld load-inits -> 9 1 }T   \ Unit.bad fails; Unit.big is made by cstr-to-nat
\ The initialisation stopped at Unit.bad: Unit.afterBad's cell holds nothing.
T{ lean' Unit.afterBad execute @ ld load-failed info-name@ s" Unit.bad" compare -> 0 0 }T
T{ lean' Unit.big execute @ s" 99999999999999999999" cstr-to-nat nat-dec-eq -> 1 }T
T{ 5 box lean' Unit.callW execute -> 10 box }T
T{ 1 box lean' Unit.incPersistent execute 1 box lean' Unit.decPersistent execute -> 0 1 }T
T{ 7 box lean' Unit.delScalar execute -> 7 box }T
T{ 9 box lean' Unit.ap16 execute 9 box lean' Unit.apOver caught1 -> 9 box apply-m-throw }T
T{ lean' Unit.boxedBig execute @ unbox-uint64 -> -1 }T
T{ 4 box lean' Unit.keepOld execute lean' Unit.sharedConst execute @ -> 4 box 1 }T
T{ lean' Unit.callImm execute @ lean' Unit.maxU64 execute @ -> 43 -1 }T
T{ 5 box lean' Unit.unboxU8 execute 1 box lean' Unit.inc2 execute 0<> -> 5 true }T
T{ 77 box lean' Unit.reuse2 execute -> 77 box }T
\ The bytes of a constructor: header, one object, two usizes, 8 scalar bytes.
T{ 1 box lean' Unit.sized execute dup cs-sz swap ptr-other -> 40 1 }T
\ An object of tag t with one field.
: one-field ( x t -- o ) 1 0 alloc-ctor tuck 0 rot ctor-set ;
T{ 0 box lean' Unit.enumFirst execute 5 box 1 one-field lean' Unit.enumFirst execute
   -> 10 box 5 box }T
T{ 1 box lean' Unit.enumLast execute 6 box 0 one-field lean' Unit.enumLast execute
   -> 20 box 6 box }T
T{ 1 box lean' Unit.enumElse execute 0 box lean' Unit.enumElse execute
   7 box 0 one-field lean' Unit.enumElse execute -> 30 box 40 box 40 box }T
T{ 0 lean' Unit.three execute 1 lean' Unit.three execute 2 lean' Unit.three execute
   -> 100 box 101 box 102 box }T
T{ 0 box lean' Unit.threeObj execute 8 box 1 one-field lean' Unit.threeObj execute
   2 box lean' Unit.threeObj execute -> 100 box 8 box 102 box }T
T{ 9 box 0 one-field lean' Unit.lone execute -> 50 box }T
T{ 3 box lean' Unit.enumValue execute 3 box lean' Unit.enumField execute -> 4 box 4 box }T
T{ 3 box 5 box lean' Unit.slots execute 0 box 4 box lean' Unit.slots execute
   -> 41 box 24 box }T
T{ 5 box 3 box lean' Unit.jump2 execute -> 7 box }T
T{ 5 box 3 box lean' Unit.joinNone execute 5 box 3 box lean' Unit.jumpOther execute
   -> 8 box 3 box }T
T{ s" Unit.add3" info-find info-sig @ cell-count s" 1 Nat Nat" compare -> 0 }T
T{ s" Unit.add2" info-find info-skip @ s" Unit.add2" info-find info-kind @ -> 1 info-extern }T
T{ s" Unit.addW" info-find info-skip @ -> 4 }T

\ ---- each reason a declaration does not compile
: fails ( -- c-addr u ) seed{ s" M Unit.B 0" l+ ;
fails
s" F Unit.callsNothing tobj 1 1 1 tobj" l+  s" V 2 tobj fap Unit.noSuch 1 1" l+  s" R 2" l+
s" F Unit.callsFailed tobj 1 1 1 tobj" l+  s" V 2 tobj fap Unit.callsNothing 1 1" l+
  s" R 2" l+
s" F Unit.decTwo tobj 1 1 1 tobj" l+  s" D 1 2 1 0" l+  s" R 1" l+
s" F Unit.outside tobj 1 1 1 tobj" l+  s" R 99" l+
s" F Unit.unknownForward tobj 1 1 1 tobj" l+  s" V 2 tobj fap Unit.forward 1 1" l+  s" R 2" l+
s" Q Unit.forward 1" l+
s" F Unit.forward tobj 1 1 1 tobj" l+  s" R 77" l+
\ review tr-p2 M2: a jump, a call and a partial application of the wrong arity
s" F Unit.badJmp tobj 1 1 1 tobj" l+  s" J 1 1 2 0 tobj" l+  s" R 2" l+  s" G 1 2 1 1" l+
s" F Unit.badFap tobj 1 1 1 tobj" l+  s" V 2 tobj fap Unit.add3 2 1 1" l+  s" R 2" l+
s" F Unit.papFull tobj 1 1 1 tobj" l+  s" V 2 obj pap Unit.add3 1 1" l+  s" R 2" l+
s" F Unit.unassigned tobj 1 1 1 tobj" l+  s" V 3 tobj num 1" l+  s" R 2" l+
s" F Unit.callsGhost tobj 1 1 1 tobj" l+  s" V 2 tobj fap Unit.ghost 1 1" l+  s" R 2" l+
s" F Unit.papFailed tobj 1 1 1 tobj" l+  s" V 2 obj pap Unit.callsNothing 0" l+  s" R 2" l+
s" F Unit.papConst tobj 1 1 1 tobj" l+  s" V 2 obj pap Unit.seven 0" l+  s" R 2" l+
s" F Unit.badSproj tobj 1 1 1 tobj" l+  s" V 2 obj sproj 0 0 1" l+  s" R 2" l+
s" F Unit.noJoin tobj 1 1 1 tobj" l+  s" V 3 tobj num 0" l+  s" G 2 0" l+
s" F Unit.huge tobj 0" l+  s" V 100000 tobj num 1" l+  s" R 100000" l+
s" Q Unit.forward2 1" l+
s" F Unit.callsForward tobj 1 1 1 tobj" l+  s" V 2 tobj fap Unit.forward2 1 1" l+  s" R 2" l+
s" F Unit.forward2 tobj 1 1 1 tobj" l+  s" R 77" l+
s" F Unit.c2 tobj 0" l+  s" V 1 tobj num 0" l+  s" R 1" l+
s" N init Unit.c2 Unit.callsNothing" l+
s" E Unit.refuse tobj 0 1 standard all lean_il_test_refuse" l+
s" F Unit.callsRefuse tobj 0" l+  s" V 1 tobj fap Unit.refuse 0" l+  s" R 1" l+
\ An index bound twice (review of tr-speed, M1): in one path, in two arms, a value known,
\ in a slot or passed, a parameter, a join point's parameter, and a join point.
s" F Unit.twiceAssigned tobj 1 1 1 tobj" l+  s" V 2 tobj num 1" l+  s" V 2 tobj num 2" l+
  s" R 2" l+
s" F Unit.twiceArms tobj 1 1 0 u8" l+  s" C Bool 1 u8 2" l+  s" A Bool.false 0 0 0 0" l+
  s" V 2 tobj num 100" l+  s" R 2" l+  s" A Bool.true 1 0 0 0" l+
  s" V 2 tobj num 101" l+  s" R 2" l+
s" F Unit.twiceSlot tobj 1 1 1 tobj" l+  s" V 2 tobj fap Unit.natAdd 2 1 1" l+
  s" V 2 tobj fap Unit.natAdd 2 2 1" l+  s" V 3 tobj fap Unit.natAdd 2 2 1" l+  s" R 3" l+
s" F Unit.twicePassed tobj 2 1 0 u8 2 1 tobj" l+  s" C Bool 1 u8 2" l+
  s" A Bool.false 0 0 0 0" l+  s" V 3 tobj fap Unit.natAdd 2 2 2" l+  s" R 3" l+
  s" A Bool.true 1 0 0 0" l+  s" V 3 tobj fap Unit.natAdd 2 2 2" l+  s" R 3" l+
s" F Unit.twiceParam tobj 1 1 1 tobj" l+  s" V 1 tobj num 1" l+  s" R 1" l+
s" F Unit.twiceJoinParam tobj 1 1 1 tobj" l+  s" J 1 1 1 0 tobj" l+  s" R 1" l+
  s" G 1 1 1" l+
s" F Unit.twiceJoin tobj 1 1 1 tobj" l+  s" J 1 0" l+  s" R 1" l+  s" J 1 0" l+  s" R 1" l+
  s" G 1 0" l+
\ A passed value read in another arm, which never had it.
s" F Unit.passedRead tobj 2 1 0 u8 2 1 tobj" l+  s" C Bool 1 u8 2" l+
  s" A Bool.false 0 0 0 0" l+  s" V 3 tobj fap Unit.natAdd 2 2 2" l+  s" R 3" l+
  s" A Bool.true 1 0 0 0" l+  s" R 3" l+
s" end 1 28 1" l+
}seed loaded constant fails-outcome
: whys ( -- callee type other ) ld load-emitter dup why-callee emit-count
  over why-type emit-count rot why-other emit-count ;
T{ fails-outcome -> outcome-ok }T
\ (Unit.forward, called before its Q record: known once the seed is read, so no failure
\ of its caller, compiled after that.)
ld load-all
T{ whys positions@ positions-before = -> 3 2 17 true }T
\ Each of those eight is refused by its own fault, not only counted.
: kind-of ( "name" -- kind ) parse-name info-find info-kind @ ;
T{ kind-of Unit.twiceAssigned kind-of Unit.twiceArms kind-of Unit.twiceSlot
   kind-of Unit.twicePassed -> info-failed info-failed info-failed info-failed }T
T{ kind-of Unit.twiceParam kind-of Unit.twiceJoinParam kind-of Unit.twiceJoin
   kind-of Unit.passedRead -> info-failed info-failed info-failed info-failed }T
T{ s" Unit.badJmp" info-find info-kind @ s" Unit.papFull" info-find info-kind @
   -> info-failed info-failed }T
T{ ld load-emitter why-room emit-count ld load-inits -> 1 9 2 }T
\ The first failed initialisation is kept for run's stop (review tr-s1 H1).
T{ ld load-failed info-name@ s" Unit.bad" compare -> 0 }T
T{ 1 box lean' Unit.callsForward caught1 -> decl-failed-throw }T
T{ s" Unit.callsNothing" info-find info-kind @ -> info-failed }T
T{ 1 box lean' Unit.callsFailed caught1 -> decl-failed-throw }T

\ ---- emit.fs's interface on its own
T{ ld load-emitter emit-stats 2drop 2drop -> }T
T{ ld load-emitter s" Unit.fwdCell" 0 emit-forward s" Unit.fwdCell" info-find info-kind @
   -> info-constant }T
T{ ld load-emitter s" Unit.fwdWord" 2 emit-forward s" Unit.fwdWord" info-find info-arity @
   -> 2 }T
T{ ld load-emitter s" Unit.add3" 1 emit-forward s" Unit.add3" info-find info-kind @
   -> info-function }T

\ ---- malformed seeds: closed, at their line
: bad-seed ( c-addr u -- outcome line ) l+ }seed loaded ld load-line ;
: body-of ( -- ) seed{ s" M Unit.C 0" l+ s" F Unit.m tobj 1 1 1 tobj" l+ ;
T{ 0 s# ! s" lfseed 3 4.35.0 eb6cafb7290e8bd5f2937522d8d804f58f02bafc u" bad-seed
   -> outcome-invalid 1 }T
\ format 1, before closed terms were marked (L records, part P3b)
T{ 0 s# ! s" lfseed 1 4.35.0 eb6cafb7290e8bd5f2937522d8d804f58f02bafc u" bad-seed
   -> outcome-invalid 1 }T
\ review tr-p2 L5: a seed of another Lean version or githash
T{ 0 s# ! s" lfseed 2 4.34.0 eb6cafb7290e8bd5f2937522d8d804f58f02bafc u" bad-seed
   -> outcome-invalid 1 }T
T{ 0 s# ! s" lfseed 2 4.35.0 eb6cafb7290e8bd5f2937522d8d804f58f02bafd u" bad-seed
   -> outcome-invalid 1 }T
: versioned ( c-addr u -- outcome line ) 0 s# ! l+ s" M V.A 0" l+ s" end 1 0 0" l+ }seed
  loaded ld load-line ;
T{ s" lfseed 2 4.34.0 eb6cafb7290e8bd5f2937522d8d804f58f02bafc u" versioned
   -> outcome-invalid 1 }T
T{ s" lfseed 2 4.35.0 eb6cafb7290e8bd5f2937522d8d804f58f02bafd u" versioned
   -> outcome-invalid 1 }T
T{ s" lfseed 1 4.35.0 eb6cafb7290e8bd5f2937522d8d804f58f02bafc u" versioned
   -> outcome-invalid 1 }T
T{ s" lfseed 2 4.35.0 eb6cafb7290e8bd5f2937522d8d804f58f02bafc u" versioned drop -> outcome-ok }T
\ review tr-p2 M3: variable, join point and argument indexes of 2^24 or more
\ (Bodies read whole as they come, by load-verbose; else at their first use, below.)
100000 load-new drop constant vl  vl load-verbose
: bad-body ( c-addr u -- outcome line )
  l+ s" R 1" l+ s" end 1 1 0" l+ }seed true vl load-seed vl load-line ;
T{ body-of s" V 16777216 tobj num 5" bad-body -> outcome-invalid 4 }T
T{ body-of s" V 2305843009213693952 tobj num 5" bad-body -> outcome-invalid 4 }T
T{ body-of s" R 16777216" bad-body -> outcome-invalid 4 }T
T{ body-of s" G 16777216 0" bad-body -> outcome-invalid 4 }T
T{ body-of s" V 2 tobj proj 0 16777216" bad-body -> outcome-invalid 4 }T
T{ seed{ s" M Unit.E 0" l+ s" F Unit.bigVar tobj 1 1 1 tobj" l+ s" V 16777215 tobj num 5" l+
   s" R 16777215" l+ s" end 1 1 0" l+ }seed loaded -> outcome-ok }T
T{ 0 s# ! }seed loaded -> outcome-invalid }T
T{ body-of s" Q 1" bad-seed -> outcome-invalid 4 }T
T{ seed{ s" F Unit.m bogus 0" bad-seed -> outcome-invalid 2 }T
T{ body-of s" V 2 tobj frob 1" bad-body -> outcome-invalid 4 }T
T{ body-of s" V 2 tobj" bad-body -> outcome-invalid 4 }T
T{ body-of s" R 1 2" bad-body -> outcome-invalid 4 }T
T{ seed{ s" F Unit.m tobj 99999999" bad-seed -> outcome-invalid 2 }T
T{ seed{ s" end 1 5 0" bad-seed -> outcome-invalid 2 }T
T{ seed{ s" M Unit.C 0" bad-seed -> outcome-invalid 2 }T
T{ seed{ s" F Unit%zz tobj 0" bad-seed -> outcome-invalid 2 }T
T{ seed{ s" F Unit.m tobj 1 1 2 tobj" bad-seed -> outcome-invalid 2 }T
T{ seed{ s" F Unit.m tobj x" bad-seed -> outcome-invalid 2 }T
T{ body-of s" C Bool 1 u8 1" l+ s" B" bad-seed -> outcome-invalid 5 }T
T{ body-of s" RR 1" bad-body -> outcome-invalid 4 }T
T{ body-of s" V 2 tobj num 12a" bad-body -> outcome-invalid 4 }T
T{ seed{ s" E Unit.e tobj 0 1 bogus" bad-seed -> outcome-invalid 2 }T
T{ seed{ s" Q Unit%zz 1" bad-seed -> outcome-invalid 2 }T
T{ seed{ s" Q Unit.q x" bad-seed -> outcome-invalid 2 }T
\ The records the loader reads (the done check of the bridge, 2026-12-19): a field too
\ many or too few, a kind or a type that is none, a letter that is no record, and a name
\ no F, E or Q record declared, each refused at its line.
\ (Each seed ends well, so that only the record can refuse it.)
: rec-ends ( c-addr u end-addr end-u -- outcome line ) 2>r seed{ s" M Unit.R 0" l+ l+ 2r>
  bad-seed ;
: rec-of ( c-addr u -- outcome line ) s" end 1 0 0" rec-ends ;
: m-of ( c-addr u -- outcome line ) s" end 2 0 0" rec-ends ;
T{ s" X Unit.add3 lean_il_x extra" rec-of -> outcome-invalid 3 }T
T{ s" X Unit.add3" rec-of -> outcome-invalid 3 }T
T{ s" X No.Such.Decl lean_il_x" rec-of -> outcome-invalid 3 }T
T{ s" Y Unit.add3 0 Nat Nat" rec-of -> outcome-invalid 3 }T
T{ s" Y Unit.add3 1 Nat" rec-of -> outcome-invalid 3 }T
T{ s" Y Unit.add3 1 Nat Tree" rec-of -> outcome-invalid 3 }T
T{ s" Y Unit.add3 1 Nat List" rec-of -> outcome-invalid 3 }T
T{ s" Y Unit.add3 x Nat" rec-of -> outcome-invalid 3 }T
T{ s" Y No.Such.Decl 1 Nat Nat" rec-of -> outcome-invalid 3 }T
T{ s" N init Unit.ten Unit.mkTen extra" rec-of -> outcome-invalid 3 }T
T{ s" N boot Unit.ten Unit.mkTen" rec-of -> outcome-invalid 3 }T
T{ s" N init No.Such.Decl %" rec-of -> outcome-invalid 3 }T
T{ s" N init Unit.ten No.Such.Decl" rec-of -> outcome-invalid 3 }T
T{ s" M Unit.S 2 Init" m-of -> outcome-invalid 3 }T
T{ s" M Unit.S 0 Init" m-of -> outcome-invalid 3 }T
T{ s" M Unit.S 1 Init" m-of -> outcome-ok 4 }T
T{ s" Q Unit.q 1 2" rec-of -> outcome-invalid 3 }T
T{ s" B Unit.add3 Unit.add3 extra" rec-of -> outcome-invalid 3 }T
T{ s" B Unit.add3" rec-of -> outcome-invalid 3 }T
T{ s" K Unit.add3" rec-of -> outcome-invalid 3 }T
T{ s" L Unit.lz extra" rec-of -> outcome-invalid 3 }T
T{ s" B Unit.add3 Unit.add3" rec-of -> outcome-ok 4 }T
T{ s" lfseed 2 4.35.0 eb6cafb7290e8bd5f2937522d8d804f58f02bafc u v" versioned
   -> outcome-invalid 1 }T
T{ seed{ s" M Unit.R 0" l+ s" F Unit.rr tobj 0" l+ s" V 1 tobj num 0" l+ s" R 1" l+
   s" Y Unit.rr 2 List Prod Nat Bool Option Nat Nat" l+ s" X Unit.rr lean_il_test_rr" l+
   s" B Unit.rr Unit.rr" l+ s" M Unit.S 1 Init" l+ s" end 2 1 0" l+ }seed loaded
   s" Unit.rr" info-find info-sig @ cell-count nip -> outcome-ok 35 }T
: deep ( -- c-addr u ) body-of 257 0 do s" J 1 0" l+ loop s" R 1" l+ }seed ;
T{ s" /nonexistent/il-unit.seed" loaded ok? -> false }T
\ (An arena without room for a declaration's first line.)
64 load-new drop constant small-ld
T{ deep false small-ld load-seed -> outcome-full }T
small-ld load-free
\ A struct type nested past the depth limit (review tr-p2, section 2).
: deep-ty ( n -- c-addr u ) seed{ s" M Unit.D 0" l+ s" F Unit.deepTy " text+
  0 ?do s" struct S 1 " text+ loop s" u8 0" l+ s" V 1 tobj num 1" l+ s" R 1" l+
  s" end 1 1 0" l+ }seed ;
T{ 257 deep-ty loaded ld load-line -> outcome-full 3 }T
T{ 256 deep-ty loaded -> outcome-ok }T

\ ---- seed-read.fs's interface: the header's example on the fixture seed
create sr /seed allot  1000000 il-arena-new drop constant ar2
: f-records ( -- n ) 0 begin sr seed-record drop ?dup while [char] F = - repeat ;
T{ s" tests/il/fixtures/run.seed" ar2 sr seed-open f-records sr seed-totals
   sr seed-close -> outcome-ok 390 31 390 76 }T
T{ s" tests/il/fixtures/run.seed" ar2 sr seed-open drop sr seed-record nip
   sr seed-rest s" Init.Prelude 0" compare sr seed-line# sr seed-close
   -> outcome-ok 0 2 }T

\ A declaration record kept (its arena stays), for the sealed emitter's test at the end:
\ of a seed this file never loads, so that only the seal can refuse it.
create sr3 /seed allot
: f-decl ( -- decl ) begin sr3 seed-record drop [char] F = until sr3 seed-decl @ ;
s" tests/il/fixtures/init-fail.seed" ar2 sr3 seed-open drop f-decl constant a-decl
\ ---- bodies compiled at their first use (src/il/stubs.fs; load.fs reads each again)
\ The header's example of stubs.fs: a record of a maker, called by its stub.
: plus1 ( n -- n' ) 1+ ;
variable makes
: make-plus1 ( info -- ) 1 makes +! ['] plus1 swap info-xt ! ;
lf-il-private order+
s" Stub.f" info-make constant stub-f
T{ ' make-plus1 stub-f info-maker !  stub-f function-stub  stub-f info-xt @ 41 swap execute
   stub-f info-maker @ makes @ -> 42 0 1 }T
T{ stub-f made stub-f = makes @ -> true 1 }T   \ made once
\ A maker that THROWs stays, and runs again at the next use.
: make-throw ( info -- ) 1 makes +! drop -4498 throw ;
\ A function's word replaced: made first, the old word is what comes back, calls find the new.
s" Stub.r" info-make constant stub-r   0 makes !
T{ ' make-plus1 stub-r info-maker !  ' noop stub-r function-replaced ' plus1 =
   41 stub-r info-xt @ execute makes @ -> true 41 1 }T
s" Stub.t" info-make constant stub-t
T{ ' make-throw stub-t info-maker !  stub-t function-stub  0 makes !
   7 stub-t info-xt @ catch nip 7 stub-t info-xt @ catch nip makes @ -> -4498 -4498 2 }T
: lb-seed ( -- c-addr u ) seed{ s" M Lb.A 0" l+
  s" F Lb.h tobj 1 1 1 tobj" l+ s" R 1" l+
  s" F Lb.g tobj 1 1 1 tobj" l+ s" V 2 tobj fap Lb.c 0" l+ s" R 2" l+
  s" F Lb.c tobj 0" l+ s" V 1 tobj num 4" l+ s" R 1" l+
  s" L Lb.z" l+ s" F Lb.z tobj 0" l+ s" V 1 tobj num 6" l+ s" R 1" l+
  s" F Lb.f tobj 1 1 1 tobj" l+ s" V 2 tobj fap Lb.g 1 1" l+ s" V 3 tobj fap Lb.z 0" l+
  s" R 2" l+
  s" F Lb.bad tobj 1 1 1 tobj" l+ s" V 2 tobj fap Lb.none 1 1" l+ s" R 2" l+
  s" F Lb.uses tobj 1 1 1 tobj" l+ s" V 2 tobj fap Lb.bad 1 1" l+ s" R 2" l+
  s" L Lb.zbad" l+ s" F Lb.zbad tobj 0" l+ s" V 1 tobj fap Lb.none 0" l+ s" R 1" l+
  s" F Lb.reads tobj 1 1 1 tobj" l+ s" V 2 tobj fap Lb.zbad 0" l+ s" R 2" l+
  s" Q Lb.q 1" l+
  s" F Lb.usesQ tobj 1 1 1 tobj" l+ s" V 2 tobj fap Lb.q 1 1" l+ s" R 2" l+
  s" end 1 10 0" l+ }seed ;
: to-make? ( c-addr u -- flag ) info-find info-maker @ 0<> ;
: bodies ( ld -- n ) load-emitter emit-stats 2drop drop ;
1000000 load-new drop constant lb
\ Loaded and not initialised: nothing compiled, each record complete; the constant alone
\ is compiled to initialise it.
T{ lb-seed false lb load-seed lb bodies s" Lb.f" to-make? s" Lb.c" to-make?
   -> outcome-ok 0 true true }T
T{ s" Lb.f" info-find info-arity @ s" Lb.f" info-find info-kind @ s" Lb.c" info-find info-kind @
   s" Lb.f" info-find info-xt @ -> 1 info-function info-constant 0 }T
T{ lb load-init lb bodies s" Lb.c" to-make? s" Lb.z" to-make? -> outcome-ok 1 false true }T
\ The first call compiles the function called and leaves its callee a stub, compiled when
\ that is called; what nothing calls stays.
T{ s" Lb.f" il-find drop lb bodies s" Lb.g" to-make? -> 2 true }T
T{ 5 box s" Lb.f" il-find execute lb bodies s" Lb.g" to-make? s" Lb.h" to-make?
   -> 4 box 4 false true }T
T{ 5 box s" Lb.f" il-find execute lb bodies -> 4 box 4 }T
T{ 5 box s" Lb.f" il-find ' execute rs-checked -> 4 box }T
\ A body that does not compile: each call says so and THROWs, the first and the next, by a
\ stub and by a closed term's read.
: said ( xt -- c-addr u ) >string-execute ;
: throws ( c-addr u -- ) 1 box -rot il-find catch nip decl-failed-throw <> if ." other" then ;
: calls-bad ( -- ) s" Lb.uses" throws s" Lb.uses" throws ;
: reads-bad ( -- ) s" Lb.reads" throws ;
: calls-q ( -- ) s" Lb.usesQ" throws ;
T{ ' calls-bad said s\" call of a declaration that did not compile: Lb.bad\ncall of a declaration that did not compile: Lb.bad\n" compare -> 0 }T
T{ ' reads-bad said s\" call of a declaration that did not compile: Lb.zbad\n" compare -> 0 }T
\ A forward declaration (Q) that no F record followed: a call says so too.
T{ ' calls-q said s\" call of a declaration that did not compile: Lb.q\n" compare -> 0 }T
\ load-free compiles what is left: its words go on without the file.
T{ lb load-free s" Lb.h" to-make? 9 box s" Lb.h" il-find execute -> false 9 box }T
\ A seed file written over, or emptied, while the program runs: the body that was loaded is
\ compiled. (Each body stands behind 70,000 bytes, more than a reader takes at once.)
: x's ( n -- ) 0 ?do s" x" text+ loop ;
: lost-seed ( c-addr u -- c-addr u ) {: a u :} seed{ s" M Lost.A 0" l+
  s" F Lost.fill" text+ a u text+ s"  obj 0" l+ s" V 1 obj str " text+ 70000 x's s" " l+
  s" R 1" l+ s" F Lost." text+ a u text+ s"  tobj 1 1 1 tobj" l+ s" R 1" l+
  s" end 1 2 0" l+ }seed ;
: same-file ( -- ) -1 seed# +! ;   \ the next seed is written over the last one
: lost ( c-addr u -- code kind ) info-find dup function-stub
  1 box over info-xt @ catch nip swap info-kind @ ;
1000000 load-new drop constant ll
T{ s" a" lost-seed false ll load-seed  same-file s" b" lost-seed 2drop  s" Lost.a" lost
   -> outcome-ok 0 info-function }T
T{ s" c" lost-seed false ll load-seed  same-file seed{ }seed 2drop  s" Lost.c" lost
   -> outcome-ok 0 info-function }T
\ No file stays open for the programs that run: only the names of the texts are left.
lf-lib-private order+
: source-reader ( -- reader ) ll ld-sources @ src-seed seed-reader ;
T{ source-reader reader-fid @ ll ld-seed seed-reader reader-fid @ -> 0 0 }T
\ A text that is not the one read first (the file written over between the two readings):
\ the same name and form at the same place, one mark changed (the parameter's borrow
\ mark); no record at the place; a place outside. Never another body: a call THROWs.
: lost-at ( -- ud ) s" Lost.e" info-find info-at 2@ ;
: unborrow ( -- ) lost-at drop s" F Lost.e tobj 1 1 " nip + source-reader reader-from
  [char] 0 swap c! ;
T{ s" e" lost-seed false ll load-seed unborrow  s" Lost.e" lost
   -> outcome-ok decl-failed-throw info-failed }T
: moved ( c-addr u n -- ) >r info-find info-at dup 2@ r> m+ rot 2! ;
\ (No record begins at the place: the reader's own refusal.)
T{ s" g" lost-seed false ll load-seed s" Lost.g" 2dup 2 moved lost drop seed-thrown
   -> outcome-ok outcome-invalid true }T
\ (A record begins there, of another letter: the M line, which follows the header.)
: at-module ( c-addr u -- ) info-find info-at seed{ s# @ 0 rot 2! ;
T{ s" m" lost-seed false ll load-seed s" Lost.m" 2dup at-module lost
   -> outcome-ok decl-failed-throw info-failed }T
T{ s" h" lost-seed false ll load-seed s" Lost.h" 2dup 1000000 moved lost
   -> outcome-ok decl-failed-throw info-failed }T
\ The two halves of load-seed, and the hash between them (ADR 0039): what is read, hashed
\ and compiled are the same bytes, whatever becomes of the file in between.
create own-sum sha-digest-bytes allot
: file-sum ( c-addr u -- digest ) slurp-file own-sum span-sha256 own-sum ;
: swapped-between ( -- text same? records )
  s" p" lost-seed 2dup file-sum drop  ll load-text  ll load-sum own-sum same-digest?
  same-file s" q" lost-seed 2drop  ll load-records ;
T{ swapped-between  s" Lost.p" lost  s" Lost.q" info-find
   -> outcome-ok true outcome-ok 0 info-function 0 }T
\ A listener's hash is taken, not made again; it is told the bytes once.
variable tellings
: listener ( name-addr name-u c-addr u -- ) 2drop 2drop 1 tellings +!  own-sum bytes-sum! ;
: listened ( -- outcome digest? n )
  tellings off  ['] listener bytes-used!  s" r" lost-seed ll load-text  ll load-sum own-sum =
  0 bytes-used!  tellings @ ;
T{ listened ll load-records -> outcome-ok true 1 outcome-ok }T
\ (No such file; one that is no seed is read, and refused as a seed.)
T{ s" /nonexistent/x" ll load-text  s" /nonexistent/x" false ll load-seed -> outcome-invalid outcome-invalid }T
T{ s" AGENTS.md" ll load-text ll load-records -> outcome-ok outcome-invalid }T
\ The hash is of the text, whatever was read before it, and of every record.
T{ s" d" lost-seed false ll load-seed s" Lost.d" lost  ll ld-sources @ src-seed seed-hash@ 0<>
   -> outcome-ok 0 info-function true }T
order-

\ ---- What is wrong inside a line of a body, or nested too deep, is found at the body's
\ first use: the seed loads, and that use and each later one THROW the reader's outcome.
1000000 load-new drop constant sl
create sp-text 16 allot  variable sp#
: sp-name ( -- c-addr u ) s" Sp.f" sp-text swap move  sp# @ 0 <# # # #> sp-text 4 + swap move
  sp-text 6 ;
\ A body of one line that ends it, or of that line and a last one.
: ends? ( c-addr u -- flag ) drop c@ dup [char] R = over [char] G = or swap [char] C = or ;
: sp-body ( c-addr u -- ) 2dup l+ ends? 0= if s" R 1" l+ then ;
: sp-head ( -- ) 1 sp# +! seed{ s" M Sp.A 0" l+ s" F " text+ sp-name text+
  s"  tobj 1 1 1 tobj" l+ ;
: sp-end ( -- c-addr u ) s" end 1 1 0" l+ }seed ;
: thrown ( code -- outcome ) seed-thrown 0= if drop -1 then ;
\ The outcomes of the load and of two calls of the function through its stub.
: sp-call ( -- outcome ) 1 box sp-name info-find info-xt @ catch nip thrown ;
: sp-used ( c-addr u -- load use again )
  false sl load-seed  sp-name info-find function-stub  sp-call sp-call ;
: line-used ( c-addr u -- load use again ) 2>r sp-head 2r> sp-body sp-end sp-used ;
\ A name, a kind, a number, a count or a last field that is none, in each part of a line.
T{ s" V 16777216 tobj num 5" line-used -> outcome-ok outcome-invalid outcome-invalid }T
T{ s" V 2305843009213693952 tobj num 5" line-used -> outcome-ok outcome-invalid outcome-invalid }T
T{ s" R 16777216" line-used -> outcome-ok outcome-invalid outcome-invalid }T
T{ s" G 16777216 0" line-used -> outcome-ok outcome-invalid outcome-invalid }T
T{ s" V 2 tobj proj 0 16777216" line-used -> outcome-ok outcome-invalid outcome-invalid }T
T{ s" V 2 tobj frob 1" line-used -> outcome-ok outcome-invalid outcome-invalid }T
T{ s" V 2 bogus num 1" line-used -> outcome-ok outcome-invalid outcome-invalid }T
T{ s" V 2 tobj" line-used -> outcome-ok outcome-invalid outcome-invalid }T
T{ s" R 1 2" line-used -> outcome-ok outcome-invalid outcome-invalid }T
T{ s" V 2 tobj num 12a" line-used -> outcome-ok outcome-invalid outcome-invalid }T
T{ s" V 2 tobj str %zz" line-used -> outcome-ok outcome-invalid outcome-invalid }T
T{ s" C Bool x u8 0" line-used -> outcome-ok outcome-invalid outcome-invalid }T
\ An alternative that is a statement: the count of bodies is right, the reading refuses it.
T{ sp-head s" C Bool 1 u8 1" l+ s" V 2 tobj num 1" l+ s" R 1" l+ sp-end sp-used
   -> outcome-ok outcome-invalid outcome-invalid }T
\ Nested past the limit; at the limit it is read.
: deep-in ( n -- c-addr u ) sp-head 0 ?do s" J 1 0" l+ loop ;
: closed-by ( n -- c-addr u ) 0 ?do s" R 1" l+ loop sp-end ;
T{ 257 deep-in 258 closed-by sp-used -> outcome-ok outcome-full outcome-full }T
\ What it says, on standard error, is the function and the reason (tests/il/run-cli.fs).
\ A body whose lines do not make up one is refused when the seed is loaded, at its line:
\ cut by the end, by the next record, too short a C, a letter that is no statement.
: sp-load ( c-addr u -- outcome line ) false sl load-seed sl load-line ;
T{ sp-head s" V 2 tobj num 1" l+ sp-end sp-load -> outcome-invalid 5 }T
T{ sp-head s" J 1 0" l+ s" R 1" l+ sp-end sp-load -> outcome-invalid 6 }T
T{ sp-head s" C Bool 1 u8 2" l+ s" O" l+ s" R 1" l+ s" F Sp.next tobj 0" l+ sp-end sp-load
   -> outcome-invalid 7 }T
T{ sp-head s" C Bool 1 u8 1" l+ s" O" l+ s" R 1" l+ s" R 1" l+ sp-end sp-load
   -> outcome-invalid 7 }T
T{ 1 sp# +! seed{ s" M Sp.A 0" l+ s" F Sp.x tobj 0 9" l+ s" Z" l+ sp-end sp-load
   -> outcome-invalid 3 }T   \ a field too many in the F line
\ A space at the end of a line, before a field that is not there: the same with load-verbose.
: spaced ( ld -- outcome line ) >r sp-head s" C Bool 1 u8 1 " l+ s" O" l+ s" R 1" l+ sp-end
  false r@ load-seed r> load-line ;
T{ sl spaced vl spaced -> outcome-invalid 4 outcome-invalid 4 }T
T{ 1 sp# +! seed{ s" M Sp.A 0 " l+ sp-end sp-load -> outcome-invalid 2 }T
T{ sp-head s" C Bool 1 u8 16777216" l+ sp-end sp-load -> outcome-invalid 4 }T
T{ sp-head s" C Bool 1 u8 x" l+ sp-end sp-load -> outcome-invalid 4 }T
T{ sp-head s" K 1" l+ s" R 1" l+ sp-end sp-load -> outcome-invalid 4 }T
T{ sp-head s" VV 1" l+ s" R 1" l+ sp-end sp-load -> outcome-invalid 4 }T
T{ sp-head s" " l+ s" R 1" l+ sp-end sp-load -> outcome-invalid 4 }T
T{ sp-head }seed sp-load -> outcome-invalid 3 }T
\ Every other first use of a malformed body: by its name, a constant's value, a closed
\ term read, a function in a closure, an initialiser.
: sb-seed ( -- c-addr u ) seed{ s" M Sb.A 0" l+
  s" F Sb.named tobj 1 1 1 tobj" l+ s" R 1 1" l+
  s" F Sb.const tobj 0" l+ s" V 1 tobj num x" l+ s" R 1" l+
  s" L Sb.lazy" l+ s" F Sb.lazy tobj 0" l+ s" V 1 tobj num x" l+ s" R 1" l+
  s" F Sb.reads tobj 1 1 1 tobj" l+ s" V 2 tobj fap Sb.lazy 0" l+ s" R 2" l+
  s" F Sb.two tobj 2 1 1 tobj 2 1 tobj" l+ s" R 1 1" l+
  s" F Sb.clo tobj 1 1 1 tobj" l+ s" V 2 obj pap Sb.two 1 1" l+ s" V 3 tobj ap 2 1 1" l+
  s" R 3" l+ s" end 1 6 0" l+ }seed ;
: named-use ( c-addr u -- outcome ) ['] il-find catch nip nip thrown ;
: value-use ( c-addr u -- outcome ) info-find ['] constant-value catch nip thrown ;
: call-use ( c-addr u -- outcome ) il-find 1 box swap catch nip thrown ;
T{ sb-seed false sl load-seed -> outcome-ok }T
T{ s" Sb.named" named-use s" Sb.const" value-use -> outcome-invalid outcome-invalid }T
T{ s" Sb.reads" call-use s" Sb.clo" call-use s" Sb.clo" call-use
   -> outcome-invalid outcome-invalid outcome-invalid }T
T{ sl load-init sl load-inits sl load-failed info-name@ s" Sb.const" compare
   -> outcome-ok 0 1 0 }T
\ An X record needs its function: the seed is refused at it.
T{ seed{ s" M Sx.A 0" l+ s" F Sx.f tobj 1 1 1 tobj" l+ s" R 1 1" l+ s" X Sx.f lean_il_sx_f" l+
   s" end 1 1 0" l+ }seed sp-load -> outcome-invalid 5 }T
\ All bodies asked for: the first malformed one's THROW.
T{ sl ' load-all catch nip thrown -> outcome-invalid }T
\ load-free goes on past them; then they have failed, and a call says so.
T{ sl load-free  1 box s" Sp.f01" info-find info-xt @ catch nip
   s" Sb.named" info-find dup info-kind @ swap info-maker @
   -> decl-failed-throw info-failed 0 }T
\ With load-verbose a body is read as it comes: refused at its own line.
1000000 load-new drop constant sv
T{ sv load-verbose sp-head s" V 2 tobj num x" l+ s" R 1" l+ sp-end false sv load-seed sv load-line
   -> outcome-invalid 4 }T
sv load-free
\ A name's second F record, its first body not compiled: refused at its line, and named.
: twin-seed ( -- c-addr u ) seed{ s" M Twin.A 0" l+ s" F Twin.f tobj 1 1 1 tobj" l+
  s" R 1" l+ s" F Twin.f tobj 1 1 1 tobj" l+ s" R 1" l+ s" end 1 2 0" l+ }seed ;
T{ twin-seed false ll load-seed ll load-line ll load-twice info-name@ s" Twin.f" compare
   -> outcome-invalid 6 0 }T
ll load-free
\ ---- a constant that does not compile, read by a body compiled before the constant is (the
\ review of 2026-12-21, A1): a function of an X record, an initialiser before it and a
\ closure's function; each read THROWs and says so, never 0. One that compiles is read as
\ the initialisation leaves it.
: cr-seed ( -- c-addr u ) seed{ s" M Cr.A 0" l+ s" Q Cr.bad 0" l+
  s" F Cr.first u64 0" l+ s" V 1 u64 fap Cr.bad 0" l+ s" R 1" l+ s" end 1 1 0" l+ }seed ;
: cr-seed2 ( -- c-addr u ) seed{ s" M Cr.B 0" l+
  s" F Cr.bad u64 0" l+ s" V 1 u64 fap Cr.none 0" l+ s" R 1" l+
  s" F Cr.good tobj 0" l+ s" V 1 tobj num 3" l+ s" R 1" l+
  s" F Cr.x u64 1 1 1 tobj" l+ s" V 2 u64 fap Cr.bad 0" l+ s" R 2" l+ s" X Cr.x lean_il_cr_x" l+
  s" F Cr.g tobj 1 1 1 tobj" l+ s" V 2 tobj fap Cr.good 0" l+ s" R 2" l+
  s" X Cr.g lean_il_cr_g" l+
  s" F Cr.read tobj 2 1 1 tobj 2 1 tobj" l+ s" V 3 u64 fap Cr.bad 0" l+ s" R 2" l+
  s" F Cr.clo tobj 1 1 1 tobj" l+ s" V 2 obj pap Cr.read 1 1" l+ s" V 3 tobj ap 2 1 1" l+
  s" R 3" l+ s" X Cr.clo lean_il_cr_clo" l+ s" end 1 6 0" l+ }seed ;
1000000 load-new drop constant crl
: cr-call ( c-addr u -- code ) 1 box -rot il-find catch nip ;
T{ crl load-keep-going cr-seed false crl load-seed cr-seed2 false crl load-seed
   s" Cr.x" to-make? s" Cr.bad" to-make? s" Cr.good" to-make?
   -> outcome-ok outcome-ok false true true }T
T{ crl load-init crl load-inits crl load-failed info-name@ s" Cr.first" compare
   -> outcome-ok 1 1 0 }T
T{ s" Cr.x" cr-call s" Cr.clo" cr-call s" Cr.x" cr-call
   -> decl-failed-throw decl-failed-throw decl-failed-throw }T
T{ 1 box s" Cr.g" il-find execute s" Cr.bad" info-find ' constant-value catch nip
   -> 3 box decl-failed-throw }T
T{ :noname s" Cr.x" cr-call drop ; said
   s\" call of a declaration that did not compile: Cr.bad\n" compare -> 0 }T
\ A constant that reads a later one, and two that read each other: read before they are
\ initialised, a THROW and never 0 (the re-check's R1). Nothing of theirs is written.
: ci-seed ( -- c-addr u ) seed{ s" M Ci.A 0" l+ s" Q Ci.b 0" l+
  s" F Ci.a tobj 0" l+ s" V 1 tobj fap Ci.b 0" l+ s" R 1" l+
  s" F Ci.b tobj 0" l+ s" V 1 tobj num 5" l+ s" R 1" l+
  s" Q Ci.d 0" l+ s" F Ci.c tobj 0" l+ s" V 1 tobj fap Ci.d 0" l+ s" R 1" l+
  s" F Ci.d tobj 0" l+ s" V 1 tobj fap Ci.c 0" l+ s" R 1" l+ s" end 1 4 0" l+ }seed ;
1000000 load-new drop constant cil
: ci-read ( c-addr u -- code ) info-find ['] constant-value catch nip ;
T{ ci-seed false cil load-seed s" Ci.a" ci-read s" Ci.b" ci-read s" Ci.c" ci-read
   -> outcome-ok decl-failed-throw decl-failed-throw decl-failed-throw }T
T{ s" Ci.a" ci-read s" Ci.b" ci-read -> decl-failed-throw decl-failed-throw }T   \ and again
T{ :noname s" Ci.d" ci-read drop ; said
   s\" constant read before it is initialised: Ci.d\n" compare -> 0 }T
cil load-free
\ A constant that a Q record announces and nothing declares.
T{ seed{ s" M Cr.C 0" l+ s" Q Cr.gone 0" l+ s" F Cr.y tobj 1 1 1 tobj" l+
   s" V 2 tobj fap Cr.gone 0" l+ s" R 2" l+ s" end 1 1 0" l+ }seed false crl load-seed
   s" Cr.y" cr-call s" Cr.gone" il-find -> outcome-ok decl-failed-throw 0 }T
crl load-free
\ An extern after its forward record: the runtime word, not the announced name's stub (A5).
1000000 load-new drop constant qe
T{ seed{ s" M Qe.A 0" l+ s" Q Qe.add 2" l+ s" F Qe.use tobj 1 1 1 tobj" l+
   s" V 2 tobj fap Qe.add 2 1 1" l+ s" R 2" l+
   s" E Qe.add tobj 2 1 1 tobj 2 1 tobj 1 standard all lean_nat_add" l+ s" end 1 1 1" l+ }seed
   false qe load-seed 21 box s" Qe.use" il-find execute
   s" Qe.add" info-find dup info-kind @ swap info-maker @ -> outcome-ok 42 box info-extern 0 }T
\ load-free gives back the text of each seed (one here).
T{ 0 closes ! qe load-free closes @ -> 1 }T
\ Why a body does not compile: a full dictionary is no room, not a malformed body (A8).
T{ -8 why-of -9 why-of emit-throw-base why-type - why-of -> why-room why-other why-type }T
\ A pipe cannot be read again for its bodies: refused before anything is read (A3).
T{ s" tests/il/fixtures/run.seed" file-outcome s" /nonexistent/x" file-outcome
   -> outcome-ok outcome-invalid }T
: fifo ( -- c-addr u ) s" il-fifo" scratch-file ;
: fifo-make ( -- ) 0 s# ! s" mkfifo " text+ fifo text+
  s"  2>/dev/null; (timeout 10 cp tests/il/fixtures/run.seed " text+ fifo text+
  s"  2>/dev/null &)" text+ sbuf s# @ system ;
1000000 load-new drop constant pl
T{ fifo-make fifo false pl load-seed pl bodies -> outcome-unsupported 0 }T
pl load-free
\ With load-verbose each body is compiled as it is read, its failure said then.
1000000 load-new drop constant lv
: verbose-load ( -- ) lv load-verbose seed{ s" M Lv.A 0" l+ s" F Lv.bad tobj 1 1 1 tobj" l+
  s" V 2 tobj fap Lv.none 1 1" l+ s" R 2" l+ s" L Lv.z" l+
  s" F Lv.early tobj 0" l+ s" V 1 tobj fap Lv.z 0" l+ s" R 1" l+   \ Lv.z known, not declared
  s" F Lv.z tobj 0" l+ s" V 1 tobj num 1" l+ s" R 1" l+ s" end 1 3 0" l+ }seed
  false lv load-seed drop ;
T{ ' verbose-load said s\" not compiled: Lv.bad (a call of a name with no usable declaration)\nnot compiled: Lv.early (a call of a name with no usable declaration)\n"
   compare s" Lv.bad" to-make? -> 0 false }T
lv load-free
order-
\ After the seal: a body loaded before it is compiled at its first call (the end of this file).
: late-seed ( -- c-addr u ) seed{ s" M Late.A 0" l+ s" F Late.f tobj 1 1 1 tobj" l+ s" R 1" l+
  s" end 1 1 0" l+ }seed ;
1000000 load-new drop constant late
T{ late-seed true late load-seed s" Late.f" info-find info-maker @ 0<> -> outcome-ok true }T

\ ---- load.fs: the fixture seed, its functions called as Forth words
T{ s" tests/il/fixtures/run.seed" loaded -> outcome-ok }T
T{ 21 box lean' double execute -> 42 box }T
T{ 7 box lean' isEven execute 7 box lean' isOdd execute -> 0 1 }T
T{ 100000 box 0 box lean' countdown execute 5000050000 box = -> true }T
T{ ld load-verbose body-of s" V 2 tobj fap Unit.noSuch2 1 1" l+ s" R 2" l+
   s" F Unit.vbad obj 1 1 1 obj" l+ s" V 2 obj ctor E.err 1 1 0 0 1 1" l+ s" R 2" l+
   s" N init Unit.vbad %" l+ s" end 1 2 0" l+ }seed loaded -> outcome-ok }T

\ ---- a case wider than the control-flow shadow: its function is not compiled (no room),
\ but to machine code, which has none (the host "machine code" of make test-hosts)
[defined] lean-functions? [if] lean-functions? [else] false [then] constant machine-code?
: alt+ ( i -- ) s" A Unit.c " text+ 0 <# #s #> text+ s"  0 0 0" l+ s" G 1 1 1" l+ ;
: wide ( -- c-addr u ) seed{ s" M Unit.W 0" l+ s" F Unit.wide tobj 1 1 1 tobj" l+
  s" J 1 1 2 0 tobj" l+ s" R 2" l+ s" C Unit.T 1 tobj " text+ cf-room 1+ 0 <# #s #> l+
  cf-room 1+ 0 do i alt+ loop
  s" end 1 1 0" l+ }seed ;
: rooms ( -- n ) ld load-emitter why-room emit-count ;
T{ rooms wide loaded swap rooms swap - -> outcome-ok machine-code? 1+ }T

\ ---- a name declared twice: the second load of a module is refused
: once-seed ( -- c-addr u ) seed{ s" M Once.A 0" l+ s" F Once.f tobj 1 1 1 tobj" l+
  s" R 1" l+ s" end 1 1 0" l+ }seed ;
T{ ld load-twice once-seed loaded once-seed loaded ld load-line
   -> 0 outcome-ok outcome-invalid 4 }T
T{ ld load-twice info-name@ s" Once.f" compare -> 0 }T   \ named for run's message (review tr-s1 L5)
T{ 5 box lean' Once.f execute -> 5 box }T

\ ---- load-keep-going (a development aid, not Lean's behaviour): every initialiser after a
\ failed one runs, each failure listed (KG.miss's names the runtime word it lacks); the
\ first failure is still the one load-failed gives.
: kg-seed ( -- c-addr u ) seed{ s" M KG.A 0" l+
  s" E KG.gone tobj 0 1 standard all lean_il_kg_gone" l+
  s" F KG.bad obj 1 1 1 obj" l+ s" V 2 obj ctor EStateM.Result.error 1 1 0 0 1 1" l+
  s" R 2" l+ s" F KG.after tobj 0" l+ s" V 1 tobj num 5" l+ s" R 1" l+
  s" F KG.miss tobj 0" l+ s" V 1 tobj fap KG.gone 0" l+ s" R 1" l+
  s" F KG.last tobj 0" l+ s" V 1 tobj num 6" l+ s" R 1" l+
  s" N init KG.bad %" l+ s" end 1 4 1" l+ }seed ;
1000000 load-new drop constant kg
T{ kg load-keep-going kg load-list-inits kg-seed true kg load-seed kg load-inits
   -> outcome-ok 2 2 }T
T{ kg load-failed info-name@ s" KG.bad" compare lean' KG.last execute @ -> 0 6 box }T
T{ rt-last-missing s" il-kg-gone" compare -> 0 }T
\ in a context where no runtime word not written has run yet: none (0 0)
lf-il-private order+
T{ missing-last @ 0 missing-last ! rt-last-missing rot missing-last ! -> 0 0 }T
order-
kg load-free

\ ---- closed terms (L records, review tr-p3a M3): never initialised, computed at the first
\ read and kept, as Lean 4.35's lean_obj_once; one whose computation THROWs fails at that
\ read, not at initialisation, and is read again next time; run reads one by name.
: lz-seed ( -- c-addr u ) seed{ s" M Lz.A 0" l+ s" L Lz.k" l+ s" L Lz.bad" l+
  s" F Lz.k tobj 0" l+ s" V 1 tobj num 7" l+ s" R 1" l+
  s" E Lz.gone tobj 0 1 standard all lean_il_lz_gone" l+
  s" F Lz.bad tobj 0" l+ s" V 1 tobj fap Lz.gone 0" l+ s" R 1" l+
  s" F Lz.plain tobj 0" l+ s" V 1 tobj num 8" l+ s" R 1" l+
  s" F Lz.use tobj 1 1 1 tobj" l+ s" V 2 tobj fap Lz.k 0" l+ s" R 2" l+
  s" L Lz.s" l+ s" F Lz.s obj 0" l+ s" V 1 obj str ab" l+ s" R 1" l+
  s" F Lz.useS obj 1 1 1 tobj" l+ s" V 2 obj fap Lz.s 0" l+ s" R 2" l+
  s" end 1 6 1" l+ }seed ;
1000000 load-new drop constant lz
: lazy-of ( c-addr u -- n ) info-find info-lazy @ ;
T{ lz-seed true lz load-seed lz load-inits s" Lz.k" lazy-of -> outcome-ok 1 0 1 }T
T{ s" Lz.k" info-find info-maker @ 0<> s" Lz.plain" info-find constant-value -> true 8 box }T
T{ 5 box lean' Lz.use execute s" Lz.k" lazy-of -> 7 box 2 }T
T{ s" Lz.k" info-find info-cell @ @ 6 box lean' Lz.use execute -> 7 box 7 box }T
\ computed once: the same object at every read (a second computation would make another)
T{ 0 box lean' Lz.useS execute 1 box lean' Lz.useS execute = s" Lz.s" lazy-of -> true 2 }T
\ and marked persistent, as lean_obj_once_cold marks it (review tr-p3b L6: count 0, never freed)
T{ s" Lz.s" info-find info-cell @ @ rc@ -> 0 }T
T{ s" Lz.bad" info-find ' constant-value catch nip s" Lz.bad" lazy-of
   -> rt-missing-throw 1 }T
T{ s" Lz.bad" info-find ' constant-value catch nip -> rt-missing-throw }T
lz load-free
\ An L record of a function, or of an extern: the seed malformed at the declaration.
T{ seed{ s" M Lz.B 0" l+ s" L Lz.f" l+ s" F Lz.f tobj 1 1 1 tobj" l+ s" R 1" l+
   s" end 1 1 0" l+ }seed loaded ld load-line -> outcome-invalid 5 }T
T{ seed{ s" M Lz.C 0" l+ s" L Lz.e" l+ s" E Lz.e tobj 0 1 standard all lean_il_lz_e" l+
   s" end 1 0 1" l+ }seed loaded ld load-line -> outcome-invalid 4 }T
\ The done check of main (2026-12-19): an L before a function whose body does not compile
\ (a call of a name never declared) is refused too, at its record, before it is compiled.
T{ seed{ s" M Lz.F 0" l+ s" L Lz.g" l+ s" F Lz.g tobj 1 1 1 tobj" l+
   s" V 2 tobj fap Lz.nowhere 1 1" l+ s" R 2" l+ s" end 1 1 0" l+ }seed loaded ld load-line
   s" Lz.g" info-find info-kind @ -> outcome-invalid 6 info-none }T
\ An I record: the C symbol of a module's initialiser, held by the image from then on; a P
\ record: one its seed cut (--reached); the same symbol twice, in either, is malformed.
T{ seed{ s" M Sym.A 0" l+ s" I initialize_Sym_A" l+ s" P initialize_Sym_Ac" l+ s" end 1 0 0" l+
   }seed loaded s" initialize_Sym_A" init-symbol? s" initialize_Sym_Ac" init-symbol?
   s" initialize_Sym_B" init-symbol? -> outcome-ok init-held init-cut 0 }T
T{ seed{ s" M Sym.D 0" l+ s" I initialize_Sym_D" l+ s" P initialize_Sym_D" l+ s" end 1 0 0" l+
   }seed loaded ld load-line -> outcome-invalid 4 }T
T{ seed{ s" M Sym.E 0" l+ s" P" l+ s" end 1 0 0" l+ }seed loaded ld load-line
   -> outcome-invalid 3 }T
T{ seed{ s" M Sym.B 0" l+ s" I initialize_Sym_B" l+ s" I initialize_Sym_B" l+ s" end 1 0 0" l+
   }seed loaded ld load-line -> outcome-invalid 4 }T
T{ seed{ s" M Sym.C 0" l+ s" I" l+ s" end 1 0 0" l+ }seed loaded ld load-line
   -> outcome-invalid 3 }T

\ ---- the image's answers to the interpreter's exports (image.fs), before any toString: a
\ refusal; then on a stand-in Lean.Name.toString that gives a name's last component.
: img-name ( c-addr u -- n ) mk-string 0 box swap name-mk-str ;
.( a "the image has no compiled Lean.Name.toString" line on stderr is expected) cr
: img-refused ( n -- code ) dup 1 ['] name-string catch nip nip swap dec ;
T{ s" Img.k" img-name img-refused -> rt-no-interpreter }T
: img-seed ( -- c-addr u ) seed{ s" M Img.A 0" l+
  s" F Lean.Name.toString obj 2 1 1 obj 2 1 u8" l+ s" V 3 obj proj 1 1" l+ s" I 3 1 1 0" l+
  s" R 3" l+ s" F k tobj 0" l+ s" V 1 tobj num 7" l+ s" R 1" l+
  s" F g tobj 1 1 1 tobj" l+ s" R 1" l+ s" F h tobj 1 1 1 tobj" l+ s" R 1" l+
  s" F h._boxed tobj 1 1 1 tobj" l+ s" R 1" l+ s" end 1 5 0" l+ }seed ;
T{ img-seed loaded -> outcome-ok }T
: img-text= ( n escape c-addr u -- flag ) 2>r name-string dup string-text 2r> compare 0= swap dec ;
\ xt's answer on the name, the name let go: two cells (found), or one (a record, 0 or false).
: img-two ( c-addr u xt -- x1 x2 ) >r img-name dup r> execute rot dec ;
: img-one ( c-addr u xt -- x ) >r img-name dup r> execute swap dec ;
T{ s" k" img-name dup 0 s" k" img-text= swap dec -> true }T
T{ s" k" ' image-info img-one dup constant-value swap info-name@ s" k" compare -> 7 box 0 }T
T{ s" none" ' image-info img-one s" Lean.Name.Img" ' image-info img-one -> 0 0 }T
T{ s" g" ' compiled-function img-two -> lean' g true }T
T{ s" h" ' compiled-function img-two -> lean' h._boxed true }T
T{ s" k" ' compiled-function img-one s" none" ' compiled-function img-one -> false false }T
\ Review tr-p3b H1: an L record of a name already known (after its F record, or in a later
\ seed than its F), an N record of a closed term, and an L whose F never comes in its module
\ (at the next M, or at the end): each refused at its line, never a constant left unwritten.
T{ seed{ s" M Lz.D 0" l+ s" F Lz.k2 tobj 0" l+ s" V 1 tobj num 7" l+ s" R 1" l+ s" L Lz.k2" l+
   s" end 1 1 0" l+ }seed loaded ld load-line -> outcome-invalid 6 }T
T{ seed{ s" M Lz.E 0" l+ s" L Lz.plain" l+ s" end 1 0 0" l+ }seed loaded ld load-line
   -> outcome-invalid 3 }T
T{ seed{ s" M Lz.G 0" l+ s" L Lz.n" l+ s" F Lz.n tobj 0" l+ s" V 1 tobj num 1" l+ s" R 1" l+
   s" N init Lz.n %" l+ s" end 1 1 0" l+ }seed loaded ld load-line -> outcome-invalid 7 }T
T{ seed{ s" M Lz.H 0" l+ s" L Lz.never" l+ s" end 1 0 0" l+ }seed loaded ld load-line
   -> outcome-invalid 4 }T
T{ seed{ s" M Lz.I 0" l+ s" L Lz.never2" l+ s" M Lz.J 0" l+ s" end 2 0 0" l+ }seed loaded
   ld load-line -> outcome-invalid 4 }T
\ An L and its F in one module, then another module: loaded (the count starts again).
T{ seed{ s" M Lz.K 0" l+ s" L Lz.k4" l+ s" F Lz.k4 tobj 0" l+ s" V 1 tobj num 4" l+ s" R 1" l+
   s" M Lz.L 0" l+ s" end 2 1 0" l+ }seed loaded -> outcome-ok }T

\ ---- Branch coverage round (S1c)
\ rt, runs an immediate runtime word (a test's own unbox) instead of compiling a call of it.
get-current lf-rt set-current
: unbox ( -- ) 1 postpone literal postpone rshift ; immediate
set-current
T{ seed{ s" M Imm.A 0" l+ s" F Imm.unbox u8 1 1 1 tobj" l+ s" V 2 u8 unbox 1" l+ s" R 2" l+
   s" end 1 1 0" l+ }seed loaded 9 box lean' Imm.unbox execute -> outcome-ok 9 }T
\ A pending list with no room: the declaration's note refuses (full), never a THROW.
1000000 load-new drop constant ld3
lf-il-private order+
: limit-pending ( ld -- ) ld-decls dup slab-unit swap dup slab-free 0 swap slab-init drop ;
order-
ld3 limit-pending
T{ seed{ s" M Pend.A 0" l+ s" F Pend.f tobj 1 1 1 tobj" l+ s" R 1" l+ s" end 1 1 0" l+ }seed
   true ld3 load-seed -> outcome-full }T
ld3 load-free
\ ---- exports (X records): a Lean function as the runtime word of its C name
\ Exp.early calls lean_exp_late before Exp.late is bound to it (in a later module);
\ Exp.impl has a trailing
\ void (the IO world), which its binding passes as box 0; lf-rt's own nat-add stays;
\ a constant and a C name over 255 bytes bind nothing (an X of a name never declared
\ makes the seed malformed: below).
: x-long ( -- ) s" X Exp.impl " text+ 256 0 do s" x" text+ loop s" " l+ ;
: exp-seed ( -- c-addr u ) seed{ s" M Exp.A 0" l+
  s" E Exp.early tobj 1 1 1 tobj 1 standard all lean_exp_late" l+
  s" F Exp.useEarly tobj 1 1 1 tobj" l+ s" V 2 tobj fap Exp.early 1 1" l+ s" R 2" l+
  s" F Exp.c tobj 0" l+ s" V 1 tobj num 3" l+ s" V 2 tobj fap Exp.early 1 1" l+ s" R 2" l+
  s" F Exp.impl tobj 3 1 1 tobj 2 1 tobj 3 0 void" l+ s" V 4 tobj fap Unit.natAdd 2 1 2" l+
  s" R 4" l+ s" X Exp.impl lean_exp_add" l+  x-long
  s" E Exp.add tobj 2 1 1 tobj 2 1 tobj 1 standard all lean_exp_add" l+
  s" F Exp.use tobj 1 1 1 tobj" l+ s" V 2 tobj fap Exp.add 2 1 1" l+ s" R 2" l+
  s" M Exp.B 0" l+
  s" F Exp.late tobj 1 1 1 tobj" l+ s" V 2 tobj fap Unit.natAdd 2 1 1" l+ s" R 2" l+
  s" X Exp.late lean_exp_late" l+ s" X Exp.late lean_nat_add" l+
  s" F Exp.konst tobj 0" l+ s" V 1 tobj num 7" l+ s" R 1" l+ s" X Exp.konst lean_exp_konst" l+
  s" F Exp.two tobj 3 1 1 tobj 2 0 void 3 0 void" l+ s" R 1" l+
  s" F Exp.mid tobj 3 1 1 tobj 2 0 void 3 1 tobj" l+ s" R 1" l+ s" X Exp.mid lean_exp_mid" l+
  s" end 2 8 2" l+ }seed ;
: voids-of ( c-addr u -- n ) info-find info-voids @ ;
\ The bound exports and the shadowed ones (X Exp.late lean_nat_add: lf-rt's own nat-add stays,
\ reported, review tr-p3b M2).
: binds ( -- bound shadowed ) ld load-bound ld load-shadowed ;
: binds-of ( c-addr u -- bound shadowed outcome ) 2>r binds 2r> loaded >r binds rot - -rot
  swap - swap r> ;
T{ exp-seed binds-of -> 2 1 outcome-ok }T
T{ 5 box lean' Exp.use execute 4 box lean' Exp.useEarly execute -> 10 box 8 box }T
\ Exp.c, initialised after every module compiled (as Lean's linked code is), calls
\ the extern that the later module Exp.B implements.
T{ lean' Exp.c execute @ -> 6 box }T
\ A void parameter before another one has no C form here (Lean's C call leaves out
\ every void one, export-xt supplies trailing ones): -1, and its export is not bound
\ (review tr-s1 L4).
T{ s" Exp.impl" voids-of s" Exp.two" voids-of s" Exp.mid" voids-of s" Exp.late" voids-of
   -> 1 2 -1 0 }T
\ export-xt's count (c-voids) refuses that -1 itself, so a missed c-callable? fails at
\ once, never a loop of 2^64 steps (the S1 fix-round review, L2).
lf-il-private order+
T{ s" Exp.mid" info-find ' c-voids catch nip s" Exp.two" info-find c-voids
   -> decl-failed-throw 2 }T
order-
T{ s" exp-konst" lf-rt-missing search-wordlist s" exp-never" lf-rt-missing search-wordlist
   s" exp-mid" lf-rt-missing search-wordlist -> 0 0 0 }T
T{ s" nat-add" lf-rt search-wordlist nip -> -1 }T
\ Bound words no longer count as missing, nor are they listed.
T{ 0 seen ! ' saw rt-missing-each seen @ missing-names = -> true }T
: exp? ( flag uses c-addr u -- flag' ) s" exp-" string-prefix? nip or ;
T{ false ' exp? rt-missing-each -> false }T

\ ---- 65 parameters, one past the skip mask's width: a call passes each one; an
\ extern whose 65th parameter is erased, and one with a C name over 255 bytes, refused.
: n+ ( n -- ) s"  " text+ 0 <# #s #> text+ ;
\ n parameters, the last of type ty (owned), the others borrowed objects.
: params+ ( n ty-addr ty-u -- ) 2>r dup n+ dup 1 ?do i n+ s"  1 tobj" text+ loop
  n+ s"  0 " text+ 2r> text+ ;
: args+ ( n -- ) dup n+ 0 do 1 n+ loop ;
: wide-seed ( -- c-addr u ) seed{ s" M Wide.A 0" l+
  s" F Wide.p65 tobj" text+ 65 s" tobj" params+ s" " l+ s" R 65" l+
  s" F Wide.call tobj 1 1 1 tobj" l+ s" V 2 tobj fap Wide.p65" text+ 65 args+ s" " l+ s" R 2" l+
  s" E Wide.e65 tobj" text+ 65 s" erased" params+ s"  1 standard all lean_nat_add" l+
  s" E Wide.long tobj 1 1 1 tobj 1 standard all lean_" text+ 256 0 do s" x" text+ loop s" " l+
  s" end 1 2 2" l+ }seed ;
: types ( -- n ) ld load-emitter why-type emit-count ;
T{ types wide-seed loaded types rot - -> outcome-ok 2 }T
T{ 7 box lean' Wide.call execute -> 7 box }T
T{ s" Wide.e65" info-find info-kind @ s" Wide.long" info-find info-kind @
   -> info-failed info-failed }T
\ ---- a hook (lf-rt-hooks, review tr-p3b M2): the export of its C name sets it, as Lean's link
\ resolves the C++ runtime's extern "C" declaration to the export; il-find finds it, and it
\ is never a not-yet word.
lf-rt-private order+  export-hook il-test-hook  order-
: hook-seed ( -- c-addr u ) seed{ s" M Hook.A 0" l+ s" F Hook.f tobj 1 1 1 tobj" l+
  s" V 2 tobj fap Unit.natAdd 2 1 1" l+ s" R 2" l+ s" X Hook.f lean_il_test_hook" l+
  s" end 1 1 0" l+ }seed ;
T{ hook-seed binds-of -> 1 0 outcome-ok }T
T{ 4 box s" il-test-hook" il-find execute s" il-test-hook" lf-rt-missing search-wordlist
   -> 8 box 0 }T
ld load-free

\ ---- every allocation refused in turn: the loader fails closed (full), never a THROW
: sweep-name ( k -- ) s" F Sweep.f" text+ 0 <# #s #> text+ ;
: sweep-seed ( k -- c-addr u ) seed{ s" M Sweep.A 0" l+ dup sweep-name s"  tobj 1 1 1 tobj" l+
  s" R 1" l+ 1+ sweep-name s"  tobj 0" l+ s" V 1 tobj num 7" l+ s" R 1" l+ s" end 1 2 0" l+
  }seed ;
: closed? ( outcome -- flag ) dup ok? swap outcome-full = or ;
: sweep-load ( k -- outcome ) dup allocs-left ! 1000000 load-new dup ok? if
  drop >r 2* sweep-seed true r@ load-seed r> load-free else nip nip then
  -1 allocs-left ! ;
: sweep ( n -- bad ) 0 swap 0 do i sweep-load closed? 0= - loop ;
T{ 16 sweep -> 0 }T
T{ 0 sweep-load 40 sweep-load -> outcome-full outcome-ok }T   \ past the last allocation

\ ---- the seal (review tr-p2 M4): nothing compiles into a sealed program
: new-seed ( -- c-addr u ) seed{ s" M Sealed.A 0" l+
  s" F Sealed.f tobj 1 1 1 tobj" l+ s" R 1" l+ s" end 1 1 0" l+ }seed ;
: q-seed ( -- c-addr u ) seed{ s" M Sealed.B 0" l+ s" Q Sealed.q 1" l+ s" end 1 0 0" l+ }seed ;
1000000 load-new drop constant ld2
T{ lean-code-sealed? lean-code-seal lean-code-sealed? -> false true }T
T{ ' noop stub-r ' function-replaced catch nip nip 0<> stub-r info-xt @ ' plus1 = -> true false }T
T{ new-seed true ld2 load-seed q-seed true ld2 load-seed -> outcome-invalid outcome-invalid }T
T{ s" Sealed.f" info-find s" Sealed.q" info-find -> 0 0 }T
\ The whole seal (review tr-s1 M1): a seed of export records alone, an
\ initialisation and a binding are refused too; nothing is made.
: x-seed ( -- c-addr u ) seed{ s" M Sealed.C 0" l+
  s" X Unit.add3 lean_il_test_sealed" l+ s" end 1 0 0" l+ }seed ;
T{ x-seed false ld2 load-seed ld2 load-init ld2 load-bound ld2 load-failed
   -> outcome-invalid outcome-invalid 0 0 }T
T{ ' noop s" il-test-sealed" rt-bind s" il-test-sealed" lf-rt-missing search-wordlist
   -> false 0 }T
\ The emitter refuses a forward declaration and a declaration once the program is sealed.
T{ ld2 load-emitter s" Sealed.fwd" 0 ' emit-forward catch nip nip nip nip seed-caught -> outcome-invalid }T
T{ ld2 load-emitter a-decl emit-decl -> outcome-invalid }T
T{ 3 box s" Late.f" il-find execute s" Late.f" info-find info-maker @ -> 3 box 0 }T
late load-free
ld2 load-free
bye
