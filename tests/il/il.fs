\ Unit tests of src/il/ (the translation route's part P2) on the stub
\ runtime of tests/il/stub-rt.fs, in the classes of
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
\ A test ALLOCATE for the modules loaded below: it refuses every request
\ once allocs-left (-1: never) has run down, for the refusal sweep at the end.
variable allocs-left  -1 allocs-left !
: allocate ( u -- addr ior ) allocs-left @ 0= if drop 0 -59 exit then
  allocs-left @ 0> if -1 allocs-left +! then allocate ;
require ./stub-rt.fs
require ../../src/il/load.fs
lf-rt >order

\ ---- il.fs: the arena
64 il-arena-new drop constant ar
: allot-at ( n -- offset ) ar il-allot ar arena-base @ - ;
T{ 16 allot-at 40 allot-at -> 0 16 }T
T{ 16 ar ' il-allot catch nip nip seed-caught -> outcome-full }T
T{ ar il-empty 64 allot-at -> 0 }T
T{ ar il-empty ar arena-base @ 64 -1 fill 8 ar il-allot @ -> 0 }T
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
T{ s" lean_nat_add" nb rt-name s" nat-add" compare -> 0 }T
T{ s" my_c_word" nb rt-name s" my-c-word" compare -> 0 }T
T{ s" lean_" nb rt-name nip -> 0 }T
T{ s" lea" nb rt-name s" lea" compare -> 0 }T
T{ long-name 300 nb rt-name nip -> 255 }T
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
s" il-unit.seed" scratch-file 2constant unit-seed
create sbuf 200000 allot  variable s#
: text+ ( c-addr u -- ) tuck sbuf s# @ + swap move s# +! ;
: l+ ( c-addr u -- ) text+ s\" \n" text+ ;
: seed{ ( -- ) 0 s# ! s" lfseed 1 4.35.0 abc unit" l+ ;
: }seed ( -- c-addr u )
  unit-seed w/o create-file throw >r sbuf s# @ r@ write-file throw r> close-file throw
  unit-seed ;
1000000 load-new drop constant ld
: loaded ( c-addr u -- outcome ) true ld load-seed ;
: lean' ( "name" -- xt ) parse-name lean-code search-wordlist 0= abort" no such word" ;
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
s" F Unit.bad obj 1 1 1 obj" l+  s" V 2 obj ctor EStateM.Result.error 1 1 0 0 1 1" l+
  s" R 2" l+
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
s" F Unit.twiceAssigned tobj 1 1 1 tobj" l+  s" V 2 tobj num 1" l+  s" V 2 tobj num 2" l+
  s" R 2" l+
s" Y Unit.add3 1 Nat Nat" l+
s" X Unit.add3 Unit.add3" l+
s" B Unit.add3 Unit.add3" l+
s" N init Unit.ten Unit.mkTen" l+
s" N init Unit.bad %" l+
s" end 1 28 6" l+
}seed 2constant forms-seed
\ An inline (immediate) runtime word: rt, runs it in place.
get-current lf-rt set-current
: free-object ( o -- ) postpone drop ; immediate
set-current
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
T{ 1 box lean' Unit.never caught1 -> rt-stub-throw }T
T{ 1 box lean' Unit.nocase caught1 -> rt-stub-throw }T
T{ 3 lean' Unit.boxed execute unbox-uint64 -> 3 }T
T{ 3 box-uint64 lean' Unit.unboxed execute -> 3 }T
T{ lean' Unit.seven execute @ lean' Unit.ten execute @ -> 7 box 10 box }T
T{ lean' Unit.hello execute @ string-size -> 9 }T
T{ ld load-inits -> 5 2 }T
T{ lean' Unit.callImm execute @ lean' Unit.maxU64 execute @ -> 43 -1 }T
T{ 5 box lean' Unit.unboxU8 execute 1 box lean' Unit.inc2 execute 0<> -> 5 true }T
T{ 77 box lean' Unit.reuse2 execute 1 box lean' Unit.twiceAssigned execute -> 77 box 2 box }T
T{ s" Unit.add3" info-find info-sig @ cell-count s" 1 Nat Nat" compare -> 0 }T
T{ s" Unit.add2" info-find info-skip @ s" Unit.add2" info-find info-kind @ -> 1 info-extern }T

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
s" F Unit.unassigned tobj 1 1 1 tobj" l+  s" V 3 tobj num 1" l+  s" R 2" l+
s" Y Unit.ghost 1 Nat Nat" l+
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
s" end 1 17 1" l+
}seed loaded constant fails-outcome
: whys ( -- callee type other ) ld load-emitter dup why-callee emit-count
  over why-type emit-count rot why-other emit-count ;
T{ fails-outcome -> outcome-ok }T
T{ whys -> 4 2 6 }T
T{ ld load-emitter why-room emit-count ld load-inits -> 1 5 3 }T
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
T{ 0 s# ! s" lfseed 2 4.35.0 abc unit" bad-seed -> outcome-invalid 1 }T
T{ 0 s# ! }seed loaded -> outcome-invalid }T
T{ body-of s" Q 1" bad-seed -> outcome-invalid 4 }T
T{ seed{ s" F Unit.m bogus 0" bad-seed -> outcome-invalid 2 }T
T{ body-of s" V 2 tobj frob 1" bad-seed -> outcome-invalid 4 }T
T{ body-of s" V 2 tobj" bad-seed -> outcome-invalid 4 }T
T{ body-of s" R 1 2" bad-seed -> outcome-invalid 4 }T
T{ seed{ s" F Unit.m tobj 99999999" bad-seed -> outcome-invalid 2 }T
T{ seed{ s" end 1 5 0" bad-seed -> outcome-invalid 2 }T
T{ seed{ s" M Unit.C 0" bad-seed -> outcome-invalid 2 }T
T{ seed{ s" F Unit%zz tobj 0" bad-seed -> outcome-invalid 2 }T
T{ seed{ s" F Unit.m tobj 1 1 2 tobj" bad-seed -> outcome-invalid 2 }T
T{ seed{ s" F Unit.m tobj x" bad-seed -> outcome-invalid 2 }T
T{ body-of s" C Bool 1 u8 1" l+ s" B" bad-seed -> outcome-invalid 5 }T
T{ body-of s" RR 1" bad-seed -> outcome-invalid 4 }T
T{ body-of s" V 2 tobj num 12a" bad-seed -> outcome-invalid 4 }T
T{ seed{ s" E Unit.e tobj 0 1 bogus" bad-seed -> outcome-invalid 2 }T
T{ seed{ s" Q Unit%zz 1" bad-seed -> outcome-invalid 2 }T
T{ seed{ s" Q Unit.q x" bad-seed -> outcome-invalid 2 }T
: deep ( -- c-addr u ) body-of 257 0 do s" J 1 0" l+ loop s" R 1" l+ }seed ;
T{ deep loaded -> outcome-full }T
T{ s" /nonexistent/il-unit.seed" loaded ok? -> false }T
512 load-new drop constant small-ld
T{ forms-seed false small-ld load-seed -> outcome-full }T
small-ld load-free

\ ---- seed-read.fs's interface: the header's example on the fixture seed
create sr /seed allot  1000000 il-arena-new drop constant ar2
: f-records ( -- n ) 0 begin sr seed-record drop ?dup while [char] F = - repeat ;
T{ s" tests/il/fixtures/run.seed" ar2 sr seed-open f-records sr seed-totals
   sr seed-close -> outcome-ok 122 10 122 33 }T
T{ s" tests/il/fixtures/run.seed" ar2 sr seed-open drop sr seed-record nip
   sr seed-rest s" Init.Prelude 0" compare sr seed-line# sr seed-close
   -> outcome-ok 0 2 }T

\ ---- load.fs: the fixture seed, its functions called as Forth words
T{ s" tests/il/fixtures/run.seed" loaded -> outcome-ok }T
T{ 21 box lean' double execute -> 42 box }T
T{ 7 box lean' isEven execute 7 box lean' isOdd execute -> 0 1 }T
T{ 100000 box 0 box lean' countdown execute 5000050000 box = -> true }T
T{ ld load-verbose body-of s" V 2 tobj fap Unit.noSuch2 1 1" l+ s" R 2" l+
   s" F Unit.vbad obj 1 1 1 obj" l+ s" V 2 obj ctor E.err 1 1 0 0 1 1" l+ s" R 2" l+
   s" N init Unit.vbad %" l+ s" end 1 2 0" l+ }seed loaded -> outcome-ok }T

\ ---- a case wider than the control-flow shadow: its function is not compiled (no room)
: alt+ ( i -- ) s" A Unit.c " text+ 0 <# #s #> text+ s"  0 0 0" l+ s" G 1 1 1" l+ ;
: wide ( -- c-addr u ) seed{ s" M Unit.W 0" l+ s" F Unit.wide tobj 1 1 1 tobj" l+
  s" J 1 1 2 0 tobj" l+ s" R 2" l+ s" C Unit.T 1 tobj " text+ cf-room 1+ 0 <# #s #> l+
  cf-room 1+ 0 do i alt+ loop
  s" end 1 1 0" l+ }seed ;
: rooms ( -- n ) ld load-emitter why-room emit-count ;
T{ rooms wide loaded swap rooms swap - -> outcome-ok 1 }T

\ ---- a name declared twice: the second load of a module is refused
: once-seed ( -- c-addr u ) seed{ s" M Once.A 0" l+ s" F Once.f tobj 1 1 1 tobj" l+
  s" R 1" l+ s" end 1 1 0" l+ }seed ;
T{ once-seed loaded once-seed loaded ld load-line -> outcome-ok outcome-invalid 4 }T
T{ 5 box lean' Once.f execute -> 5 box }T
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
bye
