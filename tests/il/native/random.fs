\ Tests of src/il/native/: one of the random programs (random_il.py 1 10), kept in
\ fixtures/random.seed, on every Gforth: as machine code where the engine is known, elsewhere
\ as Forth words, the machine code made and left unused (unused.fs). The answers' sums, which
\ take in every reference count, and the heartbeats are those that emit.fs's words give.
\ test_il_native.py checks that the file is the generator's and compares more programs.
\ T{ }T checks results and data-stack depth.
include ../../support/tester.fs
include ./one-way.fs
: second-outcome ( k -- u beats 0 | code )   \ the first call computes the constants
  run-word dup outcome outcome-gone outcome ;
lean-functions-tried
s" tests/il/native/fixtures/random.seed" program
base @ hex
T{ 0 second-outcome -> 72ACCC7AEAE444BF 17 0 }T
T{ 1 second-outcome -> 4C7E3F27BFB6E2E3 10 0 }T
T{ 2 second-outcome -> DDF217376B627EC8 32 0 }T
T{ 3 second-outcome -> FA7282551F21D749 11 0 }T
T{ 4 second-outcome -> C372430000F423C 7 0 }T
T{ 5 second-outcome -> BCA4B4210A368686 12 0 }T
T{ 6 second-outcome -> C5F68A61C331FDA9 5 0 }T
T{ 7 second-outcome -> 8C24BA3485E32B1A 12 0 }T
T{ 8 second-outcome -> A271CC4D233FB6B6 1 0 }T
T{ 9 second-outcome -> 22187685564B46B7 14 0 }T
base !
.( il/native/random.fs: all tests passed) cr bye
