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
T{ 0 second-outcome -> $298705F66B1A8C3B $B 0 }T
T{ 1 second-outcome -> $7C41296D836AAFE3 $A 0 }T
T{ 2 second-outcome -> $6296248DF13D9448 $C 0 }T
T{ 3 second-outcome -> $1 $B 0 }T
T{ 4 second-outcome -> $1 $14 0 }T
T{ 5 second-outcome -> $B70BF103EC21E631 $18 0 }T
T{ 6 second-outcome -> $EB5C846589DECBCE $11 0 }T
T{ 7 second-outcome -> $7411AA900C97DB7B $11 0 }T
T{ 8 second-outcome -> $44F0155102E4B652 $24 0 }T
T{ 9 second-outcome -> $9723E0E53E8A46F0 $D 0 }T
native-host? [if] lf-native order+  T{ 10 native-runs# -> native-engine? 10 and }T  order- [then]
.( il/native/random.fs: all tests passed) cr bye
