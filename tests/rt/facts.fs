\ Unit tests of src/rt/facts.fs (the build's facts that Lean's initialisers read): each word's
\ value against pinned Lean's (tests/rt/facts-values.txt, made by tests/rt/facts_values.py),
\ its stack effect (rs-checked), its Unit argument dropped whatever it is, and each String
\ made anew at each call (count 1), as Lean's mk_string makes it.
include ../support/tester.fs
include ../support/checks.fs
require ../../src/rt/facts.fs
require ../../src/lib/decimal.fs
lf-rt order+

\ The machine's cores, not the build's: lib/task.fs's count of the cores online.
T{ 0 box internal-get-hardware-concurrency -> task-cores }T
T{ 0 box ' internal-get-hardware-concurrency rs-checked 0> -> true }T
\ The Unit argument is dropped, whatever it holds (Lean passes box 0; a stray object too).
T{ 12345 box closure-max-args 0 0 0 alloc-ctor internal-is-debug -> 16 box 0 }T
T{ 0 box ' max-small-nat rs-checked unbox -> -1 1 rshift }T
\ A String fact: a new object at each call, count 1; static? picks the flags.
: text ( s -- c-addr u ) string-text ;
: two-types ( -- rc1 rc2 same? )
  0 box internal-get-build-type 0 box internal-get-build-type 2dup = >r rc@ swap rc@ r> ;
T{ two-types -> 1 1 false }T
T{ 0 box ' get-leanc-internal-flags rs-checked text s" --sysroot ROOT" string-prefix? -> true }T
T{ 1 get-linker-flags text 0 get-linker-flags text compare 0= -> false }T
T{ 1 ' get-linker-flags rs-checked text s" -lLake_shared" search nip nip -> false }T
T{ 0 get-linker-flags text s" -lLake_shared" search nip nip -> true }T

\ Pinned Lean's values: a kind word, the Forth that computes the value, }= and Lean's result.
variable compare-xt  variable lean-rows  variable differ
: w-same ( u -- flag ) parse-name decimal>u = ;
\ The text after }= and its space (the text interpreter took the space).
: s-same ( s -- flag ) text 0 parse compare 0= ;
: w{ ( -- ) ['] w-same compare-xt ! ;
: s{ ( -- ) ['] s-same compare-xt ! ;
: }= ( x "result" -- ) compare-xt @ execute 1 lean-rows +!
  0= if 1 differ +! ." differs from Lean: " source type cr then ;
include facts-values.txt
T{ lean-rows @ differ @ -> 17 0 }T
cr .( src/rt/facts.fs: all tests passed) cr
bye
