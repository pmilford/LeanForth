\ Unit tests of src/bridge/options.fs and src/bridge/profile.fs (part P3a), the runtime
\ words that call Lean's exports: on the seed of tests/il/fixtures/Options.lean, loaded and
\ bound by bin/leanforth run's own words (src/load/run.fs), the option overrides are Lean's
\ empty Options (the same object each time), and profileit runs its function on Unit with
\ the profiler off, borrowing category and options, and stops with an internal panic with
\ it on; and src/il/load.fs prints an IO error as Lean's main does. tests/il/run-fixtures.py
\ compares the same seed's runs with pinned Lean.
\ Run from the repository root:  gforth tests/il/bridge-calls.fs
include ../support/tester.fs
include ../support/checks.fs
include ../support/scratch.fs
\ Standard error of the code under test goes to a scratch file, so that the texts Lean's
\ runtime prints (an uncaught exception, an internal panic) are read back at the end.
s" bridge-calls.err" scratch-file 2constant err-name
err-name w/o create-file throw constant err-fid
: stderr ( -- fid ) err-fid ;
require ../../src/load/run.fs
include ../support/run-args.fs
lf-rt order+

\ The seed loaded, its imports bound and its constants initialised by one run (prints 5).
T{ s" --seed tests/il/fixtures/options.seed profiled 4" run$ -> 0 }T
: overrides ( -- o ) 0 box internal-get-option-overrides ;
\ Options.empty: constructor 0, its map an empty tree (Std's leaf, constructor 1 of no
\ fields: box 1), hasTrace false.
T{ overrides dup obj-tag over 0 ctor-get rot 8 ctor-get-uint8 -> 0 1 box 0 }T
T{ overrides overrides = -> true }T
T{ 7 box ' internal-get-option-overrides rs-checked overrides = -> true }T
\ profileit with the profiler off: the closure's value at Unit.
: answer ( unit -- n ) drop 41 box ;
: fn ( -- c ) ['] answer 1 0 alloc-closure ;
: category ( -- s ) s" probe" mk-string ;
T{ category overrides fn 0 box profileit -> 41 box }T
T{ category overrides fn 0 box ' profileit rs-checked -> 41 box }T
\ The category "import" alone is a part of its own for elab --times (bridge/times.fs), when
\ the clocks are on; the value is the same.
lf-bridge >order lf-bridge-private >order lf-lib-private >order
: part-seen ( unit -- part ) drop tm tm-watch sw-part @ box ;
: part-of ( c-addr u -- part ) mk-string overrides ['] part-seen 1 0 alloc-closure 0 box profileit ;
T{ s" import" part-of -> 0 box }T
times-on
T{ s" import" part-of s" probe" part-of s" imports" part-of -> part-imports box part-rest box part-rest box }T
\ after-import's word is run once, on what the next import gives: not on another category's
\ value, nor on that of an import made inside it, nor on the one after.
variable t-given
: t-noted ( r -- ) t-given @ 10 * swap unbox + t-given ! ;
: t-import-of ( xt -- r ) >r s" import" mk-string overrides r> 1 0 alloc-closure 0 box profileit ;
: t-five ( unit -- r ) drop 5 box ;
: t-around ( unit -- r ) drop ['] t-five t-import-of drop  t-given @ 0= 7 and box ;
0 t-given !  ' t-noted after-import
T{ s" probe" part-of t-given @ ' t-around t-import-of t-given @ ' t-five t-import-of t-given @ -> part-rest box 0 7 box 7 5 box 7 }T
T{ tm tm-watch sw-part @ -> part-rest }T
false tm tm-on ! previous previous previous
\ category and options borrowed: their counts as before.
T{ category dup overrides fn 0 box profileit drop rc@ -> 1 }T
\ review tr-p3a L3: a fresh Options of count 1 (Options.empty is persistent, so its count
\ never shows): constructor 0, the empty tree, hasTrace false; still 1 after profileit.
: fresh-opts ( -- o ) 0 1 1 alloc-ctor dup 0 1 box ctor-set dup 8 0 ctor-set-uint8 ;
: opts-after ( -- rc ) category fresh-opts tuck fn 0 box profileit drop rc@ ;
T{ opts-after -> 1 }T
\ with the profiler on (the fixture's profiledOn): an internal panic, no value.
T{ 4 box s" profiledOn" il-find ' execute catch nip nip -> rt-internal-panic }T
T{ 4 box s" profiled" il-find execute -> 5 box }T
\ src/il/load.fs's report of an initialiser's IO error, by the seed's IO.Error.toString:
\ the result borrowed, and io-value's failure after it.
lf-il-private order+
\ IO.userError, the seed's export of lean_mk_io_user_error (review tr-p3b M2).
: user-error ( s -- e ) s" mk-io-user-error" il-find execute ;
: boom ( -- r ) s" boom" mk-string user-error io-result-mk-error ;
T{ boom dup ' show-error rs-checked rc@ -> 1 }T
\ review tr-p3a L3: the error r holds still counted once after IO.Error.toString took it.
T{ boom dup ' show-error rs-checked 0 ctor-get rc@ -> 1 }T
T{ boom ' io-value catch nip -> decl-failed-throw }T
\ review tr-p3a L4: with no IO.Error.toString in the seed (0) nothing is printed, and one that
\ THROWs (a runtime word it reaches not written) prints nothing either; r as it was.
: unshown ( -- r ) s" unshown" mk-string user-error io-result-mk-error ;
: thrown ( e -- ) drop -4410 throw ;
T{ unshown dup 0 show-error-by dup rc@ swap 0 ctor-get rc@ -> 1 1 }T
T{ unshown dup ' thrown show-error-by rc@ -> 1 }T
\ What they printed on standard error, as Lean's runtime prints it.
err-fid close-file throw
: printed ( c-addr u -- flag ) err-name slurp-file 2swap search nip nip ;
T{ s\" uncaught exception: boom\nuncaught exception: boom\n" printed -> true }T
T{ s\" INTERNAL PANIC: profileit: the profiler's report is not written yet\n" printed -> true }T
T{ s" unshown" printed -> false }T
cr .( tests/il/bridge-calls.fs: all tests passed) cr
bye
