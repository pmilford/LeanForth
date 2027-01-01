\ Unit tests of src/il/run.fs, the command bin/leanforth run (docs/user/RUN.md),
\ on the real runtime (src/rt): every case of tests/il/fixtures/run.expected runs to
\ status 0 (tests/il/run-fixtures.py compares its output with pinned Lean's),
\ and each malformed command line, argument or name stops with its status.
\ The command reads next-arg's arguments; the tests give it their own vector.
\ Run from the repository root:  gforth tests/il/run-cli.fs
include ../support/tester.fs
include ../support/scratch.fs
\ Standard error into a file, for what run prints there.
s" il-run-cli.err" scratch-file 2constant err-name
err-name w/o create-file throw constant err-fid
: stderr ( -- fid ) err-fid ;
require ../../src/load/rt.fs
\ A runtime word of the test's own: it leaves one value too many, as a body
\ with an unbalanced stack would (run checks the depth, review tr-p2 L5).
\ Another raises an exception of Lean's interpreter, which run catches nowhere.
get-current lf-rt order+ lf-rt set-current
: il-test-two ( -- x x ) 1 1 ;
: il-test-raise ( -- ) s" (interpreter) IR of 'MM.g'" mk-string raise ;
order-
set-current
\ A test ALLOCATE for run.fs: it refuses every request once allocs-left (-1:
\ never) has run down.
variable allocs-left  -1 allocs-left !
: allocate ( u -- addr ior ) allocs-left @ 0= if drop 0 -59 exit then
  allocs-left @ 0> if -1 allocs-left +! then allocate ;
require ../../src/il/run.fs

\ ---- a command line of the test's own: argv's vector of C strings
include ../support/run-args.fs
require ../support/capture.fs

\ ---- the fixture seed loaded once (a name is declared once a process)
T{ s" --stats --seed tests/il/fixtures/run.seed" run$ -> 0 }T
T{ s" --seed tests/il/fixtures/run.seed" run$ -> 4 }T   \ loaded again: refused
\ ---- a scratch seed: a type argument, a function that did not compile, a
\ result of a type run cannot print and a Nat result that is an object
s" il-run.seed" scratch-file 2constant cli-seed
create sbuf 4096 allot  variable s#
: l+ ( c-addr u -- ) tuck sbuf s# @ + swap move s# +! 10 sbuf s# @ + c! 1 s# +! ;
: cli-seed! ( -- ) 0 s# ! s" lfseed 2 4.35.0 eb6cafb7290e8bd5f2937522d8d804f58f02bafc cli" l+ s" M Cli.A 0" l+
  s" F Cli.ty tobj 2 1 0 erased 2 1 tobj" l+ s" R 2" l+ s" Y Cli.ty 2 type Nat Nat" l+
  s" F Cli.bad tobj 1 1 1 tobj" l+
  s" V 2 tobj fap Cli.none 1 1" l+ s" R 2" l+ s" Y Cli.bad 1 Nat Nat" l+
  s" F Cli.tree tobj 1 1 1 tobj" l+ s" R 1" l+ s" Y Cli.tree 1 Nat IO Nat" l+
  s" F Cli.big tobj 1 1 1 tobj" l+
  s" V 2 obj ctor Cli.P 0 1 0 0 1 1" l+ s" R 2" l+ s" Y Cli.big 1 Nat Nat" l+
  s" F Cli.someInt tobj 1 1 1 tobj" l+
  s" V 2 obj ctor Option.some 1 1 0 0 1 1" l+ s" R 2" l+ s" Y Cli.someInt 1 Int Option Int" l+
  s" F Cli.half tobj 1 1 1 tobj" l+ s" R 1" l+ s" Y Cli.half 1 Float Float" l+
  s" E Cli.dup2 tobj 0 1 standard all lean_il_test_two" l+
  s" F Cli.unbal tobj 1 1 1 tobj" l+
  s" V 2 tobj fap Cli.dup2 0" l+ s" R 2" l+ s" Y Cli.unbal 1 Nat Nat" l+
  s" F Cli.str tobj 1 1 1 tobj" l+ s" R 1" l+ s" Y Cli.str 1 Nat String" l+
  s" E Cli.gone tobj 0 1 standard all lean_il_test_gone" l+
  s" F Cli.callGone tobj 1 1 1 tobj" l+
  s" V 2 tobj fap Cli.gone 0" l+ s" R 2" l+ s" Y Cli.callGone 1 Nat Nat" l+
  s" F Cli.callsGone tobj 1 1 1 tobj" l+
  s" V 2 tobj fap Cli.callGone 1 1" l+ s" R 2" l+ s" Y Cli.callsGone 1 Nat Nat" l+
  s" E BaseIO.asTask obj 4 1 0 erased 2 0 obj 3 0 tobj 4 0 void 1 standard all lean_io_as_task" l+
  s" E Task.get tobj 2 1 0 erased 2 0 obj 1 standard all lean_task_get_own" l+
  s" F Cli.taskGone tobj 1 1 0 tobj" l+ s" V 2 tobj fap Cli.callGone 1 1" l+ s" R 2" l+
  s" F Cli.spawnGone tobj 1 1 1 tobj" l+ s" V 2 obj pap Cli.taskGone 0" l+
  s" V 3 tobj num 0" l+ s" V 4 obj fap BaseIO.asTask 4 _ 2 3 _" l+
  s" V 5 tobj fap Task.get 2 _ 4" l+ s" R 5" l+ s" Y Cli.spawnGone 1 Nat Nat" l+
  s" E Cli.raise tobj 0 1 standard all lean_il_test_raise" l+
  s" F Cli.callRaise tobj 1 1 1 tobj" l+
  s" V 2 tobj fap Cli.raise 0" l+ s" R 2" l+ s" Y Cli.callRaise 1 Nat Nat" l+
  s" end 1 13 5" l+ ;
: written ( c-addr u -- )
  w/o create-file throw >r sbuf s# @ r@ write-file throw r> close-file throw ;
cli-seed! cli-seed written
\ Loaded before any NAME runs: a run seals the compiled program (review tr-p2 M4).
T{ line{ s" --seed" arg+ cli-seed arg+ }line -> 0 }T

\ A second seed, without a name: loaded, nothing run.
s" il-run2.seed" scratch-file 2constant cli-seed2
0 s# ! s" lfseed 2 4.35.0 eb6cafb7290e8bd5f2937522d8d804f58f02bafc cli" l+
s" M Cli.B 0" l+ s" F Cli.two tobj 0" l+
s" V 1 tobj num 2" l+ s" R 1" l+ s" end 1 1 0" l+ cli-seed2 written
T{ line{ s" --seed" arg+ cli-seed2 arg+ }line -> 0 }T
\ A seed whose function opens 257 bodies and ends one: refused when it is loaded (a body
\ nested too deep that is whole is refused at its first use: Cli.pit below).
s" il-run5.seed" scratch-file 2constant cli-seed5
0 s# ! s" lfseed 2 4.35.0 eb6cafb7290e8bd5f2937522d8d804f58f02bafc cli" l+
s" M Cli.E 0" l+ s" F Cli.deep tobj 1 1 1 tobj" l+
: nest ( -- ) 257 0 do s" J 1 0" l+ loop ; nest s" R 1" l+ s" end 1 1 0" l+ cli-seed5 written
T{ line{ s" --seed" arg+ cli-seed5 arg+ }line -> 4 }T
\ A UInt64 constant whose initialiser THROWs (it calls a runtime word not written
\ yet): the run stops with status 5 before NAME, as Lean's main does, never a
\ result made from the constant's empty cell with status 0 (review tr-s1 H1);
\ --verbose names it.
s" il-run4.seed" scratch-file 2constant cli-seed4
0 s# ! s" lfseed 2 4.35.0 eb6cafb7290e8bd5f2937522d8d804f58f02bafc cli" l+
s" M Cli.D 0" l+ s" F Cli.k u64 0" l+ s" V 1 u64 fap Cli.gone 0" l+ s" R 1" l+
s" F Cli.useK u64 1 1 1 tobj" l+
s" V 2 u64 fap Cli.k 0" l+ s" R 2" l+ s" Y Cli.useK 1 Nat UInt64" l+ s" end 1 2 0" l+
cli-seed4 written
T{ line{ s" --verbose" arg+ s" --seed" arg+ cli-seed4 arg+ s" Cli.useK" arg+ s" 5" arg+ }line
   -> 5 }T
\ --keep-going, a development aid: the initialisers after a failed one run too (Cli.k2
\ is made), and --stats lists each failure; the run still stops with status 5 before
\ NAME, with and without a NAME, never a result.
s" il-run6.seed" scratch-file 2constant cli-seed6
0 s# ! s" lfseed 2 4.35.0 eb6cafb7290e8bd5f2937522d8d804f58f02bafc cli" l+
s" M Cli.K 0" l+ s" F Cli.k1 u64 0" l+ s" V 1 u64 fap Cli.gone 0" l+ s" R 1" l+
s" F Cli.k2 tobj 0" l+ s" V 1 tobj num 2" l+ s" R 1" l+
s" F Cli.useK2 tobj 1 1 1 tobj" l+
s" V 2 tobj fap Cli.k2 0" l+ s" R 2" l+ s" Y Cli.useK2 1 Nat Nat" l+ s" end 1 3 0" l+
cli-seed6 written
T{ line{ s" --keep-going" arg+ s" --stats" arg+ s" --seed" arg+ cli-seed6 arg+
   s" Cli.useK2" arg+ s" 5" arg+ }line s" Cli.k2" info-find info-cell @ @ -> 5 5 }T   \ 2, boxed
\ A malformed record the loader reads (the done check of the bridge, 2026-12-19): an X of a
\ name never declared, and one with a field too many, refused at their line (status 4).
s" il-run8.seed" scratch-file 2constant cli-seed8  s" il-run9.seed" scratch-file 2constant cli-seed9
: x-head ( -- ) 0 s# ! s" lfseed 2 4.35.0 eb6cafb7290e8bd5f2937522d8d804f58f02bafc cli" l+ ;
: x-seed ( c-addr u -- ) l+ s" end 1 1 0" l+ cli-seed8 written ;
x-head s" M Cli.X 0" l+ s" F Cli.x tobj 0" l+ s" V 1 tobj num 1" l+ s" R 1" l+
s" X No.Such.Decl lean_il_no_such" x-seed
T{ line{ s" --seed" arg+ cli-seed8 arg+ }line -> 4 }T
x-head s" M Cli.X2 0" l+ s" X Cli.x lean_il_cli_x extra" x-seed
T{ line{ s" --seed" arg+ cli-seed8 arg+ }line -> 4 }T
x-head s" M Cli.X3 0" l+ s" X Cli.x lean_il_cli_x" l+ s" end 1 0 0" l+ cli-seed9 written
T{ line{ s" --seed" arg+ cli-seed9 arg+ }line -> 0 }T   \ well formed: loaded
s" il-run7.seed" scratch-file 2constant cli-seed7
0 s# ! s" lfseed 2 4.35.0 eb6cafb7290e8bd5f2937522d8d804f58f02bafc cli" l+
s" M Cli.L 0" l+ s" F Cli.l1 u64 0" l+ s" V 1 u64 fap Cli.gone 0" l+ s" R 1" l+
s" end 1 1 0" l+ cli-seed7 written
T{ line{ s" --keep-going" arg+ s" --seed" arg+ cli-seed7 arg+ }line -> 5 }T
\ Whether standard error holds a text.
: err-has? ( c-addr u -- flag ) err-fid flush-file drop err-name slurp-file 2swap search nip nip ;
\ A body that cannot be read, met first by a call (the end of this file) or by a report on
\ every body (--stats, a seed of its own).
s" il-run10.seed" scratch-file 2constant cli-seed10
x-head s" M Cli.S 0" l+ s" F Cli.spoiled tobj 1 1 1 tobj" l+ s" V 2 tobj num 12a" l+ s" R 2" l+
s" Y Cli.spoiled 1 Nat Nat" l+ s" F Cli.pit tobj 1 1 1 tobj" l+
: pit ( n -- ) dup 0 ?do s" J 2 0" l+ loop 1+ 0 ?do s" R 1" l+ loop ;
257 pit s" Y Cli.pit 1 Nat Nat" l+ s" end 1 2 0" l+ cli-seed10 written
T{ line{ s" --seed" arg+ cli-seed10 arg+ }line -> 0 }T
x-head s" M Cli.T 0" l+ s" F Cli.spoiled2 tobj 1 1 1 tobj" l+ s" R 1 1" l+ s" end 1 1 0" l+
cli-seed8 written
T{ line{ s" --stats" arg+ s" --seed" arg+ cli-seed8 arg+ }line -> 4 }T
\ A body that cannot be read and that an initialiser needs: the status of a malformed seed
\ (4), or 3 for one nested too deep, not that of an initialiser that failed (5). The
\ initialiser's own body, one that it calls, and with --keep-going the first failure's.
s" il-run11.seed" scratch-file 2constant cli-seed11
: init-seed ( -- n ) s" end 1 1 0" l+ cli-seed11 written
  line{ s" --seed" arg+ cli-seed11 arg+ }line ;
T{ x-head s" M Cli.I1 0" l+ s" F Cli.i1 tobj 0" l+ s" V 1 tobj num 12a" l+ s" R 1" l+
   init-seed -> 4 }T
T{ s" does not compile: Cli.i1" err-has? -> true }T
T{ x-head s" M Cli.I2 0" l+ s" F Cli.i2 tobj 0" l+ 257 pit init-seed -> 3 }T
x-head s" M Cli.I3 0" l+ s" F Cli.i3 tobj 1 1 1 tobj" l+ s" R 1 1" l+
s" F Cli.i4 tobj 0" l+ s" V 1 tobj num 1" l+ s" V 2 tobj fap Cli.i3 1 1" l+ s" R 2" l+
s" end 1 2 0" l+ cli-seed11 written
T{ line{ s" --seed" arg+ cli-seed11 arg+ }line -> 4 }T
x-head s" M Cli.I5 0" l+ s" F Cli.i5 u64 0" l+ s" V 1 u64 fap Cli.gone 0" l+ s" R 1" l+
s" F Cli.i6 tobj 0" l+ s" V 1 tobj num 12a" l+ s" R 1" l+ s" end 1 2 0" l+ cli-seed11 written
T{ line{ s" --keep-going" arg+ s" --seed" arg+ cli-seed11 arg+ }line -> 5 }T
\ A pipe as a seed: refused with the reason (status 4).
s" il-fifo2" scratch-file 2constant cli-fifo
: fifo-make ( -- ) pad 0 s" mkfifo " bytes-append cli-fifo bytes-append
  s"  2>/dev/null; (timeout 10 cp tests/il/fixtures/run.seed " bytes-append
  cli-fifo bytes-append s"  2>/dev/null &)" bytes-append system ;
: pipe-seed ( -- code ) fifo-make line{ s" --seed" arg+ cli-fifo arg+ }line ;
T{ ' pipe-seed >string-execute s" a seed must be a file: a pipe cannot be read again"
   search nip nip -> 4 true }T
\ A body is compiled at its first use (src/il/stubs.fs), but --stats, --missing, --no-init
\ and --trace-stop are of all of them: each compiles the seed's two functions, which nothing
\ calls; a run without them compiles none.
: f-line ( n -- c-addr u ) >r s" F Cli.u" pad swap move r> 0 <# #s #> pad 7 + swap move
  pad 8 s"  tobj 1 1 1 tobj" bytes-append ;
: unused-seed ( n -- ) {: n :} x-head s" M Cli.U 0" l+ n f-line l+ s" R 1" l+
  n 5 + f-line l+ s" R 1" l+ s" end 1 2 0" l+ cli-seed8 written ;
\ Whether the function of number n (0 to 4) is still not compiled after a run of options.
: unused ( c-addr u n -- flag ) dup >r unused-seed
  line{ s" --seed" arg+ cli-seed8 arg+ words+ }line drop
  r> f-line drop 2 + 6 info-find info-maker @ 0<> ;
T{ s" " 0 unused s" --stats" 1 unused s" --missing" 2 unused s" --no-init" 3 unused
   s" --trace-stop" 4 unused -> true false false false false }T
\ The review's seed (2026-12-21, A1): an exported function that reads a constant whose body
\ does not compile: status 5 and the constant's name, never its cell's 0 with status 0. (It seals the
\ program: no seed loads after it.)
s" il-run10.seed" scratch-file 2constant cli-seed10
x-head s" M P.A 0" l+ s" F P.c u64 0" l+ s" V 1 u64 fap P.none 0" l+ s" R 1" l+
s" F P.f u64 1 1 0 u64" l+ s" V 2 u64 fap P.c 0" l+ s" R 2" l+ s" Y P.f 1 UInt64 UInt64" l+
s" X P.f lean_il_probe_f" l+ s" end 1 2 0" l+ cli-seed10 written
: p-run ( -- code ) line{ s" --seed" arg+ cli-seed10 arg+ s" P.f" arg+ s" 5" arg+ }line ;
T{ ' p-run >string-execute s\" call of a declaration that did not compile: P.c\n"
   string-prefix? -> 5 true }T


\ ---- every fixture case: NAME and its arguments, separated by tabs; but
\ buildTree 1000, which recurses deeper than Gforth's default return stack
\ (run starts Gforth with -r 128M; run-fixtures.py runs the case so)
: tab-split ( c-addr u -- rest-addr rest-u c-addr' u' )
  2dup 9 byte-scan 2swap 2 pick - 2>r dup if 1 /string then 2r> ;
: tabs+ ( c-addr u -- ) begin dup while tab-split arg+ repeat 2drop ;
create case-line 1024 allot
: case? ( c-addr u -- flag ) 2dup 5 min s" case " compare 0=
  -rot 14 min s" case buildTree" compare 0<> and ;
: case-run ( c-addr u -- n ) line{ 5 /string tabs+ }line ;
: cases ( fid -- ran failed ) 0 0 rot {: fid :}
  begin case-line 1024 fid read-line throw while case-line swap 2dup case? if
    case-run if 1+ then swap 1+ swap else 2drop then repeat drop ;
s" tests/il/fixtures/run.expected" r/o open-file throw constant expected
T{ expected cases -> 58 0 }T
expected close-file throw
\ An empty argument is an empty String, not the end of the command line; an
\ `initialize` constant holds the value its init function made (slice S1):
\ Run.lean's strLen and aInit.
T{ line{ s" strLen" arg+ s" " arg+ }line -> 0 }T
T{ s" aInitLength 1" run$ -> 0 }T

\ ---- the options, and each way a command line is refused
\ --no-init: the seeds compiled, never initialised, so no NAME runs (review tr-p3b L8): 5.
T{ s" --no-init --verbose sumTo 3" run$ -> 5 }T
T{ s" --no-init --stats" run$ -> 0 }T
T{ s" buildTree 50" run$ -> 0 }T
T{ s" " run$ -> 4 }T                   \ no seed and no name
T{ s" --seed" run$ -> 4 }T             \ --seed without its file
T{ s" --frob" run$ -> 4 }T
T{ s" --seed tests/il/fixtures/none.seed" run$ -> 4 }T
T{ s" noSuchName" run$ -> 4 }T
T{ s" sumTo" run$ -> 4 }T              \ an argument missing
T{ s" bump8 x" run$ -> 4 }T             \ a UInt8 that is not digits
T{ s" sumTo x" run$ -> 4 }T            \ not a Nat
T{ s" sumTo -1" run$ -> 4 }T
T{ s" Nat.add 1 2" run$ -> 2 }T        \ an extern: no signature run reads
T{ s" --stats sumTo 3" run$ -> 0 }T
: tabbed ( c-addr u -- n ) line{ tabs+ }line ;
T{ s\" sumTo\t 5  " tabbed -> 0 }T     \ spaces around an argument
T{ s\" optOr\tsome 4" tabbed s\" optOr\tnone" tabbed s\" optOr\tsomex 4" tabbed -> 0 0 4 }T
T{ s" negate 99999999999" run$ s" negate -x" run$ s" negate 1-" run$ -> 0 4 4 }T   \ a big Int
T{ s" notB maybe" run$ s" nextChar 'ab'" run$ s" unitArg (x)" run$ -> 4 4 4 }T
T{ s" bump8 300" run$ s" bump16 70000" run$ s" bump32 4294967296" run$ -> 4 4 4 }T
T{ s" arrSum [1]" run$ s" arrSum #[1" run$ s" treeSort 1]" run$ -> 4 4 4 }T
T{ s" treeSort [1" run$ s" arrSum #" run$ s" arrSum #[" run$ -> 4 4 4 }T
\ The stub runtime's recursive frees overflowed the return stack here; src/rt
\ frees by a worklist, so the tree of 100,000 insertions is let go in constant stack.
T{ s" buildTree 100000" run$ -> 0 }T
T{ s" Cli.ty 7" run$ s" Cli.bad 1" run$ s" Cli.tree 1" run$ s" Cli.big 1" run$ -> 0 5 2 2 }T
T{ s" Cli.someInt -3" run$ s" Cli.half 1" run$ -> 0 2 }T   \ some (-3); a Float argument
T{ s" Cli.unbal 1" run$ -> 5 }T       \ a value too many left on the stack
T{ s" Cli.str 1" run$ -> 2 }T          \ a scalar where its type needs a String object
\ A UInt64 argument up to 2^64-1; one more is refused.
T{ s" mix 18446744073709551615 1" run$ s" mix 18446744073709551616 1" run$ -> 0 4 }T
T{ s" mix 99999999999999999999999 1" run$ s" mix 1x 1" run$ -> 4 4 }T
T{ s" --missing" run$ s" --missing --stats" run$ s" --missing sumTo 2" run$ -> 0 0 0 }T
\ A runtime word the seed names and src/rt lacks: listed, and a call of it stops.
T{ s" --missing Cli.callGone 1" run$ -> 5 }T
\ An exception that nothing catches: Lean's text on standard error, not the THROW's number
\ (re-check of M1, R1); the text is taken, so the next one is its own.
T{ s" Cli.callRaise 1" ' run$ >string-execute nip s" uncaught exception: (interpreter) IR of 'MM.g'" err-has?
   -> 5 0 true }T
lf-il-private order+
T{ -9 ' status >string-execute s" THROW -9 " search nip nip -> 5 true }T
T{ ir-refused-throw ' status >string-execute nip -> 5 0 }T   \ its reason was printed already
order-
\ --trace-stop: the Lean declarations on the return path of that stop (part P3c).
: traced$ ( c-addr u -- n addr u ) ['] run$ >string-execute ;
: path-has? ( addr u c-addr2 u2 -- flag ) search nip nip ;
[defined] stored-backtrace [if]
T{ s" --trace-stop Cli.callsGone 1" traced$ 2dup s" return path:" path-has? -rot
   2dup s" Cli.callGone" path-has? -rot s" not-yet" path-has? -> 5 true true false }T
T{ s" --trace-stop Cli.callGone 1" traced$ 2dup s" return path:" path-has? -rot
   s" Cli.callGone" path-has? -> 5 true false }T   \ NAME itself is entered by EXECUTE
T{ s" Cli.callGone 1" traced$ s" return path:" path-has? -> 5 false }T
T{ s" --trace-stop sumTo 3" traced$ s" return path:" path-has? -> 0 false }T
\ A stop inside a task, which lib/bounds.fs's finally rethrows around the task's run: the
\ path still names the task's calls (review tr-p3c L4: the first THROW's backtrace kept).
T{ s" --trace-stop Cli.spawnGone 1" traced$ s" Cli.callGone" path-has? -> 5 true }T
[else]   \ Gforth 0.7.3 keeps no backtrace: the run says so
T{ s" --trace-stop Cli.callsGone 1" traced$ s" needs Gforth 1.0's backtrace" path-has? -> 5 true }T
[then]
\ The program is sealed now: a seed of new names loaded after a run is refused.
s" il-run3.seed" scratch-file 2constant cli-seed3
0 s# ! s" lfseed 2 4.35.0 eb6cafb7290e8bd5f2937522d8d804f58f02bafc cli" l+
s" M Cli.C 0" l+
s" F Cli.three tobj 0" l+ s" V 1 tobj num 3" l+ s" R 1" l+ s" end 1 1 0" l+ cli-seed3 written
T{ line{ s" --seed" arg+ cli-seed3 arg+ }line s" Cli.three" info-find -> 4 0 }T

\ ---- the heap refusing: no room for the loader or the seed (status 3)
: refused ( k c-addr u -- n ) rot allocs-left ! run$ -1 allocs-left ! ;
T{ 1 s" sumTo 1" refused -> 3 }T
: seed-refusals ( -- n ) 0 8 2 do i s" --seed tests/il/fixtures/run.seed" refused 3 = - loop ;
T{ seed-refusals 0> -> true }T
\ A body of the seed that cannot be read (cli-seed10), met by the run's first call of it: the
\ reason on standard error, and the status of a seed refused when it is loaded (4), or 3 for
\ one nested too deep.
T{ line{ s" Cli.spoiled" arg+ s" 5" arg+ }line
   s" does not compile: Cli.spoiled" err-has? s" its body in the seed file is malformed" err-has?
   -> 4 true true }T
\ The same for a body that is read and does not compile.
T{ line{ s" Cli.bad" arg+ s" 5" arg+ }line drop  s" does not compile: Cli.bad" err-has?
   s" the reason: a call of a name with no usable declaration" err-has? -> true true }T
T{ line{ s" Cli.pit" arg+ s" 5" arg+ }line  s" is nested too deep" err-has? -> 3 true }T
bye
