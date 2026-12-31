\ Externs of Lean 4.35.0's Init, Std and Lean that the runtime's groups 1 to 9 lack,
\ found by loading the seeds (`bin/leanforth run --seed ... --missing`; tr-s1, step 3 of
\ docs/development/RUNTIME.md's "Not here yet"), each Lean's C function under its rule
\ name (lean_array_uget_borrowed is array-uget-borrowed). Untrusted.
\
\ Arrays (lean.h 1076-1118): array-uget-borrowed ( a i -- x ), array-fget-borrowed
\ ( a i -- x ) and array-get-borrowed ( def a i -- x ), the reads that leave the
\ element's count alone; an index out of bounds panics as array-get does (def counted
\ up, Lean's message). sarray-dec-eq ( a1 a2 -- u8 ): two scalar arrays of one element
\ size with the same bytes (lean.h 1271-1275; both borrowed). byteslice-beq
\ ( slice1 slice2 -- u8 ): the bytes of two ByteSlices (byteslice.cpp; both borrowed).
\
\ Linear marks (lean.h 775-790, 1130-1139, 1259-1268, 1445-1455): the top bit of the
\ header's m_other byte of an array, a scalar array or a string (sarray-elem-size masks it
\ out). array-, sarray- and string-mark-linear ( a -- r ) set it on a's exclusive copy (a
\ itself when exclusive); array-, sarray- and string-propagate-mark ( src dst -- r ) mark
\ dst when src is marked (src borrowed), else give dst. A runtime copy makes a new header,
\ so a copy is unmarked, as Lean's. Lean's copy of a marked object also prints a panic
\ (a profiling aid, lean_copy_expand_array_nonlinear); the runtime's copies do not.
\
\ Scalars and objects (lean.h 348, 767, 2293, 2815, 3170, 3236, 3453; io.cpp 1612-1634):
\ uint64-mix-hash ( h k -- h' ) (MurmurHash2's 64-bit step, Lean's mixHash: hash64.fs's
\ mix-hash),
\ int64-to-int-sint ( u -- x ), strict-or and strict-and ( b1 b2 -- b ), is-scalar and
\ is-exclusive-obj ( x -- u8 ), ptr-addr ( o -- usize ), void-mk ( x -- box0 ) (x let
\ go), runtime-mark-persistent ( o -- o ) (nothing is marked: in Lean the mark only saves
\ later counting, and no program sees it. Here the walk over all that an imported
\ Environment reaches cost more than it saved: 3.7 G of 117 G instructions for a file over
\ Mathlib, 2026-12-30), runtime-first-marked ( -- o | 0 ) (the first object given to it,
\ borrowed: in a run of Lean's front end the Environment that the file imported,
\ Environment.lean 2403, given before any code of the file runs. It has a count of its
\ own, never given back: so it stays, and nothing that it reaches is changed in place),
\ runtime-when-marked! ( xt | 0 -- ) (xt ( -- ) runs at that moment, once),
\ runtime-forget ( o -- box0 ) (o kept, never freed),
\ runtime-hold ( o -- box0 ) (o borrowed), expr-data ( e -- u ) (an Expr's cached data,
\ the UInt64 after its object fields; e borrowed), state-sharecommon ( tc s a -- p )
\ (ShareCommon.State.shareCommon, sharecommon.cpp: the pair (a, s), as its Lean definition
\ says; tc borrowed. The C++ also makes equal sub-objects one and notes them in s. Pointer
\ equality, the memory used and the time of later walks, which remember nodes by address,
\ can tell, and a module file's bytes where numbers of 2^63 and more are in it. Of Lean's
\ own code only bv_decide calls it. share.fs has the other one, sharecommon-quick).
\
\ Initialisation (io.cpp 76-84): io-initializing ( -- u8 ), 1 while the modules'
\ initialisers run, as IO.initializing, until io-mark-end-initialization ( -- ), which
\ the loader's caller runs once they are done (bin/leanforth run, before NAME); one
\ flag for the process, as Lean's g_initializing is.
\
\ The build's facts (lean.h 3461-3490, platform.cpp, version.h): each ( unit -- x ) with
\ the value of the pinned Lean 4.35.0 build the seeds come from (x86_64 Linux, release,
\ no LLVM back end, not stage 0 unless `build --as-stage0` said so with runtime-stage0!,
\ before any of Lean's code runs, which keeps the answer), the word size the host's
\ cell: version-get-major
\ -minor -patch -is-release -special-desc, system-platform-nbits -windows -osx -linux
\ -emscripten -target, get-githash, internal-is-stage0, internal-has-llvm-backend,
\ manual-get-root, and lean.h's limits get-max-ctor-fields, get-max-ctor-scalars-size,
\ get-max-ctor-tag and get-usize-size.
\
\ Not here: runtime-mark-multi-threaded (lean_runtime_mark_multi_threaded), refused as a
\ runtime word not written yet (the loader's not-yet word names it; no declaration of
\ Init, Std or Lean calls it but its own _boxed). Lean's lean_mark_mt makes each count of
\ the object graph negative, so that lean_is_exclusive is false from then on for every
\ object of it: isExclusiveUnsafe answers false and every in-place update (Array.push,
\ String.push, ...) copies. A runtime of one thread has no such mark; leaving o as it is
\ would answer isExclusiveUnsafe true, and an update in place would keep a mark Lean's
\ copy drops. It comes with part P6's threads, with the counts' sign.
\
\ State: the initialisation flag (one cell, the process's: Lean's g_initializing, which
\ every task reads; heap.fs lists it). Requires fixed.fs, array.fs, string.fs and
\ hash64.fs. Example:
\   0 box mk-empty-array-with-capacity 7 box array-push
\   dup 0 array-uget-borrowed unbox .  0 box over 3 box array-get-borrowed unbox .
\   \ prints: 7 0 (and Lean's index message on standard error)

base @ decimal
require ./fixed.fs
require ./array.fs
require ./string.fs
require ../lib/hash64.fs

rt-open
lf-rt set-current
\ ---- array reads, borrowed
rt-macro: array-uget-borrowed ( a i -- x ) array-get-core ;macro
rt-macro: array-fget-borrowed ( a i -- x ) unbox array-get-core ;macro
: array-get-borrowed ( def a i -- x )
  in-array? if rot drop array-fget-borrowed exit then array-get ;
: sarray-dec-eq ( a1 a2 -- u8 ) 2dup = if 2drop 1 exit then
  sarray-span rot sarray-span compare 0= 1 and ;
\ ByteSlice.beq (byteslice.cpp): a slice is a ByteArray, its start and its stop.
lf-rt-private set-current
: slice-bound ( slice i -- u ) ctor-get unbox ;
: slice-text ( slice -- c-addr u ) {: s :}
  s 0 ctor-get sarray-cptr s 1 slice-bound +  s 2 slice-bound s 1 slice-bound - ;
lf-rt set-current
: byteslice-beq ( slice1 slice2 -- u8 ) slice-text rot slice-text compare 0= 1 and ;

\ ---- linear marks
lf-rt-private set-current
$80 48 lshift constant linear-mark
: linear? ( o -- flag ) @ linear-mark and 0<> ;
: linear ( o -- o ) dup @ linear-mark or over ! ;
lf-rt set-current
: array-mark-linear ( a -- r ) ensure-exclusive-array linear ;
: sarray-mark-linear ( a -- r ) sarray-ensure-exclusive linear ;
: string-mark-linear ( s -- r ) string-ensure-exclusive linear ;
: array-propagate-mark ( src dst -- r ) swap linear? if array-mark-linear then ;
: sarray-propagate-mark ( src dst -- r ) swap linear? if sarray-mark-linear then ;
: string-propagate-mark ( src dst -- r ) swap linear? if string-mark-linear then ;

\ ---- scalars and objects
: uint64-mix-hash ( h k -- h' ) mix-hash ;
: int64-to-int-sint ( u -- x ) int64-to-int ;
: strict-or ( b1 b2 -- b ) or ;
: strict-and ( b1 b2 -- b ) and ;
: is-scalar ( x -- u8 ) 1 and ;
: is-exclusive-obj ( o -- u8 ) is-exclusive ;
: ptr-addr ( o -- usize ) ;
: void-mk ( x -- box0 ) dec 0 box ;
lf-rt-private set-current
1 cells context-record: marked-xt
: first-marked! ( o -- o ) dup inc dup first-marked !  marked-xt cell-take ?execute ;
lf-rt set-current
: runtime-when-marked! ( xt | 0 -- ) marked-xt ! ;
: runtime-mark-persistent ( o -- o ) first-marked @ 0= if first-marked! then ;
: runtime-first-marked ( -- o | 0 ) first-marked @ ;
: runtime-forget ( o -- box0 ) drop 0 box ;
: runtime-hold ( o -- box0 ) drop 0 box ;
macro: expr-data ( e -- u ) dup ctor-num-objs cells ctor-get-uint64 ;macro
: state-sharecommon ( tc s a -- p ) swap 0 ctor-2 nip ;

\ ---- initialisation
lf-rt-private set-current
create initializing 1 ,
lf-rt set-current
: io-initializing ( -- u8 ) initializing @ ;
: io-mark-end-initialization ( -- ) 0 initializing ! ;

\ ---- the build's facts, as the pinned Lean build has them
: version-get-major ( unit -- x ) drop 4 box ;
: version-get-minor ( unit -- x ) drop 35 box ;
: version-get-patch ( unit -- x ) drop 0 box ;
: version-get-is-release ( unit -- u8 ) drop 1 ;
: version-get-special-desc ( unit -- s ) drop s" " mk-string ;
: system-platform-nbits ( unit -- x ) drop 1 cells 8 * box ;
: system-platform-windows ( unit -- u8 ) drop 0 ;
: system-platform-osx ( unit -- u8 ) drop 0 ;
: system-platform-linux ( unit -- u8 ) drop 1 ;
: system-platform-emscripten ( unit -- u8 ) drop 0 ;
: system-platform-target ( unit -- s ) drop s" x86_64-unknown-linux-gnu" mk-string ;
lf-rt-private set-current
\ The build's githash (LEAN_GITHASH), which a module file's header must carry too.
: lean-githash ( -- c-addr u ) s" eb6cafb7290e8bd5f2937522d8d804f58f02bafc" ;
\ Its version, as a module file's header names it (get_short_version_string).
: lean-version-text ( -- c-addr u ) s" 4.35.0" ;
lf-rt set-current
: get-githash ( unit -- s ) drop lean-githash mk-string ;
lf-rt-private set-current
1 cells context-record: stage0-told
lf-rt set-current
: runtime-stage0! ( flag -- ) stage0-told ! ;
: runtime-stage0? ( -- flag ) stage0-told @ ;
: internal-is-stage0 ( unit -- u8 ) drop runtime-stage0? 1 and ;
: internal-has-llvm-backend ( unit -- u8 ) drop 0 ;
: manual-get-root ( unit -- s )
  drop s" https://lean-lang.org/doc/reference/4.35.0/" mk-string ;
: get-max-ctor-fields ( unit -- x ) drop 256 box ;
: get-max-ctor-scalars-size ( unit -- x ) drop 1024 box ;
: get-max-ctor-tag ( unit -- x ) drop max-ctor-tag box ;
: get-usize-size ( unit -- x ) drop 1 cells box ;
lf-rt-private set-current
rt-close
base !
