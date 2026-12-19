\ The build's facts that Lean 4.35.0's initialisers read (part P3a of the translation
\ route; docs/development/RUNTIME.md): Lean's C functions that answer a constant of the
\ build, each under its rule name (lean_closure_max_args is closure-max-args) with the
\ value pinned Lean 4.35.0 returns (x86_64 Linux release, multi-threaded, no address
\ sanitizer): tests/rt/facts-values.txt holds pinned Lean's own values, made by
\ tests/rt/facts_values.py. Untrusted.
\
\ Every word takes Lean's Unit argument (box 0, dropped) and answers:
\ - a Nat (a box): closure-max-args 16 (lean.h LEAN_CLOSURE_MAX_ARGS), max-small-nat
\   2^63-1 (LEAN_MAX_SMALL_NAT), libuv-version and openssl-version (the numbers of the
\   libraries pinned Lean is linked with, 1.48.0 and 3.6.0; LeanForth links neither, the
\   values say which build the seeds come from), internal-get-default-max-heartbeat and
\   internal-get-default-max-memory 0 (the build sets no default);
\ - a UInt32 or a Bool (a raw value): internal-get-hardware-concurrency (the machine's
\   logical cores online, lib/task.fs's task-cores, as std::thread::hardware_concurrency),
\   internal-get-believer-trust-level 1024 (kernel/environment.h), internal-is-debug 0,
\   internal-is-multi-thread 1, internal-has-address-sanitizer 0,
\   internal-get-default-verbose 1;
\ - a String: internal-get-build-type "Release" and the C compiler's and linker's
\   flags of the build (get-leanc-extra-flags, get-leanc-internal-flags,
\   get-internal-linker-flags ( unit -- s ), get-linker-flags ( static? -- s ) with
\   static? a Bool, ROOT standing for the toolchain's folder as in Lean's own text);
\   LeanForth compiles no C, so they only describe pinned Lean's toolchain.
\
\ State: none written after loading (the flags' texts are built in the dictionary while
\ this file loads; a String is made anew at each call, as Lean's mk_string does).
\ Requires string.fs and lib/task.fs. Example:
\   0 box closure-max-args unbox .   0 box internal-get-build-type string-text type
\   \ prints: 16 Release

base @ decimal
require ./string.fs
require ../lib/bounds.fs
require ../lib/task.fs

rt-open
lf-rt set-current
: closure-max-args ( unit -- n ) drop 16 box ;
: max-small-nat ( unit -- n ) drop max-small box ;
: libuv-version ( unit -- n ) drop 77824 box ;
: openssl-version ( unit -- n ) drop 811597824 box ;
: internal-get-default-max-heartbeat ( unit -- n ) drop 0 box ;
synonym internal-get-default-max-memory internal-get-default-max-heartbeat ( unit -- n )
: internal-get-hardware-concurrency ( unit -- u32 ) drop task-cores ;
: internal-get-believer-trust-level ( unit -- u32 ) drop 1024 ;
: internal-is-debug ( unit -- u8 ) drop 0 ;
: internal-is-multi-thread ( unit -- u8 ) drop 1 ;
: internal-has-address-sanitizer ( unit -- u8 ) drop 0 ;
: internal-get-default-verbose ( unit -- u8 ) drop 1 ;
: internal-get-build-type ( unit -- s ) drop s" Release" mk-string ;

\ ---- the toolchain's flags, texts too long for one line, built from pieces
lf-rt-private set-current
\ Each a cell-counted text built from pieces (bounds.fs's counted{ counted+ }counted).
counted{ s"  -fstack-clash-protection -ffp-contract=off -fdata-sections" counted+
  s"  -ffunction-sections -fPIC -fvisibility=hidden" counted+ }counted
  constant leanc-extra
counted{ s" --sysroot ROOT -nostdinc -isystem ROOT/include/clang" counted+ }counted
  constant leanc-internal
counted{ s" --sysroot ROOT -L ROOT/lib -L ROOT/lib/glibc -lc -lc_nonshared" counted+
  s"  -Wl,--as-needed -l:ld.so -Wl,--no-as-needed" counted+
  s"  -lpthread_nonshared -Wl,--as-needed" counted+
  s"  -Wl,-Bstatic -lgmp -lunwind -luv -lssl -lcrypto" counted+
  s"  -Wl,-Bdynamic -Wl,--no-as-needed" counted+
  s"  -fuse-ld=lld" counted+ }counted constant linker-internal
\ The system libraries both links end with.
: +system ( addr -- addr )
  s"  -Wl,--as-needed -lgmp -luv -lssl -lcrypto -lpthread -ldl -lrt" counted+
  s"  -Wl,--no-as-needed" counted+ s"  -Wl,--gc-sections -lm -ldl -pthread" counted+ ;
counted{ s"   -Wl,--start-group -lleancpp -lLean -Wl,--end-group -lStd" counted+
  s"  -Wl,--start-group -lInit -lleanrt -Wl,--end-group" counted+
  s"  -Wl,-Bstatic -lc++ -lc++abi -Wl,-Bdynamic -lLake" counted+
  s"  -lLeanExport" counted+ +system }counted constant linker-static
counted{ s"   -Wl,-Bstatic -lc++ -lc++abi -Wl,-Bdynamic -Wl,--as-needed" counted+
  s"  -lLake_shared -Wl,--no-as-needed -Wl,-Bsymbolic" counted+ +system }counted
  constant linker-shared
: text-string ( addr -- s ) cell-count mk-string ;
lf-rt set-current
: get-leanc-extra-flags ( unit -- s ) drop leanc-extra text-string ;
: get-leanc-internal-flags ( unit -- s ) drop leanc-internal text-string ;
: get-internal-linker-flags ( unit -- s ) drop linker-internal text-string ;
: get-linker-flags ( static? -- s ) if linker-static else linker-shared then text-string ;
rt-close
base !
