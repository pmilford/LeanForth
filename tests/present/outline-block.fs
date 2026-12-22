\ The proof outline on inductive blocks fed from an export (plan task
\ 5.2.1a; review rvI21 R4-5, R4-6), which the command line cannot reach
\ yet (its reader refuses inductive types), so a test reaches it here:
\ - an empty block's declaration (lf-kind-block, ADR 0016 amendment 1) has
\   no type: the outline's statement line reads none and prints "none";
\ - a use of the recursor a block generated (ADR 0015 decision 12): the
\   log's resolve step for IE.B.rec names no slot (never IE.B's), and the
\   outline says the kernel generated it.
\ - a relaxed group (ADR 0023): each member is printed by itself, as
\   relaxed, never as rejected or accepted; and a printer that gets no
\   memory says so and leaves the stack as it was.
\ Each outline is printed, and the run must not throw. Test-only.
include ../support/heap-watch.fs
include ../support/tester.fs
include ../support/checks.fs
require ../../src/cli/print.fs
require ../../src/import/feed.fs

create stg /stage allot
create fdd /feed allot
variable env
: must ( flag -- ) 0= abort" outline-block: refused" ;
: staged ( c-addr u -- )
  16 stg stage-init ok? must stg stage-load-unchecked ok? must stg fdd lf-feed ok? must ;
: unstage ( -- ) lf-name-viewed? if lf-name-detach then stg stage-free ;
: fresh ( -- )
  1000000 lf-check-budget 64 lf-env-new ok? must dup env ! lf-env-use ok? must ;
: finish ( -- ) env @ lf-env-free ok? must unstage ;
: checked ( d -- outcome )
  ['] lf-check-declaration swap lf-env-step drop lf-env-view drop ;
pr-log-on

\ The empty block: rejected, and its outline prints without reading a type.
s" tests/core/check-block-cases/names.empty-block.ndjson" staged fresh
T{ 0 checked 0 lf-env-outcome -> outcome-rejected outcome-rejected }T
T{ outcome-rejected 0 false ' lf-outline catch -> 0 }T
finish

\ IE.B.useRec := @IE.B.rec.{u}, IE.B.rec left out: every resolve step
\ that names a slot names a declaration of the name it resolved, and one
\ resolves IE.B.rec to no slot (the generated recursor).
s" tests/core/check-block-cases/after.recursor-left-out-then-use-rec.ndjson" staged fresh
T{ 0 checked 3 checked -> outcome-ok outcome-ok }T
: resolve? ( s -- flag ) lf-log-rule@ lf-rule-resolve = ;
: named-right? ( s -- flag )
  dup lf-log-out@ dup 0< if 2drop true exit then
  lf-input-name swap lf-log-a@ lf-name-same? ;
: generated? ( s -- flag ) dup lf-log-out@ 0< swap lf-log-outcome@ ok? and ;
: resolves ( -- right? generated? )
  true false lf-log-count 1+ 1 ?do i resolve? if
    i named-right? rot and swap i generated? or then
  loop ;
T{ resolves -> true true }T
T{ outcome-ok 0 false ' lf-outline catch -> 0 }T
finish

\ even, odd and third, partial, the first two one group; then s, safe,
\ which uses one: what print would do, in file order from even on.
: file ( -- c-addr u ) s" tests/core/relaxed/partial-two.ndjson" ;
: own ( k -- d ) lf-input-count 4 - + ;
: base-checked ( -- ) 0 own 0 ?do i pr-due? if i pr-step 0= must then loop ;
: shown ( k -- due? fault? verdict )
  own dup pr-due? swap dup pr-step swap >r file r> false pr-print ;
file staged fresh base-checked
\ One not checked yet is due without a view of the environment (which sets lf-env-shown to 0).
T{ 3 lf-env-shown! 0 own pr-due? lf-env-shown 0 lf-env-shown! -> true 3 }T
T{ 0 shown 1 shown -> true false relaxed true false relaxed }T
T{ 2 shown 3 shown -> true false relaxed true false outcome-rejected }T
T{ 0 own pr-relaxed 3 own pr-relaxed -> lf-safety-partial 0 }T
\ No memory for the printer's block (freed first, so that it is asked for).
: starved ( xt -- )
  lf-ol-close drop 1 heap-refusals ! catch heap-refusals @ 0 heap-refusals ! ;
T{ 0 own lf-safety-partial ' lf-outline-relaxed starved -> 0 0 }T
T{ outcome-rejected 0 false ' lf-outline starved -> 0 0 }T
finish
\ Without an environment nothing is known to be relaxed.
file staged
T{ 0 own pr-relaxed -> 0 }T
unstage

cases-done
bye
