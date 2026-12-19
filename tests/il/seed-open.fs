\ Unit tests of seed-read.fs's seed-open under a refusing heap (class 5 of
\ docs/development/TEST_COVERAGE_REVIEW.md): the reader's buffer is the first heap
\ block it asks for, and when the heap refuses it, seed-open ends full (never a THROW)
\ with the file unopened; with room it opens and closes the fixture seed.
\ tests/support/heap-watch.fs must come before the modules whose allocations it refuses.
include ../support/tester.fs
include ../support/heap-watch.fs
require ../../src/load/rt.fs
require ../../src/il/seed-read.fs
lf-il order+

create sd /seed allot
1000000 il-arena-new drop constant ar
: open-refused ( k -- outcome ) heap-refusals ! s" tests/il/fixtures/run.seed" ar sd seed-open ;
T{ 1 open-refused heap-refusals @ -> outcome-full 0 }T
T{ 0 open-refused dup ok? sd seed-close -> outcome-ok true }T
\ The refusal is not left set: the next open succeeds, and no block is left held.
T{ live-blocks @ 0 open-refused drop sd seed-close live-blocks @ = -> true }T
cr .( tests/il/seed-open.fs: all tests passed) cr
bye
