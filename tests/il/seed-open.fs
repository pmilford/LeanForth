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
\ seed-open-whole: the reader's buffer refused, or no such file, is full, and nothing is left
\ held; with room the text is in memory and no file is open.
: whole ( c-addr u k -- outcome ) heap-refusals ! ar sd seed-open-whole ;
: run-whole ( k -- outcome ) >r s" tests/il/fixtures/run.seed" r> whole ;
: none-whole ( -- outcome ) s" tests/il/fixtures/none.seed" 0 whole ;
T{ 1 run-whole none-whole -> outcome-full outcome-full }T
T{ live-blocks @  1 run-whole drop none-whole drop  live-blocks @ = -> true }T
lf-lib-private order+
T{ 0 run-whole sd seed-reader reader-fid @ sd seed-close -> outcome-ok 0 }T
\ seed-open-whole tells the file's name and its bytes; one that cannot be read tells nothing.
2variable told-name  variable told#  variable tellings
: told ( name-addr name-u c-addr u -- ) nip told# ! told-name 2! 1 tellings +! ;
lf-lib order+  ' told bytes-used!
T{ 0 run-whole sd seed-close  none-whole  told-name 2@ s" tests/il/fixtures/run.seed" compare tellings @
   s" tests/il/fixtures/run.seed" slurp-file nip told# @ = -> outcome-ok outcome-full 0 1 true }T
0 bytes-used!
cr .( tests/il/seed-open.fs: all tests passed) cr
bye
