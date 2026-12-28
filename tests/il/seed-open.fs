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
\ A body read and one passed over (seed-skim!), from the file in memory and as it comes:
\ every record's letter, line, offset and hash the same.
lf-il-private order+
: digest ( -- x ) 0 begin sd seed-record throw dup while
  swap 31 * + sd seed-hash@ + 31 * sd seed-line# + 31 * sd seed-offset drop + repeat drop ;
: digested ( skim -- x ) sd seed-skim! digest sd seed-close ;
: run-digest ( skim -- x ) 0 run-whole throw sd header-read throw digested ;
: streamed-digest ( skim -- x ) 0 open-refused throw digested ;
T{ false run-digest true run-digest over = swap true streamed-digest = -> true true }T
\ What a line of a body passed over may be: the lines that only skim-line refuses, a letter
\ with more behind it, a space at the end, an empty line, a letter of none; and the counts.
create body-text 200 allot  variable body#
: +line ( c-addr u -- ) tuck body-text body# @ + swap move body# +! lf-byte body-text body# @ + c! 1 body# +! ;
: skims ( c-addr u -- bodies-opened lines outcome )   \ of one line, its reader's rules strict
  0 body# ! s" " +line +line body-text body# @
  dup allocate throw swap 2dup 2>r move 2r> 16 16 sd /seed erase sd seed-reader reader-init throw
  reader-strict sd seed-reader reader-rules! sd seed-reader reader-whole
  sd seed-reader reader-line 2drop drop
  sd ['] skim-next catch ?dup if nip seed-caught 0 swap else nip outcome-ok then
  sd seed-line# swap sd seed-reader reader-free ;
T{ s" R 1" skims s" Z" skims s" G 1 2" skims -> -1 1 outcome-ok -1 1 outcome-ok -1 1 outcome-ok }T
T{ s" J 1 0" skims s" V 1 u8 num 1" skims s" O" skims -> 1 1 outcome-ok 0 1 outcome-ok 0 1 outcome-ok }T
T{ s" C Bool 1 u8 3" skims -> 2 1 outcome-ok }T
T{ s" RR 1" skims s" R 1 " skims s" " skims -> 0 1 outcome-invalid 0 1 outcome-invalid 0 1 outcome-invalid }T
T{ s" K 1" skims s" r 1" skims -> 0 1 outcome-invalid 0 1 outcome-invalid }T
cr .( tests/il/seed-open.fs: all tests passed) cr
bye
