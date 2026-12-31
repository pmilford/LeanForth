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
\ seed-open-text: the caller's block is the seed's, freed with it, also when it is refused.
: a-text ( c-addr u -- a-addr u ) dup allocate throw swap 2dup 2>r move 2r> ;
: texted ( c-addr u k -- outcome ) >r a-text r> heap-refusals ! ar sd seed-open-text ;
: run-text ( -- c-addr u ) s" tests/il/fixtures/run.seed" slurp-file ;
T{ live-blocks @  run-text 0 texted dup ok? sd seed-close  s" no seed" 0 texted
   run-text 1 texted  live-blocks @ 4 pick = -> live-blocks @ outcome-ok true outcome-invalid outcome-full true }T
T{ run-text 0 texted throw true digested true run-digest = -> true }T
\ seed-head: a record's first line, read into another arena from any place; the seed's own
\ record, its arena and its text stay, also the escapes of a name (fields are decoded in place).
: two-seeds ( -- c-addr u ) s\" lfseed 2 4.35.0 eb6cafb7290e8bd5f2937522d8d804f58f02bafc u\nF a%20b tobj 1 1 1 tobj\nR 1\nQ c 0\nF d%25 obj 0\nV 1 obj str x\nR 1\nend 0 2 0\n" ;
10000 il-arena-new drop constant ar2
: head-at ( offset -- decl true | outcome false ) 0 ar2 sd seed-head ;
: name= ( decl c-addr u -- flag ) rot decl-name @ cell-count compare 0= ;
\ (Before the record itself is read, which undoes the escapes where they lie.)
two-seeds s" F a" search 2drop two-seeds drop - constant at-a
two-seeds s" Q c" search 2drop two-seeds drop - constant at-c
two-seeds s" F d" search 2drop two-seeds drop - constant at-d
T{ two-seeds 0 texted -> outcome-ok }T
T{ at-a head-at swap s" a b" name=  at-a head-at drop decl-xs @ items -> true true 1 }T   \ twice
T{ at-a 0 sd seed-seek sd seed-record sd seed-decl @ constant a-decl -> outcome-ok char F outcome-ok }T
T{ at-d head-at swap s" d%" name=  a-decl s" a b" name=  sd seed-arena @ ar = -> true true true true }T
T{ at-d head-at drop dup decl-body @ swap decl-xs @ items -> 0 0 }T
T{ at-d 0 sd seed-seek sd seed-record  sd seed-decl @ s" d%" name= -> outcome-ok char F outcome-ok true }T
\ Not at an F record, in the middle of a line, behind the end; no room for it.
T{ at-c head-at at-d 2 + head-at 100000 head-at
   -> outcome-invalid false outcome-invalid false outcome-invalid false }T
\ seed-open-copy: the same from a copy: reading its records leaves the caller's bytes.
two-seeds a-text 2constant own-text
: copied ( k -- outcome ) heap-refusals ! own-text ar sd seed-open-copy ;
T{ sd seed-close  live-blocks @  0 copied  sd seed-record sd seed-decl @ s" a b" name=
   own-text two-seeds compare  sd seed-close  live-blocks @ 6 pick =
   -> live-blocks @ outcome-ok char F outcome-ok true 0 true }T
T{ live-blocks @  1 copied  0 heap-refusals !  live-blocks @ 2 pick = -> live-blocks @ outcome-full true }T
two-seeds 0 texted throw
8 il-arena-new drop constant ar-small
T{ at-d 0 ar-small sd seed-head  sd seed-arena @ ar =  sd seed-close -> outcome-full false true }T
cr .( tests/il/seed-open.fs: all tests passed) cr
bye
