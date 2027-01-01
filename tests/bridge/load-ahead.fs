\ Unit tests of src/bridge/load-ahead.fs and src/rt/region-ahead.fs (ADR 0041): which module
\ files are read ahead, by how many workers, and when what lies ready is handed over; every
\ file damaged, no thread, no memory, a job that throws. That a worker writes nothing that
\ another one can see: load-closed.fs. Whole runs: tests/elab/elab_loaders.py. Run through
\ scripts/with-scratch.sh.
require ../support/heap-watch.fs
include load-files.fs

\ ---- What Lean needs of an import (importModulesCore), as bits: 1 all, 2 exported, 4 data,
\ 8 .ir, 16 met from a file without a header.
: needs ( need c-addr u -- need' ) s" X" nm -rot flagged swap need-of ;
T{ true file-need  false file-need -> 7 21 }T
\ From a file without a header everything is needed whole, whatever the import says.
T{ 21 s" " needs  21 s" e" needs  21 s" m" needs -> 21 21 29 }T
\ From one with a header (7): its imports' data; more by `import all`, `public`, `meta`.
T{ 7 s" " needs  7 s" e" needs  7 s" a" needs  7 s" m" needs  7 s" aem" needs -> 4 6 5 12 15 }T
\ Of a module that is not needed whole (6, 4) only what it imports as public counts.
T{ 6 s" " needs  6 s" e" needs  6 s" a" needs  6 s" em" needs -> 0 6 0 14 }T
T{ 4 s" e" needs  4 s" " needs  4 s" ae" needs -> 4 0 4 }T
\ What needs its .ir needs that of all it imports.
T{ 12 s" " needs  14 s" e" needs  8 s" " needs  8 s" e" needs -> 8 14 8 8 }T
\ What is no import needs nothing.
T{ 0 box 7 need-of  s" X" nm 0 ctor-1 7 need-of -> 0 0 }T
T{ s" X" nm s" m" flagged dup true need-mark swap false need-mark -> char , char = }T
T{ s" ,A.B" line-name s" A.B" compare -> 0 }T

\ ---- Loaded: how many files lie ready then, and what Lean gets.
s" A" plainly 1 exprs constant tree   \ (one for all: each load only borrows it)
: loaded-by ( imports module? n -- ready )
  loaded# >r load-ahead loaded# r> - ;
: got ( deps c-addr u -- region | 0 )   \ as Lean reads a file; 0: an error
  path swap compacted-region-read
  dup io-result-is-ok if io-result-get-value 1 ctor-get else drop 0 then ;
: used ( xt -- n ) loaded-used# >r execute r> loaded-used# swap - ;
: whole ( c-addr u -- ior )   \ its three first files read as Lean does
  {: a u :}  mk-empty-array dup a u s" .olean" s+ got dup 0= if exit then
  array-push dup a u s" .olean.server" s+ got dup 0= if exit then
  array-push a u s" .olean.private" s+ got 0<> ;
: none ( -- a ) mk-empty-array ;
T{ tree false 0 loaded-by  pool-running? -> 0 false }T
\ Five files for each module but Lean's three parts of a module without a header are one.
T{ tree false 1 loaded-by  pool-running? -> 12 false }T
T{ none s" A.olean" got 0<>  loaded-used# -> true 1 }T
\ Once only: the second time the file itself is read.
T{ none s" A.olean" got 0<>  loaded-used# -> true 1 }T
T{ ahead-left none s" B.olean" got 0<>  loaded-used# -> true 1 }T
T{ tree false 2 loaded-by  tree false 6 loaded-by  tree false 100 loaded-by -> 12 12 12 }T
ahead-left

\ With a header the parts are three, and .ir only of what is imported whole or by `meta`.
: public ( c-addr u c-addr2 u2 -- imports ) 2>r nm 2r> flagged 1 exprs ;
: all-three ( -- flag ) s" P" whole s" Q" whole s" R" whole and and ;
T{ s" Q" s" " public true 1 loaded-by  ' all-three used -> 6 true 6 }T   \ Q, and P by its `public`
T{ s" R" s" " public true 1 loaded-by  s" R" s" a" public true 1 loaded-by
   s" R" s" m" public true 1 loaded-by -> 3 11 9 }T
ahead-left
\ A name that Lean finds no file for, one with no file, what is no import: passed over.
T{ s" Unknown" plainly s" Missing" plainly 0 box s" D" plainly 4 exprs false 2 loaded-by -> 3 }T
T{ s" x" mk-string false 2 loaded-by -> 0 }T
\ A file whose root is no module: it lies ready, and names no imports and no other part.
: no-data ( -- root )   \ a module's data in all but its tag: imports D, says it has a header
  s" D" plainly 1 exprs  mk-empty-array mk-empty-array mk-empty-array mk-empty-array  1 5 1 alloc-ctor
  4 field! 3 field! 2 field! 1 field! 0 field!  5 cells true flag-at ;
no-data 0 box s" S" s" .olean" saved  s" text" mk-string swap s" S" s" .olean.server" saved drop
T{ s" S" plainly 1 exprs false 2 loaded-by  s" S" s" " public true 2 loaded-by -> 1 1 }T
T{ none s" S.olean" got 0<> -> true }T   ahead-left
\ From lines, as a list's files give them.
: lines-by ( c-addr u n -- ready ) loaded# >r lines-ahead loaded# r> - ;
T{ s\" 5A\n,P\n5D\n" 3 lines-by  s\" 5A\n" 0 lines-by -> 17 0 }T
ahead-left
\ A module that is met again and then needs more, before its own imports are known and long
\ after: what it needs in all goes on to them. (Q's and P's .ir files too.)
T{ s\" (Q\n&Q\n" 1 lines-by  s\" &Q\n(Q\n" 1 lines-by  s\" &Q\n&W\n" 1 lines-by
   s\" %Q\n&W\n" 1 lines-by -> 10 10 19 19 }T   \ (% has all of Q read, but not P's .ir)
ahead-left

\ ---- Handed over only with the parts that it was walked with, only once hashed when a hash
\ is wanted, and with the bytes that were read, whatever became of the file since.
s" P" s" " public constant just-P
T{ just-P true 1 loaded-by  [: none s" P.olean.server" got drop ;] used -> 3 0 }T
: other-first ( -- )   \ its first part read again: another region in memory
  ahead-left  none s" P.olean" got  just-P true 1 loaded-by drop
  none swap array-push s" P.olean.server" got drop ;
T{ ' other-first used -> 0 }T
ahead-left
: one-more ( -- )   \ more of them than it was walked with
  none s" P.olean" got none swap array-push  s" D.olean" none -rot got array-push
  s" P.olean.server" got drop ;
T{ just-P true 1 loaded-by  ' one-more used -> 3 1 }T
ahead-left
\ An .ir goes with its own first part, the .ir.sig, and not with the .olean's.
: ir-taken ( -- )   \ of P, imported by `meta`
  none s" P.ir.sig" got  none swap array-push s" P.ir" got drop ;
T{ s" P" s" m" public true 1 loaded-by  ' ir-taken used -> 5 2 }T
ahead-left
\ A path whose hash alone is that of a file that lies ready gets its own file.
: hash-of ( c-addr u -- n ) path dup string-hash swap dec ;
: also-found-by ( c-addr u -- )   \ P.olean's entry
  hash-of  s" P.olean" hash-of 0 rah ah-files memo-or-0  swap 0 rah ah-files memo! throw ;
T{ just-P true 1 loaded-by  s" D.olean" also-found-by
   [: none s" D.olean" got drop ;] used -> 3 0 }T
ahead-left
\ Who is told what: the names in the order in which they are asked for, and the hashes.
2variable told   variable wrong
create sum' sha-digest-bytes allot
: right-sum? ( c-addr u digest -- flag )   \ that of the file now
  {: digest :}  slurp-file sum' span-sha256  sum' digest sha-digest= ;
: listen ( name-addr name-u c-addr u -- )
  drop {: n u a :}  told 2@ n u [char] / after-last-char s+ s"  " s+ told 2!
  bytes-known@ dup 0= a 0= = if 1 wrong +! then
  ?dup if n u rot right-sum? 0= if 1 wrong +! then then ;
: listening ( -- ) s" " told 2!  0 wrong !  ['] listen bytes-used! ;
: heard ( -- c-addr u n ) told 2@ wrong @ ;
: all-told ( -- )
  listening just-P true 2 loaded-by drop  s" P" whole drop  none s" D.olean" got drop ;
T{ ' all-told used  heard -rot s" P.olean P.olean.server P.olean.private D.olean " compare
   -> 3 0 0 }T
\ And who is told of a file before it is hashed: the same names, whether it lay ready or not.
2variable first-told   s" " first-told 2!
: listen-first ( name-addr name-u -- )
  [char] / after-last-char first-told 2@ 2swap s+ s"  " s+ first-told 2! ;
T{ ' listen-first bytes-wanted!  all-told  0 bytes-wanted!
   first-told 2@ s" P.olean P.olean.server P.olean.private D.olean " compare -> 0 }T
\ One who asks only when all is read gets the bytes: the files are read again.
0 bytes-used!  ahead-left
T{ just-P true 1 loaded-by  listening  ' all-told drop  [: s" P" whole drop ;] used  heard nip nip
   -> 3 0 0 }T
0 bytes-used!  ahead-left
: file-copied ( from-addr from-u to-addr to-u -- )
  2swap slurp-file 2swap w/o create-file throw >r  r@ write-file throw  r> close-file throw ;
: there ( c-addr u -- c-addr' u' ) scratch-folder s" /" s+ 2swap s+ ;
: root-imports# ( region -- n ) dup if region-root@ md-imports array-size then ;
\ B, which imports D, is another file by the time it is asked for: what was read counts.
: overwritten ( -- n n' )
  s" B" plainly 1 exprs false 1 loaded-by drop  s" D.olean" there s" B.olean" there file-copied
  none s" B.olean" got root-imports#  none s" B.olean" got root-imports# ;
T{ overwritten -> 1 0 }T
s" D" plainly 1 exprs s" B" plain-saved
ahead-left

\ ---- What the file's own code could reach is let go when the imports are made.
T{ tree false 1 loaded-by  runtime-first-marked 0=
   mk-empty-array runtime-mark-persistent drop  [: none s" A.olean" got drop ;] used -> 12 true 0 }T
\ The count of blocks is right when a worker allocates beside this process. Each of the two
\ goes on until both have added 200,000 (in rounds of 100), so that they add at the same
\ time however late one begins; and both only add: with what FREE takes off again, as many
\ could be lost of one as of the other.
2000 constant rounds-least
create rounds-of 2 cells allot     \ the rounds of this process and of the worker
: round ( k -- ) 100 0 do 1 live-blocks+! loop  1 swap cells rounds-of + +! ;
: both-done? ( -- flag ) rounds-of 2@ min rounds-least < 0= ;
: adds ( k -- ) begin dup round both-done? until drop ;
: worker-adds ( -- ) 1 adds ;
: added-beside ( -- )
  0 0 rounds-of 2!  pool-start throw  context-new throw dup ['] worker-adds job-submit throw
  0 adds  job-wait throw  context-free throw  pool-stop ;
\ What was added, taken off again by this process alone.
: rounds-off ( -- ) rounds-of 2@ + 100 * negate live-blocks+! ;
task-host task-threads = [if]
T{ live-blocks @ added-beside rounds-off live-blocks @ = -> true }T
[then]
\ Nothing stays behind: blocks, contexts, threads, files.
: loaded-and-left ( -- )   \ (Lean itself lets go of the one that it got)
  tree false 1 loaded-by drop  none s" A.olean" got ref compacted-region-free drop  ahead-left ;
: more-blocks ( xt -- n ) dup execute  live-blocks @ >r execute  live-blocks @ r> - ;
T{ ' loaded-and-left more-blocks -> 0 }T

\ ---- Damaged files: none is taken, the module's other ones are, and Lean's loop says of it
\ what it says without workers.
: put-file ( c-addr u name-addr name-u -- )
  there w/o create-file throw >r  r@ write-file throw  r> close-file throw ;
: says ( deps c-addr u -- c-addr' u' )
  path swap compacted-region-read dup io-result-is-ok if drop s" ok" exit then
  io-result-get-error 0 ctor-get string-text ;
create image 100000 allot   variable image#
: image-of ( c-addr u -- ) there slurp-file dup image# ! image swap move ;
: damaged ( n -- ready same? )   \ P's server part, its first n bytes alone
  s" P.olean.server" image-of  image swap s" P.olean.server" put-file
  just-P true 0 loaded-by drop  none s" P.olean" got none swap array-push s" P.olean.server" says
  just-P true 2 loaded-by -rot
  none s" P.olean" got none swap array-push s" P.olean.server" says compare 0=
  image image# @ s" P.olean.server" put-file  ahead-left ;
T{ 0 damaged  40 damaged  image# @ 8 - damaged  image# @ damaged
   -> 1 true 1 true 1 true 3 true }T
\ A header of another build; a pointer into nowhere: refused by the header, by the walk.
: spoiled ( x offset -- ready same? )
  s" P.olean" image-of  image + dup @ >r dup >r !  image image# @ s" P.olean" put-file
  none s" P.olean" says just-P true 2 loaded-by -rot  none s" P.olean" says compare 0=
  r> r> swap ! image image# @ s" P.olean" put-file  ahead-left ;
T{ 0 40 spoiled  12345 olean-header spoiled  -> 0 true 0 true }T
s" P.olean" image-of
T{ just-P true 2 loaded-by -> 3 }T   ahead-left

\ ---- Threads and memory at their end.
T{ 0 spawn-limit!  tree false 2 loaded-by  pool-running?  1 spawn-limit!  tree false 6 loaded-by
   true spawn-limit! -> 0 false 12 }T
ahead-left
\ An allocation refused, in a job or in this process: the files that could be read lie
\ ready, or the run ends as it does wherever memory ends; no worker is left.
: short-of ( k -- ior )
  heap-refusals !  tree false 1 ['] load-ahead catch  0 heap-refusals !  ahead-left
  dup if >r 2drop drop r> then ;
: memory-swept ( -- ends bad )
  0 0 200 1 do i short-of ?dup if rt-internal-panic <> 1 and +  swap 1+ swap then
    pool-running? if 100 + then loop ;
T{ memory-swept swap 0> -> 0 true }T
T{ tree false 1 loaded-by -> 12 }T   ahead-left

\ What a load leaves as it was: the pool's settings, for whoever starts it next.
: settings ( -- least workers ) task-pool pool-least @ task-workers ;
3 pool-workers!
T{ tree false 2 loaded-by settings -> 12 0 3 }T   ahead-left
\ Ctrl-C while a module's path is asked for, the n-th time: that step is done, and then it is
\ heard, not when all is read; nothing that a worker read or still reads stays behind.
variable until-struck   variable whole-steps
: strikes ( -- )
  -1 until-struck +!  until-struck @ if exit then
  getpid 2 nr-kill call-2 drop  100000 0 do loop  1 whole-steps +! ;
: struck-at ( n -- ior )
  until-struck !  tree false 1 ['] load-ahead catch dup if nip nip nip then ;
: struck ( n -- ior ready whole-steps least workers running? )
  0 whole-steps !  loaded# >r struck-at loaded# r> - whole-steps @ settings pool-running? ;
process-copies? [if]
' strikes is path-asked
T{ 1 struck  2 struck -> -28 0 1 0 3 false  -28 6 1 0 3 false }T
: struck-and-left ( -- ) 2 struck-at drop ahead-left ;
T{ ' struck-and-left more-blocks -> 0 }T
' noop is path-asked
[then]
task-cores pool-workers!
\ Where the system makes no SHA-256 nobody reads ahead what has to be hashed.
: none-made ( -- false ) false ;
' none-made ' system-sha256? replace-word
T{ loaders-most  ' listen bytes-used! loaders-most  tree false 2 loaded-by  0 bytes-used! -> 6 0 0 }T

\ A job that throws, whatever it had read: none of its files is taken. For want of memory it
\ is passed over; any other fault, one of the memory first of all, ends the load. (The last
\ tests: the words stay replaced.)
defer in-job   : throws ( -- ) in-job ;
' throws ' ir-read replace-word
: with-fault ( xt -- ior ready running? )
  is in-job  loaded# >r  tree false 2 ['] load-ahead catch dup if nip nip nip then
  loaded# r> -  pool-running?  ahead-left ;
: no-room ( -- ) rt-internal-panic throw ;
: refused-late ( -- ) region-throw throw ;
: bad-write ( -- ) 1 8 ! ;
: not-foreseen ( -- ) -77 throw ;
: left-over ( -- 1 ) 1 ;
T{ ' no-room with-fault  ' refused-late with-fault -> 0 0 false 0 0 false }T
T{ ' bad-write with-fault  ' not-foreseen with-fault  ' left-over with-fault
   -> -9 0 false -77 0 false task-unbalanced 0 false }T
\ And the same in the reading of one file.
' noop is in-job
: read-badly ( rd -- rd ) 1 8 ! ;   : read-late ( rd -- rd ) region-throw throw ;
' read-badly ' read-parts replace-word
T{ ' noop with-fault -> -9 0 false }T
' read-late ' read-parts replace-word
T{ ' noop with-fault -> 0 0 false }T
\ The C library's heap is made one before the threads start, and goes back to small steps
\ when they have ended; neither when there is nothing to read.
variable heap-told   \ a digit for each: 1 made one, 2 small steps, 9 while threads ran
: heap-noted ( digit -- ) pool-running? if drop 9 then  heap-told @ 10 * + heap-told ! ;
: shared-told ( -- flag ) 1 heap-noted true ;   ' shared-told ' c-heap-shared replace-word
: small-told ( -- )  2 heap-noted ;            ' small-told ' c-heap-small-steps replace-word
T{ none true 2 loaded-by heap-told @  tree false 2 loaded-by heap-told @ -> 0 0 0 12 }T
\ With nothing to be read no pool is begun.
variable begins
: begun ( -- ior ) 1 begins +! task-no-worker ;
' begun ' pool-start replace-word
T{ none true 2 loaded-by begins @  tree false 2 loaded-by begins @ -> 0 0 0 1 }T
\ Where threads or their waits are not safe no worker is proposed.
' none-made ' threads-safe? replace-word
T{ loaders-most -> 0 }T
cr .( tests/bridge/load-ahead.fs: all tests passed) cr bye
