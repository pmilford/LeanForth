\ Whole runs of elab --all with the double of Lean's front end and three seeds without a
\ declaration: every file in two copies of this process, or by a double of bin/leanforth
\ (elab-all-launcher.sh). The real ones are tests/elab/elab_all.py's. Included in
\ elab.fs, before that loads seeds: a process loads them once, so each run is in a copy of
\ this one. Every copy ends by itself: none loops but one, which its limit ends.
[undefined] setenv [if] require unix/libc.fs [then]
mk-empty-array s" PlainModule" nm import-of array-push constant plain-imports
\ (The test's words stay before the libraries' private ones.)
lf-lib-private order+  lf-bridge-private order+  get-current order+
include ../support/scratch.fs
include ../support/copy-coverage.fs
s" elab-runs-list" scratch-file 2constant list$
s" elab-runs-results" scratch-file 2constant results$
: written ( c-addr u c-addr2 u2 -- )
  w/o create-file throw >r r@ write-file throw r> close-file throw ;
\ What Lean's code does with a file, by its name.
: named? ( c-addr u -- flag ) el el-file 2@ compare 0= ;
: loops ( -- ) begin 0 until ;   \ (elab.fs has an AGAIN of its own)
: signalled ( -- ) 0 39 call-1 16 62 call-2 drop ;   \ (one Gforth does not handle)
\ The descriptors from 3 on that have a place in a file, so no pipe's (lseek); how many the
\ process of the run had, noted once.
: open# ( -- n ) 0 64 3 do i 0 1 8 call-3 0< 0= if 1+ then loop ;
variable open-before   variable once  once off
: first? ( -- flag ) once @ 0= once on ;
: opens-noted ( -- ) first? if open# open-before ! then ;
: by-name ( -- )
  s" wrong.lean" named? if errors-only exit then
  s" ends.lean" named? if ends-itself exit then
  s" dies.lean" named? if signalled exit then
  s" loops.lean" named? if loops exit then
  s" peeks.lean" named? if open# 1+ open-before @ <> if ends-itself then then
  ." said by the file" cr good ;
: listed{ ( c-addr u -- )   \ the list's text; then more options, and all-run
  list$ written  al-free  ['] by-name is file  world{ full-view'
  0 writer-header !  ['] noop is in-writer  compare-free ks-close recheck-free
  refusals-free  arguments{ s" --seeds" arg+ s" tests/cli/elab-seeds" arg+ s" --all" arg+ list$ arg+ ;
create printed 100000 allot   variable printed#
: all-heard ( fd -- )   \ what comes until the end of the pipe, in printed
  printed# off begin dup printed printed# @ + 100000 printed# @ - rot fd-read dup 0> while
    printed# +! repeat drop fd-close ;
\ The command run in a copy of this process: its status; what it said in printed.
defer before-run   ' noop is before-run   \ what is done in the copy first
: run-in ( fd -- ) dup 1 fd-onto drop fd-close  before-run  elab-run stdout flush-file drop 100 - process-end ;
: ran$ ( -- n )
  stdout flush-file drop  pipe-open drop {: from to :}  process-fork ?dup 0= if from fd-close to run-in then
  to fd-close from all-heard process-ended status-code drop ;
: told? ( c-addr u -- flag ) printed printed# @ 2swap holds ;

\ ---- In this run: the good, the wrong, those that end the process, one that is not there.
T{ s\" # five\n\ngood.lean\r\nwrong.lean\nends.lean\ndies.lean\ngone.lean\n" listed{ s" --jobs" arg+ s" 2" arg+
   ran$ -> 5 }T
T{ s\" said by the file\n" told? s" good.lean: accepted: 3 declarations; refused: 0 (status 0)" told?
   s" wrong.lean: Lean reported errors; no declaration counts as accepted (status 1)" told? -> true true true }T
T{ s\" \ndeclarations checked as the file's code handed them over, not compared with a module file of Lean's: 5 files\n" told? -> true }T
T{ s" ends.lean: stopped: the file ended the process itself (status 2)" told?
   s" dies.lean: stopped: the process of this file was ended by signal 16 (status 5)" told?
   s" gone.lean: stopped: " told?  s" files: 5; with status 0: 1; each checked in this run" told?
   -> true true true true }T
\ A limit ends one file, and its record says so; as JSON, and shown in F.
: shown-good? ( -- flag )
  results$ slurp-file over >r s\" \"file\":\"good.lean\",\"declarations\":\"as the file's code handed them over\",\"status\":0," holds r> free throw ;
T{ s\" loops.lean\ngood.lean\n" listed{ s" --json" arg+ s" --results" arg+ results$ arg+
   s" --max-seconds" arg+ s" 3" arg+ s" --max-memory" arg+ s" 2000" arg+ ran$ -> 3 }T
T{ s\" handed them over\",\"status\":3," told?
   s\" \"format\":\"leanforth-elab-all\",\"version\":\"0.1\"" told?  s\" \"files\":2,\"status0\":1,\"status\":3}" told?
   shown-good?
   -> true true true true }T
\ F that is another file, or in no folder; a list that is not there or names nothing; an
\ option of one file; a copy asked for while something runs.
: refused-as ( c-addr u -- n flag ) 2>r ran$ 2r> told? ;
s" theorem" results$ written
T{ s" good.lean" listed{ s" --results" arg+ results$ arg+ s" --results: there is another file '" refused-as
   s" good.lean" listed{ s" --results" arg+ s" none/such" arg+ s" --results: cannot write '" refused-as
   -> 4 true 4 true }T
results$ delete-file throw
T{ s\" # nothing\n" listed{ s" no file is named in '" refused-as
   s" good.lean" listed{ list$ delete-file throw s" cannot read the list '" refused-as -> 4 true 4 true }T
T{ s" good.lean" listed{ s" --times" arg+ s" usage: elab" refused-as
   s" good.lean" listed{ s" --jobs" arg+ s" 0" arg+ s" usage: elab" refused-as
   s" good.lean" listed{ s" --jobs" arg+ s" x" arg+ s" usage: elab" refused-as -> 4 true 4 true 4 true }T
T{ s" good.lean" listed{ s" --seeds" arg+ s" /nonexistent" arg+ ran$ -> 4 }T

\ ---- A module of Lean's that a file imports, and the module file made of the file itself.
s" LEAN_PATH" s" tests/bridge/fixtures" 1 setenv drop
: importing ( -- ) plain-imports parsed-imports ! ;
T{ s\" good.lean\nPlainModule.lean" listed{ s" --compare-all" arg+ s" --json" arg+ importing ran$ -> 7 }T
T{ s\" \"file\":\"good.lean\",\"declarations\":\"as the file's code handed them over\"," told?
   s\" \"file\":\"PlainModule.lean\",\"declarations\":\"compared with Lean's module file\"," told? -> true true }T
T{ s\" ,\"status\":0," told?  s\" \"builtModule\":null" told?
   s\" Lean's module file\",\"status\":7," told?  s\" \"onlyInLean\":{\"constants\":1,\"first\":[\"A\"]}" told?
   -> true true true true }T
\ One that no file of the list imports is read for its own file.
T{ s" PlainModule.lean" listed{ s" --compare-all" arg+ ran$ -> 7 }T
parsed-imports off

\ A file that is not below this folder has no module's name.
T{ s" /good.lean" listed{ s" --compare-all" arg+ ran$ -> 0 }T
\ What the checking copy does wrong: it ends without its message; its text has no report.
: in-check? ( c-addr u -- flag ) named? el el-mark 2@ nip 0<> and ;
: misbehaves ( -- )
  s" quits.lean" in-check? if 3 process-end then
  s" mute.lean" in-check? if s" another mark" el el-mark 2! then ;
' misbehaves is header-read'
T{ s\" quits.lean\nmute.lean\ngood.lean" listed{ ran$ -> 5 }T
T{ s" quits.lean: stopped: the process of this file ended without its whole message (status 5)" told?
   s" mute.lean: stopped: the process of this file ended without its whole message (status 5)" told?
   s" good.lean: accepted: 3 declarations; refused: 0 (status 0)" told? -> true true true }T
\ A report over the library that does not accept the whole file is none: it is checked again,
\ and its line says why; so is one whose first check died. A good one is not.
T{ s\" good.lean\nwrong.lean\nquits.lean" listed{ s" --json" arg+ ran$ -> 5 }T
T{ s\" \"file\":\"good.lean\",\"declarations\":\"as the file's code handed them over\",\"status\":0," told?
   s\" \"checkedAgain\":\"over the constants checked before it: Lean reported errors; no declaration counts as accepted\",\"status\":1," told?
   s\" \"checkedAgain\":\"the process of this file ended without its whole message\",\"status\":5," told?
   s\" \"libraryConstants\":0,\"libraryNotTaken\":0,\"filesCheckedAgain\":2,\"libraryFault\":false,\"files\":3," told?
   -> true true true true }T
\ (Once is enough: the second check that dies is the file's own loss.)
\ The copy that reads the headers dies.
: dies-reading ( -- ) 3 process-end ;
' dies-reading is header-read'
T{ s" good.lean" listed{ s" the headers of the files could not be read" refused-as -> 5 true }T
' noop is header-read'
\ The seeds loaded, no file is needed open any more: here all from 3 on are closed then,
\ once (a copy asks for the path again, and has pipes of its own), but for Gforth's event
\ pipe, whose two numbers each copy gives to a new one.
: event-end? ( fd -- flag ) dup epiper @ fileno = swap epipew @ fileno = or ;
: files-gone ( -- ) first? if 20 3 do i event-end? 0= if i fd-close then loop then ;
' files-gone is path-read'
T{ s" good.lean" listed{ s" good.lean: accepted: 3 declarations; refused: 0 (status 0)" refused-as -> 0 true }T
' noop is path-read'
\ The results file is not open where a file's code runs; a session of the
\ kernel in which a check threw, open in the process of the run: no copy is made; the checking copy reads no file's text again, and no module that was
\ not read before any file's code.
' opens-noted is path-read'
T{ s" peeks.lean" listed{ s" --results" arg+ results$ arg+ ran$ -> 0 }T
: in-session ( -- ) first? if world{ full-view' good lf-env-spend then ;
' in-session is path-read'
T{ s" good.lean" listed{ s" a copy was asked for while something was being done" refused-as -> 5 true }T
' noop is path-read'
T{ s" once.lean" listed{ ran$ -> 0 }T
: imports-late ( -- ) s" late.lean" in-check? if plain-imports parsed-imports ! then ;
' imports-late is header-read'
s" LEAN_PATH" s" tests/bridge/fixtures" 1 setenv drop
T{ s" late.lean" listed{ s" late.lean: stopped: " refused-as nip -> true }T
' noop is header-read'
\ The system makes no process: asked for again, then said.
: limits-of ( limit -- soft hard ) 0 swap 0 scratch-new nr-prlimit call-4 drop scratch cell-pair@ swap ;
: no-processes ( -- ) 0 6 limits-of nip 6 process-limit! drop ;
' no-processes is before-run
T{ s" good.lean" listed{ s" the system refused to make a copy of the process" refused-as
   s" good.lean" listed{ s" --separate" arg+ s" LEANFORTH_LAUNCHER" s" x" 1 setenv drop
   s" the system refused to start a process" refused-as -> 3 true 3 true }T
' noop is before-run
\ Twelve files: Lean's code is compiled first.
: twelve ( -- c-addr u ) s" " msg-new 12 0 do s\" gone.lean\n" msg+ loop string-text ;
T{ twelve listed{ ran$ s" files: 12; with status 0: 0;" told? -> 4 true }T
\ A header whose imports are no list is passed over; a copy is made only at rest; a system
\ without copies.
create names /slab allot  names /slab erase
: planned-on ( -- )   \ a header whose imports are no objects
  s" a.lean" listed{ json-tools-made list$ al al-list 2! list-read  s" " mk-string 0 item it-text !
  1 1000 names slab-init drop  3 parsed-imports !  names 0 one-planned  parsed-imports off ;
T{ planned-on names slab-count -> 0 }T
\ (A session at rest may be copied: the library's; one in which a check threw may not.)
: spent! ( flag -- ) lf-env-worker lf-worker-spent ! ;
T{ ' good status-of ' ?at-rest catch  true spent! ' ?at-rest catch 0<>  false spent! -> 0 0 true }T
T{ al al-separate off no-copies al al-separate @ -> true }T

\ ---- With the file: a process each, by the double of bin/leanforth.
s" LEANFORTH_LAUNCHER" s" tests/cli/elab-all-launcher.sh" 1 setenv drop
: separate{ ( c-addr u -- ) listed{ s" --separate" arg+ s" --jobs" arg+ s" 2" arg+ ;
T{ s\" good.lean\nwrong.lean\nslow.lean\nother.lean" separate{ s" --strict-axioms" arg+ s" -Dx=1" arg+
   s" --max-seconds" arg+ s" 20" arg+ s" --max-memory" arg+ s" 2000" arg+ ran$ -> 5 }T
T{ s" good.lean: fine (status 0)" told?  s" wrong.lean: not fine (status 1)" told?
   s" slow.lean: stopped: the process of this file passed its limit of time (status 3)" told?
   s" other.lean: stopped: the process of this file ended without its whole report, with status " told?
   s" files: 4; with status 0: 1; each checked in a process of its own" told? -> true true true true true }T
\ A check of the library threw: what has no report yet is checked by processes of its own.
: throws-once ( -- ) first? if true spent! then ;
' throws-once is path-read'
T{ s\" good.lean\nwrong.lean\ngone.lean" listed{ s" --json" arg+ s" --jobs" arg+ s" 2" arg+ ran$ -> 4 }T
' noop is path-read'
T{ s\" \"way\":\"with-file\",\"file\":\"good.lean\",\"status\":0," told?
   s\" \"way\":\"with-file\",\"file\":\"wrong.lean\",\"status\":1," told?
   s\" \"way\":\"in-this-run\",\"file\":\"gone.lean\"" told?  s\" \"libraryFault\":true" told?
   -> true true true true }T
' throws-once is path-read'   once off
T{ s" good.lean" listed{ ran$  s" files: 1; with status 0: 1; each checked in this run" told?
   s" a check of the library ended in a fault: the files after it were checked each in a process of its own" told?
   -> 0 true true }T
' noop is path-read'
T{ s\" a\zb.lean" separate{ s" a zero byte in an argument" refused-as -> 4 true }T
T{ s" good.lean" separate{ s" --json" arg+ ran$ s\" \"way\":\"with-file\"" told? s\" \"declarations\"" told? -> 0 true false }T
s" LEANFORTH_LAUNCHER" unsetenv drop
T{ s" good.lean" separate{ s" LEANFORTH_LAUNCHER does not name bin/leanforth" refused-as -> 4 true }T
s" LEAN_PATH" unsetenv drop
list$ delete-file throw
