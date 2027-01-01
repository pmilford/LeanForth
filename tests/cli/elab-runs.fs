\ Whole runs of elab --all with the double of Lean's front end and three seeds without a
\ declaration: every file in two copies of this process, or by a double of bin/leanforth
\ (elab-all-launcher.sh). The real ones are tests/elab/elab_all.py's. Included in
\ elab.fs, before that loads seeds: a process loads them once, so each run is in a copy of
\ this one. Every copy ends by itself: none loops but one, which its limit ends.
[undefined] setenv [if] require unix/libc.fs [then]
mk-empty-array s" PlainModule" nm import-of array-push constant plain-imports
mk-empty-array s" KeptModule" nm import-of array-push constant kept-imports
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
\ The descriptors from 3 on that have a place in a file, so no pipe's (lseek).
: open# ( -- n ) 0 64 3 do i 0 1 8 call-3 0< 0= if 1+ then loop ;
variable once  once off
: first? ( -- flag ) once @ 0= once on ;
defer by-name'   ' noop is by-name'   \ a test's own
: by-name ( -- )  by-name'
  s" wrong.lean" named? if errors-only exit then
  s" errs.lean" named? if errors-only exit then
  s" ends.lean" named? if ends-itself exit then
  s" dies.lean" named? if signalled exit then
  s" loops.lean" named? if loops exit then
  s" bare.lean" named? if asks-fun exit then
  s" peeks.lean" named? if open# if ends-itself then then
  s" holds.lean" named? if hsh hsh-kept @ al al-file @ or if ends-itself then then
  ." said by the file" cr good ;
: begun{ ( -- )   \ a new run; then its options and its file
  al-free  ['] by-name is file  world{ full-view'  nothing-imported
  0 writer-header !  ['] noop is in-writer  compare-free ks-close recheck-free
  refusals-free  arguments{ s" --seeds" arg+ s" tests/cli/elab-seeds" arg+ ;
: listed{ ( c-addr u -- )   \ the list's text; then more options, and all-run
  list$ written  begun{ s" --all" arg+ list$ arg+ ;
create printed 100000 allot   variable printed#
: all-heard ( fd -- )   \ what comes until the end of the pipe, in printed
  printed# off begin dup printed printed# @ + 100000 printed# @ - rot fd-read dup 0> while
    printed# +! repeat drop fd-close ;
\ The command run in a copy of this process: its status; what it said in printed. (It
\ begins open to others, as from a shell: this process closed itself in an earlier run.)
defer before-run   ' noop is before-run   \ what is done in the copy first
: run-in ( fd -- )
  dup 1 fd-onto drop fd-close  true process-dumpable! drop  before-run  elab-run stdout flush-file drop 100 - process-end ;
: ran$ ( -- n )
  stdout flush-file drop  pipe-open drop {: from to :}  process-fork ?dup 0= if from fd-close to run-in then
  to fd-close from all-heard process-ended status-code drop ;
: told? ( c-addr u -- flag ) printed printed# @ 2swap holds ;
: begins? ( c-addr u -- flag ) printed printed# @ 2swap string-prefix? ;

\ What the caller had open is closed by the command's first word. (Here a pipe, in a copy,
\ which then finds nobody to write to.)
: writes-on? ( xt -- flag )   \ xt first
  stdout flush-file drop  process-fork ?dup 0= if
    pipe-open drop {: xt r w :}  xt execute  s" x" w fd-write-all 1 and process-end then
  nip process-ended status-code drop 0<> ;
T{ ' noop writes-on?  ' caller-shut writes-on? -> true false }T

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
\ An answer without binder names has its line here too, and leaves the status.
T{ s\" bare.lean\ngood.lean\n" listed{ ran$ -> 0 }T
T{ s\" ; refused: 0; Lean.Kernel.check: answered without binder names: its binders can have other names and kinds than Lean's (x, or an equal one's) (status 0)\n" told?
   s" good.lean: accepted: 3 declarations; refused: 0 (status 0)" told? -> true true }T
\ With -o FOLDER the first copy gets the name of the file's text. (The double of Lean's front
\ end reads no command: so no text comes of it, and the status is 2.)
s" elab-runs-texts" scratch-file 2constant texts$
:noname ( -- ) true el el-convert ! ; is before-run   \ (the command `convert`)
T{ s" good.lean" listed{ s" -o" arg+ texts$ arg+ ran$
   s" no LeanForth file was written: the file was not read to its end" told? -> 2 true }T
' noop is before-run
\ A limit ends one file, and its record says so; as JSON, and shown in F.
: shown-good? ( -- flag )
  results$ slurp-file over >r s\" \"file\":\"good.lean\",\"status\":0," holds r> free throw ;
T{ s\" loops.lean\ngood.lean\n" listed{ s" --json" arg+ s" --results" arg+ results$ arg+
   s" --max-seconds" arg+ s" 3" arg+ s" --max-memory" arg+ s" 2000" arg+ ran$ -> 3 }T
T{ s\" loops.lean\",\"status\":3," told?  s\" \n\n{\"format\":\"leanforth-elab-file\"," begins?
   s\" \"format\":\"leanforth-elab-all\",\"version\":\"0.1\"" told?  s\" \"files\":2,\"status0\":1,\"status\":3}" told?
   shown-good?
   -> true true true true true }T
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
\ A copy of the seeds with a malformed body that an initialiser needs: the seeds are at
\ fault (4), not LeanForth (5).
s" elab-runs-seeds" scratch-file 2constant bad-seeds$
: shell ( c-addr u -- ) system $? 0<> abort" shell" ;
: seeds-copied ( c-addr u -- )   \ the three seeds into that folder, a new one
  s" cp -r tests/cli/elab-seeds '" 2swap s+ s" '" s+ shell ;
: bad-init$ ( -- c-addr u ) pad 0 bad-seeds$ bytes-append s" /init.seed" bytes-append ;
bad-seeds$ seeds-copied
s\" lfseed 2 4.35.0 eb6cafb7290e8bd5f2937522d8d804f58f02bafc bad\nM Bad.A 0\nF Bad.c tobj 0\nV 1 tobj num 12a\nR 1\nend 1 1 0\n"
bad-init$ written
T{ s" good.lean" listed{ s" --seeds" arg+ bad-seeds$ arg+ ran$
   s" the initialisation of Bad.c failed" told? -> 4 true }T

\ ---- A module of Lean's that a file imports, and the module file made of the file itself.
s" LEAN_PATH" s" tests/bridge/fixtures" 1 setenv drop
: importing ( -- ) plain-imports parsed-imports ! ;
T{ s\" good.lean\nPlainModule.lean" listed{ s" --compare-all" arg+ s" --json" arg+ importing ran$ -> 7 }T
T{ s\" ],\"declarations\":\"as the file's code handed them over\"," told?
   s\" ],\"declarations\":\"compared with Lean's module file\"," told? -> true true }T
T{ s\" ,\"status\":0," told?  s\" \"builtModule\":null" told?
   s\" \"file\":\"PlainModule.lean\",\"status\":7," told?  s\" \"onlyInLean\":{\"constants\":1,\"first\":[\"A\"]}" told?
   -> true true true true }T
\ One that no file of the list imports is read for its own file.
parsed-imports off
T{ s" PlainModule.lean" listed{ s" --compare-all" arg+ ran$ -> 7 }T
\ What the library is planned from: the module that Lean built of a file, read for it, or
\ the very one that another file of the list imports.
: plan-told ( -- )
  [: drop md-names array-size ." planned from " .decimal ."  names; read: "
    mp-files# .decimal cr true ;]
  ['] library-plan replace-word ;
: planned? ( -- flag ) s\" planned from 1 names; read: 1\n" told? ;
' plan-told is before-run
T{ s" PlainModule.lean" listed{ ran$ planned? -> 0 true }T
T{ s\" good.lean\nPlainModule.lean" listed{ importing ran$ planned? -> 0 true }T
T{ s" good.lean" listed{ importing ran$ s" planned from" told? -> 0 false }T
' noop is before-run   parsed-imports off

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
T{ s\" \"file\":\"good.lean\",\"status\":0," told?
   s\" \"checkedAgain\":\"over the constants checked before it: Lean reported errors; no declaration counts as accepted\",\"status\":1," told?
   s\" \"checkedAgain\":\"the process of this file ended without its whole message\",\"status\":5," told?
   s\" \"libraryConstants\":0,\"libraryNotTaken\":0,\"filesCheckedAgain\":2,\"libraryFault\":false,\"files\":3," told?
   -> true true true true }T
\ (Once is enough: the second check that dies is the file's own loss.) A check over its
\ limit is not made again: it would only pass it again.
: check-loops ( -- ) s" long.lean" in-check? if loops then ;
' check-loops is header-read'
T{ s" long.lean" listed{ s" --json" arg+ s" --max-seconds" arg+ s" 3" arg+ ran$ -> 3 }T
T{ s\" \"checkedAgain\"" told?  s\" \"filesCheckedAgain\":0," told? -> false true }T
\ While the index of the modules is made, which takes seconds, what a copy prints is read:
\ one that prints more than a pipe holds does not lose its time to that. (Here 5 s, and
\ the file has 2.)
: talks ( -- ) s" talks.lean" named? if 900 0 do ." a line of a hundred characters, with a number after it"
  50 0 do ." ." loop loop then ;
: slow-index ( -- )
  [: 50 0 do 100 sleep-ms meanwhile loop ;] ['] mp-proofs-compared replace-word ;
' talks is by-name'   ' slow-index is before-run
T{ s" talks.lean" listed{ s" --max-seconds" arg+ s" 2" arg+ ran$  printed# @ 90000 > -> 0 true }T
' noop is by-name'   ' noop is before-run
\ A copy's record names none of the descriptors that were closed in it: the way to the
\ system's hash, and the file of --results. (Hashed after the seeds: their index closes it.)
: hashed-before ( -- ) first? if s" abc" pad system-sha256 0= throw then ;
' hashed-before is path-read'
T{ s" holds.lean" listed{ s" --results" arg+ results$ arg+ ran$ -> 0 }T
' noop is path-read'   once off
\ A file's time is that of both its copies: the one that runs its code works 0.2 s here,
\ the one that checks it hardly at all.
: works ( -- ) cpu-clock d>s 200000 + begin cpu-clock d>s over > until drop ;
: code-works ( -- ) s" works.lean" named? if works then ;
\ The number after a text in another, and in printed.
: number-in ( c-addr u c-addr2 u2 -- n )   \ after the first in the second
  2over search 0= throw  rot /string rot drop  0 0 2swap >number 2drop d>s ;
: told-number ( c-addr u -- n ) printed printed# @ number-in ;
' code-works is by-name'
T{ s" works.lean" listed{ s" --json" arg+ ran$  s\" \"cpuMs\":" told-number 199 > -> 0 true }T
' noop is by-name'
\ --free: with less memory left no copy is begun beside another; one alone always is.
: naps ( k slab -- ) 2drop 10000 ms ;
: nap-ended ( -- )
  al al-copies cs-copies slab-base copy-pid @ signal-kill 62 call-2 drop
  al al-copies copies-next copy-done ;
: rooms ( spare -- alone? beside? )
  al al-spare !  copy-room?  0 ['] naps al al-copies copy-start throw  copy-room?  nap-ended ;
: rooms-of ( spare -- alone? beside? )
  world{ al-free  2 7 al al-copies copies-init throw  rooms  al-free ;
T{ 1000000000 rooms-of 1 rooms-of 0 rooms-of -> true false true true true true }T
T{ s\" good.lean\nwrong.lean" listed{ s" --jobs" arg+ s" 2" arg+ s" --free" arg+ s" 1000000000" arg+ ran$
   s" good.lean: accepted: 3 declarations; refused: 0 (status 0)" told? -> 1 true }T
T{ s" good.lean" listed{ s" --free" arg+ s" 0" arg+ s" usage: elab" refused-as -> 4 true }T
\ The copy that reads the headers dies.
: dies-reading ( -- ) 3 process-end ;
' dies-reading is header-read'
T{ s" good.lean" listed{ s" the headers of the files could not be read" refused-as -> 5 true }T
' noop is header-read'
\ The seeds loaded, no file is needed open any more: here all from 3 on are closed then,
\ once (a copy asks for the path again, and has pipes of its own), but for Gforth's event
\ pipe, whose two numbers each copy gives to a new one, and the way to the process's score,
\ which each copy closes first (copies.fs).
: score-end? ( fd -- flag ) al al-copies cs-score @ dup if fileno = else nip then ;
: files-gone ( -- ) first? if 20 3 do i events-fd? i score-end? or 0= if i fd-close then loop then ;
' files-gone is path-read'
T{ s" good.lean" listed{ s" good.lean: accepted: 3 declarations; refused: 0 (status 0)" refused-as -> 0 true }T
' noop is path-read'
\ A file whose code asked for something that can differ from Lean: its line says why the status is 2,
\ by the first of several, and not by an answer that leaves the status.
: asks-kernel ( -- )
  s" asks.lean" named? if 1 io-refused-mask! then
  s" both.lean" named? if 3 io-refused-mask!  1 asked-check lshift 0 kernel-told! then
  s" errs.lean" named? if 1 io-refused-mask! then ;
' asks-kernel is by-name'
T{ s\" asks.lean\nboth.lean" listed{ ran$
   s" asks.lean: accepted: 3 declarations; refused: 0; not supported, or can differ from Lean: 1, the first: IO.Process.spawn: LeanForth refused it to the file's code, whose run may differ from Lean's (status 2)" told?
   s" both.lean: accepted: 3 declarations; refused: 0; not supported, or can differ from Lean: 2, the first: IO.Process.spawn: LeanForth refused it to the file's code, whose run may differ from Lean's; Lean.Kernel.check: answered without binder names" told?
   -> 2 true true }T
\ (With an error of Lean's too, which alone would give the status 1.)
T{ s" errs.lean" listed{ ran$
   s" errs.lean: Lean reported errors; no declaration counts as accepted; not supported, or can differ from Lean: 1, the first: IO.Process.spawn: LeanForth refused it to the file's code, whose run may differ from Lean's (status 2)" told?
   -> 2 true }T
' noop is by-name'
\ No file is open where a file's code runs, the results file or one that the run was started
\ with; a session of the
\ kernel in which a check threw, open in the process of the run: no copy is made; the checking copy reads no file's text again, and no module that was
\ not read before any file's code.
list$ r/o open-file throw constant handed-over
T{ open# 0> -> true }T
T{ s" peeks.lean" listed{ s" --results" arg+ results$ arg+ ran$ -> 0 }T
handed-over close-file throw
: in-session ( -- ) first? if world{ full-view' good lf-env-spend then ;
' in-session is path-read'
T{ s" good.lean" listed{ s" a copy was asked for while something was being done" refused-as -> 5 true }T
' noop is path-read'
T{ s" once.lean" listed{ ran$ -> 0 }T
\ The library's session, open and at rest, is closed in the copy that runs a file's code, and
\ in the one that checks a file again, but not in the first check, which here ends then.
\ (The session has the double's p and q already: so 2, and 5 had the second check ended too.
\ The second still has it when it asks whether its imports prove one theorem twice, which
\ reads their headers for the first time.)
: session-open ( -- ) first? if world{ full-view' good then ;
variable headers-read
: may-be-open? ( -- flag ) 0 item it-again @ 0<> headers-read @ 1 = and ;
: ends-open ( -- )
  s" keeps.lean" in-check? if
    1 headers-read +!  kss-open? may-be-open? 0= and if 3 process-end then then ;
: code-closed ( -- ) s" code.lean" named? kss-open? and if ends-itself then ;
' session-open is path-read'   ' ends-open is header-read'   ' code-closed is by-name'
T{ s" keeps.lean" listed{ s" --json" arg+ ran$ -> 2 }T
T{ s\" \"checkedAgain\":\"the process of this file ended without its whole message\",\"status\":2," told? -> true }T
T{ s" code.lean" listed{ ran$ s" ended the process itself" told? -> 2 false }T
' noop is path-read'   ' noop is header-read'   ' noop is by-name'
\ In the middle of a step of the kernel no copy is made.
variable at-rest   \ what ?at-rest threw there
: rest-asked ( -- outcome ) ['] ?at-rest catch at-rest !  outcome-invalid ;
: asked-within ( -- )   \ while a step's lines are written
  world{ full-view' good  0 [: drop false ;] 0 ks-over!
  s" m" type0 prop 1 def ci 1 exprs default-fuel 0 ['] rest-asked 1 ks-run-lines drop
  0 0 0 ks-over! ;
T{ at-rest off  asked-within  at-rest @ 0<>  ks-close ' ?at-rest catch -> true 0 }T
: imports-late ( -- ) s" late.lean" in-check? if plain-imports parsed-imports ! then ;
' imports-late is header-read'
s" LEAN_PATH" s" tests/bridge/fixtures" 1 setenv drop
T{ s" late.lean" listed{ s" late.lean: stopped: " refused-as nip -> true }T
' noop is header-read'
\ The system makes no process: asked for again, then said.
: limits-of ( limit -- soft hard ) 0 swap 0 scratch-new nr-prlimit call-4 drop scratch cell-pair@ swap ;
: free-unknown ( -- flag )   \ --free where the system does not tell what it has left
  limit-files limits-of {: soft hard :}  0 hard limit-files process-limit! drop
  1000000000 al al-spare !  memory-free?  soft hard limit-files process-limit! drop ;
T{ al-free free-unknown memory-free? -> true false }T   al-free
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
   s" the check of the library ended in a fault: the files after it were checked each in a process of its own" told?
   -> 0 true true }T
' noop is path-read'
\ Memory that runs out while the library plans, outside any check of the kernel: the same,
\ and every file has its line in F.
: no-memory ( md -- flag ) drop out-of-memory false ;
: plan-fails ( -- ) ['] no-memory ['] view-made replace-word ;
: results-lines ( -- n )
  results$ slurp-file over >r 0 -rot [: ( n c-addr u -- n' ) 2drop 1+ ;] lines-each r> free throw ;
s" LEAN_PATH" s" tests/bridge/fixtures" 1 setenv drop   ' plan-fails is before-run
T{ s\" good.lean\nPlainModule.lean\nwrong.lean" listed{ s" --json" arg+ s" --results" arg+ results$ arg+
   importing ran$ -> 5 }T
T{ s\" \"way\":\"with-file\",\"file\":\"wrong.lean\",\"status\":1," told?
   s\" \"file\":\"PlainModule.lean\"" told?  s\" \"libraryFault\":true" told?  results-lines
   -> true true true 3 }T
\ Ctrl-C ends the run, with a status that is not 0 and no file checked in another way: sent
\ to the process of the run while the library plans, and between two files.
: signalled-self ( -- ) 0 39 call-1 2 62 call-2 drop ;
: stopped-there ( -- ) signalled-self loops ;
: in-plan ( md -- flag ) drop stopped-there false ;
: plan-stopped ( -- ) ['] in-plan ['] view-made replace-word ;
: no-report? ( -- flag ) s" with-file" told? s\" \"status0\"" told? or 0= ;
' plan-stopped is before-run
T{ s\" PlainModule.lean\ngood.lean" listed{ s" --json" arg+ importing ran$  no-report? -> 5 true }T
variable served
: second-served ( -- ) 1 served +!  served @ 2 = if stopped-there then ;
: between-stopped ( -- ) served off  ['] second-served ['] copies-served replace-word ;
' between-stopped is before-run   parsed-imports off
T{ s\" good.lean\ngood.lean\ngood.lean" listed{ s" --json" arg+ ran$  no-report? -> 5 true }T
\ A file that reaches two proofs of one theorem over other axioms is not answered by its
\ check here, but by a process of its own; the library is not at fault.
\ (Seen in the index of the run alone: a copy that lets it go knows nothing of it.)
: two-proofs-seen ( -- ) [: mp-many? ;] ['] mp-two-proofs? replace-word ;
\ Where that cannot be found out, as when a module can be in no view, it is not answered
\ here either, nor by a file checked again from nothing: that says so of itself. (A final
\ run asks the index that it goes on with, once: a fault in that is one of the run.)
variable asked#
: question-stops ( -- flag ) 1 asked# +!  asked# @ 1 = if -9 throw then false ;
: question-refused ( -- ) ['] question-stops ['] mp-two-proofs? replace-word ;
' question-refused is before-run
T{ s" good.lean" begun{ s" --final" arg+ arg+ ran$ -> 5 }T
T{ s\" \nerror: internal fault; nothing of the file counts\n" told?
   s" accepted" told? -> true false }T
\ (The first check of a list ends here, so that the file is checked again; then its own
\ process is asked, which the double of it here does not know: 5.)
: first-ends ( -- ) s" keeps.lean" in-check? if 0 item it-again @ 0= if 3 process-end then then ;
' first-ends is header-read'
T{ s" keeps.lean" listed{ s" --json" arg+ ran$ -> 5 }T
T{ s\" \"way\":\"with-file\",\"file\":\"keeps.lean\",\"checkedAgain\":\"whether two of its modules prove one theorem over different axioms is not known\"" told? -> true }T
' noop is header-read'
' two-proofs-seen is before-run
T{ s" good.lean" listed{ s" --json" arg+ ran$ -> 0 }T
T{ s\" \"way\":\"with-file\",\"file\":\"good.lean\",\"checkedAgain\":\"two modules that it imports prove one theorem over different axioms\",\"status\":0," told?
   s\" \"filesCheckedAgain\":1,\"libraryFault\":false" told? -> true true }T
\ ---- The final run of one file (cli/final-run.fs): two copies again, no library.
: final{ ( c-addr u -- ) begun{ s" --final" arg+ arg+ ;
\ Two proofs over different axioms: no other process is asked, the file is refused.
T{ s" good.lean" final{ ran$ -> 2 }T
T{ s\" ----\nFINAL RUN" told?  s\" \nerror: two modules that it imports prove one theorem over different axioms\n" told?
   s" accepted" told? -> true true false }T
' noop is before-run
T{ s" good.lean" final{ ran$ -> 0 }T
T{ s\" said by the file\n\n---- LeanForth's report ----\nFINAL RUN (--final): " told?
   s\" \naccepted: 3 declarations; refused: 0\n" told?  s" reached and checked in this run" told?
   s\" \nrested on " told?  s" the library" told? -> true true true true false }T
T{ s" good.lean" final{ s" --json" arg+ ran$ -> 0 }T
T{ s\" \"final\":true," told?  s\" \"accepted\":3," told?  s\" \"listSha256\":\"" told?  s" FINAL" told?
   -> true true true false }T
\ Files that are wrong, end their process, die, are not there; a checking copy that ends
\ early or whose text has no report: once each, never by another process.
T{ s" wrong.lean" final{ ran$  s" not accepted: Lean reported errors" told? -> 1 true }T
T{ s" ends.lean" final{ ran$  s" error: the file ended the process itself" told? -> 2 true }T
T{ s" dies.lean" final{ ran$  s" ended by signal 16" told?  s" there is no list" told? -> 5 true true }T
T{ s" gone.lean" final{ ran$  s\" \nerror: " told?  s" accepted" told? -> 4 true false }T
' misbehaves is header-read'
T{ s" quits.lean" final{ ran$  s" ended without its whole message" told? -> 5 true }T
T{ s" mute.lean" final{ s" --json" arg+ ran$  s\" \"stopped\":\"the process of this file ended without" told?
   -> 5 true }T
' noop is header-read'
\ With --compare, whose module file is named without its folder; and with a list written.
T{ s" PlainModule.lean" final{ s" --compare" arg+ s" tests/bridge/fixtures/PlainModule.olean" arg+ ran$
   s" compared with PlainModule.olean" told? -> 7 true }T
T{ s" good.lean" final{ s" --rested-on" arg+ list$ arg+ s" there is another file '" refused-as -> 4 true }T
list$ delete-file throw
T{ s" good.lean" final{ s" --rested-on" arg+ list$ arg+ ran$
   list$ slurp-file s" init.seed" holds  list$ slurp-file s" src/kernel/whnf.fs" holds -> 0 true true }T
\ LeanForth's own source is hashed before the file's code runs, and what is opened then is
\ handed over: here three files, one of them twice and one that is not there.
: opens-files ( -- )
  s" good.lean" named? el el-mark 2@ nip 0= and 0= if exit then
  rs rs-hashes slab-data s" src/kernel/whnf.fs" holds 0= if 3 process-end then
  s" Makefile" bytes-wanted s" no/such" bytes-wanted s" AGENTS.md" bytes-wanted s" Makefile" bytes-wanted ;
' opens-files is by-name'
T{ s" good.lean" final{ s" --rested-on" arg+ list$ arg+ ran$
   s"  files, and 2 more that were opened while the file's code ran; SHA-256" told? -> 0 true }T
T{ list$ slurp-file s\"   Makefile\n# not read after the run: no/such\n" holds
   list$ slurp-file s\"   AGENTS.md\n" holds  list$ slurp-file s\"   good.lean\n" holds -> true true true }T
T{ s" good.lean" final{ s" --json" arg+ ran$  s\" \"filesOpened\":2," told? -> 0 true }T
\ These are read while the check runs: they are in the list, once, when its report comes.
: tells-whole ( -- )
  [: rested-whole? if ." files in the list before the report: " rested-opened# .decimal cr then ;]
  ['] ?rows-saved replace-word ;
' tells-whole is before-run
T{ s" good.lean" final{ s" --rested-on" arg+ list$ arg+ ran$
   s\" said by the file\n\n---- " told?  s\" files in the list before the report: 2\n" told? -> 0 true true }T
T{ list$ slurp-file s" # opened while" search nip nip  list$ slurp-file s" # opened while" search drop
   1 /string s" # opened while" holds -> true false }T
' noop is before-run
' noop is by-name'
\ (A run that stops early leaves no list of an earlier one.)
T{ s" ends.lean" final{ s" --rested-on" arg+ list$ arg+ ran$  list$ slurp-file nip -> 2 0 }T
\ (Its options, and what belongs to a list.)
T{ s" good.lean" final{ s" --jobs" arg+ s" 2" arg+ ran$ -> 0 }T
T{ s" good.lean" final{ s" --trust-imports" arg+ s" nothing on trust" refused-as
   s" good.lean" final{ s" --free" arg+ s" 2" arg+ s" usage: elab" refused-as
   s" good.lean" begun{ s" --rested-on" arg+ list$ arg+ arg+ s" usage: elab" refused-as
   -> 4 true 4 true 4 true }T
results$ delete-file throw
\ ---- Proofs kept between runs (cli/elab-kept.fs, cli/kept-run.fs): the file's t is the
\ theorem kept of KeptModule, whose proof the first run checks and the second believes.
s" elab-runs-kept" scratch-file 2constant store$
: PP ( -- e ) prop 0 bv 1 bv all all ;
: kept-consts ( -- a )   \ in the module file, whose bytes lie where this run has them
  s" tests/bridge/fixtures/KeptModule.olean" mk-string mk-empty-array compacted-region-read
  0 ctor-get 0 ctor-get md-constants ;
: kept-part ( -- md ) no-imports counted kept-consts counted 1 md-of ;
: over-kept ( -- )   \ the imports of the file: that module
  world{ full-view'  s" KeptModule" nm kept-part kept-part module+ ;
: with-t ( proof -- )   \ the file: t : PP := proof, over that module
  over-kept  >r s" t" PP r> thm add  1 ends-with ;
: uses-kept ( -- ) s" kept" cst with-t ;
\ t := (fun x : Box.rec (fun _ => Prop) (fun _ => PP) box => x) kept: its type is PP only by
\ the proof of `box`, which the kernel needs.
: by-box ( -- e )
  s" Box.rec" dotted zero succ 0 box list-cons expr-mk-const
  s" Box" cst prop lam app  PP PP lam app  s" box" cst app ;
: uses-box ( -- ) by-box 0 bv lam s" kept" cst app with-t ;
\ (A run without a switch is tried as both, whichever is the default.)
: by-default! ( xt -- ) ['] kept-unasked? replace-word ;
:noname ( -- flag ) true ; by-default!
: quietly{ ( c-addr u -- )   \ without a switch (begun{ has put --no-kept there)
  begun{ false el el-no-kept !  arg+  kept-imports parsed-imports ! ;
: kept{ ( c-addr u -- ) begun{ false el el-no-kept !  s" --kept" arg+ arg+  kept-imports parsed-imports ! ;
\ A run of the file that uses the theorem: its status.
: using$ ( -- n ) ['] uses-kept is file ran$ ;
: t{ ( -- ) s" t.lean" kept{ ;
\ (LeanForth's source counts as unchanged, also in a tree that was made a moment ago.)
: settled ( -- ) [: if drop then false ;] ['] source-unsure? replace-word ;
: checked-now? ( -- flag )
  s\" \nt: accepted; axioms: none; uses 1 imported constants, all checked in this run\n" told? ;
: believed? ( -- flag ) s"  0 checked in this run, 1 proofs kept from earlier checks" told? ;
: written? ( -- flag )
  s" the checked proofs are kept for the next run in " told?  store$ told? and ;
\ Such a run of status 0 checks the proof itself, and says why it keeps nothing.
: nothing-kept ( c-addr u -- f1 f2 f3 )
  2>r t{ using$ 0= checked-now? and  s" no checked proof is kept: " told? 2r> told? and
  written? ;
s" LEANFORTH_KEPT" store$ 1 setenv drop
' settled is before-run
\ With a copy that checks the import beside the process that gives the verdict.
T{ s" t.lean" final{ s" --jobs" arg+ s" 2" arg+ using$ checked-now? -> 0 true }T
\ A file that needs no proof of an import leaves no proof for the next run.
: no-proof-kept? ( -- flag )
  s\" \nno checked proof is kept: no proof of an imported theorem was checked\n" told? ;
T{ s" good.lean" kept{ ran$ no-proof-kept?  written? -> 0 true false }T
T{ s" good.lean" kept{ s" --json" arg+ ran$
   s\" \"notKept\":" told? s\" \"notKept\":\"no proof of an imported theorem was checked\"}" told? = -> 0 true }T
T{ t{ using$  checked-now?  believed?  written? -> 0 true false true }T
T{ t{ using$  checked-now?  believed?  written? -> 0 false true true }T
T{ s\" \ndevelopment run: 1 kept proofs were believed. For the final check: elab --final" told? -> true }T
T{ t{ s" --json" arg+ using$  s\" \"final\":false," told?  s\" \"importedKept\":1}" told?
   s\" {\"format\":\"leanforth-elab-kept\",\"version\":\"0.1\",\"file\":\"" told?  s" notKept" told?
   -> 0 true true true false }T
\ Proofs kept with one set of own seeds are not believed with another, nor with the known ones: the report's word
\ for both sets is the same, and only the bytes of the last seed differ, by a name that nothing reads.
: own-set ( c-addr u -- )   \ made in that folder, and named as it is
  2dup seeds-copied
  s" sed -i '1s|[^ ]*$|" 2over s+ s" |' '" s+ 2swap s+ s" /lean.seed'" s+ shell ;
s" elab-runs-own-1" scratch-file 2constant own-1$   own-1$ own-set
s" elab-runs-own-2" scratch-file 2constant own-2$   own-2$ own-set
: own-seeds, ( c-addr u -- ) s" --own-seeds" arg+ arg+ ;
: own-using$ ( c-addr u -- n f1 f2 )   \ its status; were the proofs checked now, or believed?
  2>r t{ 2r> own-seeds, using$  s\" ; uses 1 imported constants, all checked in this run\n" told?  believed? ;
T{ own-1$ own-using$  own-1$ own-using$  own-2$ own-using$ -> 0 true false 0 false true 0 true false }T
T{ t{ using$ checked-now? believed? -> 0 true false }T
\ A proof that the kernel needs is asked for by the check that had only its statement, which
\ is made again with it and the one that it rests on: the same verdict as of a final run, and the report says so.
: box$ ( -- n ) ['] uses-box is file ran$ ;
: t-accepted? ( -- flag ) s\" \nt: accepted; axioms: none; uses " told? ;
T{ s" t.lean" final{ kept-imports parsed-imports !  box$ t-accepted?
   t{ box$ t-accepted?  s" that the kernel asked for" told? -> 0 true 0 true false }T
T{ t{ box$  t-accepted?  s\" \nkept proofs that the kernel asked for, checked again: 2\n" told? -> 0 true true }T
\ ---- The file's code begins when all is read, beside the making of the index; the run
\ waits here until that code has done its work, or says that none ran. What it writes in
\ the store's place is not believed, and what it removes there still is (ADR 0029 K8).
s" elab-runs-done" scratch-file 2constant done$
: done? ( -- flag ) done$ file-status nip 0= ;
: indexed ( -- ) mp-closure mp-index-all mp-proofs-compared ;
: none-ran ( -- ) ." no code ran" cr stdout flush-file drop 9 process-end ;
: once-done ( -- )
  1000 0 do done? if unloop exit then 0 0 10 polls-wait drop loop none-ran ;
: waits ( -- ) settled [: once-done indexed ;] ['] modules-indexed replace-word ;
store$ slurp-file 2constant whole-store
: mark-done ( -- ) s" x" done$ written ;
: forges ( -- ) whole-store store$ written mark-done uses-kept ;
: removes ( -- ) store$ delete-file throw mark-done uses-kept ;
: with-code$ ( xt -- n ) done$ delete-file drop  is file  ran$ ;
' waits is before-run
T{ t{ ' removes with-code$  believed? -> 0 true }T
store$ delete-file drop
T{ t{ ' forges with-code$  checked-now?  believed? -> 0 true false }T
\ (That store is one that would have been believed.)
store$ delete-file throw  whole-store store$ written
T{ t{ using$ believed? -> 0 true }T
T{ s" t.lean" final{ kept-imports parsed-imports !  ' removes with-code$ checked-now? -> 0 true }T
whole-store store$ written
\ Nor does a file's code run while the modules that Lean built are read.
: runs-early? ( -- flag ) ['] on-its-way? items-with 0<> ;
: early-told ( -- ) settled [: drop runs-early? if none-ran then ;] ['] built-kept replace-word ;
' early-told is before-run
T{ t{ using$ -> 0 }T
\ A run that ends while the file's code runs takes that with it.
: number-told ( -- ) 0 39 call-1 u>decimal done$ written loops ;
: breaks ( -- ) settled [: once-done -1 throw ;] ['] modules-indexed replace-word ;
: there? ( -- flag )   \ (it is no child of this process, so the system lets it go)
  s" /proc/" done$ slurp-file s+ s" /stat" s+ file-status nip 0= ;
: gone-soon? ( -- flag )
  500 0 do there? 0= if true unloop exit then 0 0 10 polls-wait drop loop false ;
' breaks is before-run
T{ t{ ' number-told with-code$ 0<>  s" accepted" told?  gone-soon? -> true false true }T
' settled is before-run   done$ delete-file drop
\ Not all that it asked for known: every proof is checked again.
: none-told ( -- ) settled [: false ;] ['] asked-all? replace-word ;
' none-told is before-run
T{ t{ box$  t-accepted?  s\" \nkept proofs not used: the statements alone did not do\n" told? -> 0 true true }T
' settled is before-run
\ A final run beside it believes none of them.
T{ s" t.lean" final{ kept-imports parsed-imports !  using$  checked-now?  s"  kept" told?
   -> 0 true false }T
\ A damaged file is not used, and a whole one is written. Something else in its place
\ stays, and the run ends before a check.
: cut-off ( -- ) store$ slurp-file 2 / store$ written ;
cut-off
T{ t{ using$  checked-now?  believed?  written? -> 0 true false true }T
T{ t{ using$  believed? -> 0 true }T
s" not a store" store$ written
: place-told? ( -- flag )
  s" --kept: there is another file '" msg-new store$ msg+ s" '" msg+ string-text told? ;
T{ t{ using$  place-told?  s" accepted" told?
   store$ slurp-file s" not a store" compare -> 4 true false 0 }T
\ Nobody asked for the store in a run without a switch: it goes on without one.
: no-place ( c-addr u -- c-addr' u' ) s\" : there is another file '" s+ store$ s+ s\" '\n" s+ ;
T{ s" t.lean" quietly{ using$  checked-now?  s" no checked proof is kept" no-place told?
   s" kept proofs not used" no-place told?  s" --kept" told?
   store$ slurp-file s" not a store" compare -> 0 true true true false 0 }T
\ With the other default it asks for no store.
:noname ( -- flag ) false ; by-default!
T{ s" t.lean" quietly{ using$  s\" \nt: accepted; axioms: none" told?  s"  kept" told?
   store$ slurp-file s" not a store" compare -> 0 true false 0 }T
:noname ( -- flag ) true ; by-default!
store$ delete-file throw
T{ t{ using$  checked-now? -> 0 true }T
\ What throws while the file is read or written, after the report: the verdicts stand, once.
: 1-report? ( -- flag )
  s\" \"leanforth-elab-report\"" printed printed# @ 2over search if
    2 pick /string 2swap search nip nip 0= else 2drop 2drop false then ;
: no-reading ( -- ) settled [: -59 throw ;] ['] file-held replace-word ;
' no-reading is before-run
T{ t{ using$  s\" \nkept proofs not used: its file could not be read\n" told?
   s\" \nno checked proof is kept: its file could not be written\n" told? -> 0 true true }T
T{ t{ s" --json" arg+ using$  1-report?  s" internal fault" told? -> 0 true false }T
' settled is before-run
\ A checking copy that dies is made again without any kept proof.
: first-dies ( -- ) s" t.lean" in-check? if 0 item it-again @ 0= if 3 process-end then then ;
' first-dies is header-read'
T{ t{ using$  checked-now?  believed? -> 0 true false }T
' noop is header-read'
\ A file whose run ends early.
T{ s" ends.lean" kept{ ran$  s" error: the file ended the process itself" told? -> 2 true }T
\ Where the file lies when none is named; and a system without such a folder.
s" LEANFORTH_KEPT" unsetenv drop
: saved-env ( c-addr u -- c-addr' u' ) getenv save-mem ;
s" XDG_CACHE_HOME" saved-env 2constant cache$   s" HOME" saved-env 2constant home$
: set-back ( c-addr u name-addr name-u -- )
  2over nip if 2swap 1 setenv else 2nip unsetenv then drop ;
s" XDG_CACHE_HOME" s" /dev/null/a" 1 setenv drop
T{ t{ s" --json" arg+ using$  s\" \"file\":\"/dev/null/a/leanforth/kept-" told?
   s\" .bin\",\"notKept\":\"" told? -> 0 true true }T
s" XDG_CACHE_HOME" unsetenv drop   s" HOME" s" /dev/null/b" 1 setenv drop
T{ t{ s" --json" arg+ using$  s\" \"file\":\"/dev/null/b/.cache/leanforth/kept-" told? -> 0 true }T
s" HOME" unsetenv drop
T{ s" there is no HOME folder to keep them in" nothing-kept -> true true false }T
cache$ s" XDG_CACHE_HOME" set-back   home$ s" HOME" set-back
s" LEANFORTH_KEPT" store$ 1 setenv drop
\ Nothing is read or written when it is not known whose rows they are: LeanForth's source
\ was changed, or cannot be read, a module file was changed, there is no memory.
: changed-own ( -- ) [: if drop then true ;] ['] source-unsure? replace-word ;
: unread-own ( -- ) settled [: false ;] ['] own-made replace-word ;
: moved-module ( -- ) settled [: drop false ;] ['] sums-end replace-word ;
: no-room ( -- ) settled [: drop outcome-exhausted ;] ['] sums-begin replace-word ;
' changed-own is before-run
T{ s" LeanForth's own source was changed while" nothing-kept -> true true false }T
' unread-own is before-run
T{ s" LeanForth's own files cannot all be read" nothing-kept -> true true false }T
' moved-module is before-run
T{ s" a module file was refused, or changed while it was read" nothing-kept -> true true false }T
\ The same when that is seen only by the keys: what was read of the store is let go before
\ a check begins.
: store-held? ( -- flag ) false [: slab-live? or ;] parts-each ;
: held-dies ( -- ) s" t.lean" in-check? store-held? and if signalled then ;
: refused-keys ( -- ) settled [: drop false ;] ['] kept-keys replace-word ;
' refused-keys is before-run   ' held-dies is header-read'
T{ s" a module file was refused, or changed while it was read" nothing-kept -> true true false }T
' noop is header-read'
' no-room is before-run
T{ s" no memory" nothing-kept -> true true false }T
\ A check whose message about its proofs is damaged is made again, by itself, and then the
\ file has no answer. One whose rows cannot be made keeps nothing.
: garbled ( -- ) settled [: drop ;] ['] rows-told replace-word ;
' garbled is before-run
T{ t{ using$ 0<>  s" accepted" told? -> true false }T
: no-rows ( -- ) settled [: -1 throw ;] ['] rows-checked replace-word ;
' no-rows is before-run   store$ delete-file throw
T{ t{ using$ checked-now? no-proof-kept? written? -> 0 true true false }T
\ A proof believed of which no row is found when the report is made: its axioms are not known,
\ so there is no verdict, and never "no axioms". (Found by its slot it cannot happen.)
: no-row ( -- ) settled [: drop 0 ;] ['] slot-row replace-word ;
' settled is before-run   store$ delete-file drop
T{ t{ using$ t{ using$ believed? -> 0 0 true }T
' no-row is before-run
T{ t{ using$  s" internal fault: a proof was believed that no earlier check is known of" told?
   s" accepted" told? -> 5 true false }T
\ A list (--all --kept): the proof that the check of the first file made is believed for the
\ second, and in the next run for both. (The double has no Eq, so the run has no library;
\ tests/elab/elab_kept.py has.)
: kept-list{ ( c-addr u -- ) listed{ false el el-no-kept !  s" --kept" arg+  kept-imports parsed-imports ! ;
: two{ ( -- ) s\" t.lean\nu.lean\n" kept-list{ ;
: over-kept? ( c-addr u -- flag )   \ how many files, as told
  s\" \ndevelopment run: proofs checked before were believed for " told? >r told? r> and ;
: none-over? ( -- flag ) s" development run" told? 0= ;
: 1-over? ( -- flag ) s"  for 1 files. For the final check: elab --final --all LIST" over-kept? ;
: 2-over? ( -- flag ) s"  for 2 files. For the final check: elab --final --all LIST" over-kept? ;
: stored? ( -- flag ) store$ file-status nip 0= ;
' settled is before-run   store$ delete-file drop
T{ two{ using$  s" files: 2; with status 0: 2; each checked in this run" told?  1-over? written?
   -> 0 true true true }T
T{ two{ using$  2-over? written? -> 0 true true }T
T{ two{ s" --json" arg+ using$  s\" \"filesOverKept\":2," told?  s\" \"importedKept\":1}" told?
   s\" \n{\"format\":\"leanforth-elab-kept\"," told? -> 0 true true true }T
\ (Files whose checks need a proof itself are checked again with it.)
T{ two{ box$  s" files: 2; with status 0: 2;" told? -> 0 true }T
T{ two{ s" --separate" arg+ s" --kept is not given with --separate" refused-as -> 4 true }T
\ What the library believed is told of apart.
: one-stated ( -- )
  settled [: 1 ;] ['] library-stated# replace-word  [: 3 ;] ['] library-taken# replace-word ;
' one-stated is before-run
T{ two{ using$
   s\" \ntheorems whose statement was checked once for all files, and the proof before that: 1\n" told?
   s\" \nimported constants checked once for all files: 2;" told?
   two{ s" --json" arg+ using$  s\" \"libraryConstants\":2," told?  s\" \"libraryKept\":1," told?
   -> 0 true true 0 true true }T
\ Nothing can be kept: the same verdicts, and the reason once, at the end.
' changed-own is before-run
T{ two{ using$  none-over? written?  s\" \nno checked proof is kept: LeanForth's own source was changed" told?
   -> 0 true false true }T
\ A list that is stopped keeps what was written by then: when it is time, the rows go out
\ after a file. (Here the user stops it when all are done and nothing is told.)
: stopped-late ( -- ) settled  ['] stopped-there ['] all-told replace-word ;
: always-due ( -- ) stopped-late [: true ;] ['] saving-due? replace-word ;
store$ delete-file throw   ' stopped-late is before-run
T{ two{ using$ stored? -> 5 false }T
' always-due is before-run
T{ two{ using$ stored? -> 5 true }T
' settled is before-run
T{ two{ using$ 2-over? -> 0 true }T
: in-first? ( -- flag ) s" t.lean" named? el el-mark 2@ nip 0= and ;
\ The file's code cannot remove the store, or write it, through the runtime's words: the
\ report says that it tried, and the status is 2. So in a run that uses no store.
: clears ( -- ) in-first? if store$ mk-string dup io-remove-file dec dec then uses-kept ;
: clears-told? ( -- flag )
  s\" \na change to the kept proofs: refused: no code of a file may write" told? ;
T{ two{ ' clears is file ran$  written?
   s" not supported, or can differ from Lean: 1, the first: a change to the kept proofs: no code of a file may" told?
   -> 2 true true }T
: plainly{ ( -- ) s" t.lean" begun{ arg+  kept-imports parsed-imports !  ['] clears is file ;
T{ plainly{ ran$  clears-told?  store$ file-opens? -> 2 true true }T
T{ s" t.lean" final{ kept-imports parsed-imports !  ' clears is file ran$  clears-told?  store$ file-opens?
   -> 2 true true }T
T{ plainly{ s" --json" arg+ ran$
   s\" {\"operation\":\"a change to the kept proofs\",\"verdict\":\"refused\",\"reason\":\"no code of a file may" told?
   -> 2 true }T
\ What a file's code writes into the store while the list runs is believed by no file of
\ it: a damaged store is made anew at the end, something else stays there.
: spoils ( -- ) in-first? if cut-off then uses-kept ;
: puts-other ( -- ) in-first? if s" gone" store$ written then uses-kept ;
T{ two{ ' spoils is file ran$  2-over? written? -> 0 true true }T
T{ two{ using$  2-over? -> 0 true }T
T{ two{ ' puts-other is file ran$  2-over? written?
   s\" \nno checked proof is kept: there is another file in its place\n" told? -> 0 true false true }T
T{ two{ s" --kept: there is another file '" refused-as -> 4 true }T
store$ delete-file throw   two{ using$ drop
T{ two{ using$  2-over? -> 0 true }T
\ A check of the library that ended in a fault leaves the file without an answer: the
\ command itself gives it, with --no-kept, and its report and status are the run's. A system
\ that makes no copies has no such run.
\ (Nor is a copy that ends early heard while the library is planned: on a busy machine the
\ file had its answer from that, 2026-12-30.)
: none-copied ( -- )
  settled  [: ;] ['] all-copied replace-word  [: drop 0 ;] ['] copies-now replace-word ;
' none-copied is before-run
T{ t{ using$  s\" plain run: --seeds tests/cli/elab-seeds t.lean\n" told?
   s" accepted" told? -> 3 true false }T
\ The report has a line on it, after the other run's.
T{ s\" t.lean\nchecked twice, and the file's code ran twice: the check of the imports ended in a fault; the report above is of the second run" told? -> true }T
T{ s" t.lean" quietly{ s" --json" arg+ using$
   s\" \"checkedAgain\":\"the check of the imports ended in a fault\"}\n" told? -> 3 true }T
T{ t{ s" --json" arg+ s" -D" arg+ s" a=b" arg+ using$  s" -D a=b t.lean" told?  s" --json" told?
   -> 3 true true }T
T{ t{ s" -D" arg+ s" fine=1" arg+ using$   t{ s" -D" arg+ s" gone=1" arg+ using$ -> 0 5 }T
T{ 0 answer-status  6 8 lshift answer-status  9 answer-status  127 8 lshift answer-status -> 0 6 5 5 }T
: copyless ( -- ) [: false ;] ['] copies? replace-word ;
' copyless is before-run
T{ t{ using$  s" --kept cannot be used here" told?  s" accepted" told? -> 2 true false }T
' noop is before-run   parsed-imports off
s" LEANFORTH_KEPT" unsetenv drop   store$ delete-file drop
\ --all --final: each file by a process of its own, and the report says what kind it is.
T{ s" good.lean" separate{ s" --final" arg+ ran$
   s\" ----\nFINAL RUN (--final): " told?  s" each checked in a process of its own" told? -> 0 true true }T
\ A system that makes no copies: a list goes on without them, a final run does not.
: none-made ( -- ) [: false ;] ['] copies? replace-word ;
' none-made is before-run
T{ s" good.lean" listed{ ran$  s" each checked in a process of its own" told? -> 0 true }T
T{ s" good.lean" final{ ran$  s" so there is no final run here" told?  s" accepted" told? -> 2 true false }T
' noop is before-run
T{ s\" a\zb.lean" separate{ s" a zero byte in an argument" refused-as -> 4 true }T
T{ s" good.lean" separate{ s" --json" arg+ ran$ s\" \"way\":\"with-file\"" told? s\" \"declarations\"" told? -> 0 true false }T
s" LEANFORTH_LAUNCHER" unsetenv drop
T{ s" good.lean" separate{ s" LEANFORTH_LAUNCHER does not name bin/leanforth" refused-as -> 4 true }T
s" LEAN_PATH" unsetenv drop
list$ delete-file throw
