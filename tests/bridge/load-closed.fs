\ That the workers of src/bridge/load-ahead.fs write nothing in the dictionary, where all
\ that threads share without asking lies (ADR 0041), on the files tried here.
\ Run through scripts/with-scratch.sh, on Gforth 1.0 and Linux.
include load-files.fs
: there ( c-addr u -- c-addr' u' ) scratch-folder s" /" s+ 2swap s+ ;
: noted ( name-addr name-u c-addr u -- ) 2drop 2drop ;

\ A worker writes nothing that others can see: while it reads, the whole dictionary, all
\ VARIABLEs and tables of LeanForth and of Gforth in it, and what lies above HERE (PAD, the
\ buffers of numbers), is closed to writing, so that one write, even of what was there,
\ ends the job (-9). The process sleeps in job-wait then.
\ (Not closed is what is ALLOCATEd: a job reaches it through its own context alone, the
\ rule of lib/context.fs, and that is not shown here.)
10 constant nr-mprotect   4096 constant page-size
: whole-pages ( addr addr' -- addr u )   \ those that lie between them
  page-size negate and swap  page-size 1- + page-size negate and  tuck - ;
2variable closable   variable victim
: allowing ( n -- ) closable 2@ rot nr-mprotect call-3 abort" mprotect" ;
defer in-closed
: closed-run ( -- )
  50 sleep-ms  5 allowing  ['] in-closed catch  7 allowing  throw ;
: closed-job ( xt -- ior )
  is in-closed  context-new throw {: own :}
  own ['] closed-run job-submit throw job-wait  own context-free throw ;
\ The job of load-ahead itself, on the files of one module, their hashes made.
: load-closed ( c-addr u -- ior ready )
  {: a u :}  context-new throw {: own :}  ['] noted bytes-used!
  a u s" .olean" s+ path parts-named {: parts :}  0 bytes-used!
  need-data need-ir or load-own own context-in load-asked !
  parts load-own own context-in load-parts !
  ['] load-run is in-closed  own ['] closed-run job-submit throw job-wait
  own context-free throw  parts ahead-ready  ahead-left ;
\ A module with a big number, which the reader turns to its own layout.
: with-number ( -- md )
  mk-empty-array 1 data dup 1 mk-empty-array s" 1267650600228229401496703205376" cstr-to-nat
  array-push ctor-set ;
with-number 0 box s" N" s" .olean" saved drop
forthstart usable-dictionary-end whole-pages closable 2!
: writes ( -- ) 1 victim ! ;
: writes-the-same ( -- ) victim @ victim ! ;
: writes-pad ( -- ) 1 pad ! ;
T{ ' noop closed-job  ' writes closed-job  ' writes-the-same closed-job  ' writes-pad closed-job
   -> 0 -9 -9 -9 }T
T{ s" P" load-closed  s" A" load-closed  s" Missing" load-closed  s" N" load-closed
   -> 0 5  0 3  0 0  0 1 }T
\ The same with a file that the header, or the walk, refuses.
: put-file ( c-addr u name-addr name-u -- )
  there w/o create-file throw >r  r@ write-file throw  r> close-file throw ;
s" P.olean" there slurp-file 2constant whole-file
: with-cell ( x offset -- ior ready )   \ that cell of it changed
  whole-file save-mem {: a u :}  a + !  a u s" P.olean" put-file  a free throw
  s" P" load-closed ;
whole-file 2/ s" P.olean" put-file
T{ s" P" load-closed  0 40 with-cell  12344 olean-header with-cell -> 0 2 0 2 0 2 }T

pool-stop
cr .( tests/bridge/load-closed.fs: all tests passed) cr bye
