\ Unit tests of src/rt/io.fs (group 8 of the runtime): thunks, references, panics (tasks are
\ tests/rt/tasks.fs's), IO results and errors, handles on scratch files (write, read, lines, append,
\ writeNew, metadata, rename, remove), time, random bytes, the environment, streams and
\ the stubs. Run through scripts/with-scratch.sh (tests/support/scratch.fs).
include ../support/tester.fs
include ../support/checks.fs
\ A test (BYE): it keeps its code and THROWs -9999, so that the words that end the process can be run.
variable bye-code
: (bye) ( n -- ) bye-code ! -9999 throw ;
\ A test OPEN-FILE: it refuses (ENOENT's ior) while open-refused is true, for the open that cannot fail here.
variable open-refused
: open-file ( c-addr u fam -- fid ior ) open-refused @ if drop 2drop 0 -514 exit then open-file ;
require ../../src/rt/io.fs
include ../support/scratch.fs
lf-rt order+ lf-rt-private order+ lf-rt-hooks order+

: str ( addr u -- s ) mk-string ;
: text= ( s addr u -- flag ) rot dup >r string-text compare 0= r> dec ;
: leaf ( -- o ) 0 0 0 alloc-ctor ;
variable runs
: count-run ( x -- x' ) drop 1 runs +! 42 box ;
: thunk42 ( -- t ) 0 runs ! ['] count-run 1 0 alloc-closure mk-thunk ;

\ ---- Thunks: the closure runs once; get borrows, get-own counts up; pure needs no run.
T{ heartbeats@ thunk42 heartbeats@ rot - swap ptr-tag -> 1 tag-thunk }T
T{ thunk42 dup thunk-get swap thunk-get runs @ -> 42 box 42 box 1 }T
T{ thunk42 drop leaf thunk-pure thunk-get-own rc@ runs @ -> 2 0 }T
T{ thunk42 dup thunk-get drop dup thunk-m-closure @ swap thunk-m-value @ -> 0 42 box }T
\ A thunk forced while it runs: an internal panic, not a loop.
variable self
: force-self ( x -- y ) drop self @ thunk-get ;
T{ ' force-self 1 0 alloc-closure mk-thunk dup self ! ' thunk-get catch nip -> rt-internal-panic }T
\ Freeing a thunk frees its closure or its value (worklist).
T{ leaf dup inc dup thunk-pure dec rc@ -> 1 }T

\ ---- References: get counts up, take empties, put drops the old value, swap gives it.
T{ leaf dup st-mk-ref dup st-ref-get 2 pick = swap ptr-tag rot rc@ -> true tag-ref 2 }T
T{ 5 box st-mk-ref dup st-ref-take swap ref-m-value @ -> 5 box 0 }T
T{ leaf dup inc dup st-mk-ref 7 box st-ref-put swap rc@ -> 0 box 1 }T
T{ 5 box st-mk-ref dup 6 box st-ref-swap swap st-ref-get -> 5 box 6 box }T
T{ 1 box st-mk-ref dup dup st-ref-ptr-eq swap 1 box st-mk-ref st-ref-ptr-eq -> 1 0 }T
T{ 1 box st-mk-ref dup st-ref-take drop 2 box ' st-ref-swap catch nip nip -> rt-internal-panic }T

\ ---- Panics: the default comes back; the message consumed; messages can be off.
T{ 9 box s" PANIC test (expected on stderr)" str panic-fn -> 9 box }T
T{ false set-panic-messages leaf dup dup s" silent" str panic-fn-borrowed = swap rc@ true
   set-panic-messages -> true 2 }T
\ The switches are the process's, as Lean's g_panic_messages and g_exit_on_panic
\ (object.cpp): a context made after they are set reads them. heap.fs's two cells are
\ the step-4a exception for them (the S1 fix-round review, L3).
T{ false set-panic-messages true set-exit-on-panic context-new throw dup context-use
   panic-messages @ exit-on-panic @ context-main context-use rot context-free
   true set-panic-messages false set-exit-on-panic -> false true 0 }T
T{ 0 ' sorry catch nip -> rt-internal-panic }T

\ ---- IO results.
T{ 5 box io-result-mk-ok dup io-result-is-ok over io-result-is-error rot io-result-take-value
   -> true false 5 box }T
T{ 3 box io-result-mk-error dup io-result-is-error swap io-result-get-error -> true 3 box }T
T{ io-mk-world -> 0 box }T

\ ---- IO.Error: errno, file, Lean's constructor and libuv's text.
: error-parts ( e -- tag code details-addr u ) dup ptr-tag swap dup ptr-other 2 = if
  dup 16 ctor-get-uint32 swap 1 ctor-get else dup 8 ctor-get-uint32 swap 0 ctor-get then
  string-text ;
T{ 2 s" f.txt" str decode-io-error dup 0 ctor-get dup inc s" f.txt" text= swap error-parts
   s" no such file or directory" compare -> true 11 2 0 }T
T{ 13 0 decode-io-error dup 0 ctor-get swap error-parts s" permission denied" compare
   -> 0 box 13 13 0 }T                                    \ no file: Option.none
T{ 17 s" g" str decode-io-error 0 ctor-get 0 ctor-get dup inc s" g" text= -> true }T  \ Option.some
T{ 5 0 decode-io-error error-parts s" i/o error" compare -> 5 5 0 }T
T{ 9999 0 decode-io-error error-parts s" unknown error" compare -> 1 9999 0 }T
T{ -514 ior-errno -4 ior-errno -> 2 5 }T
\ IO.userError and IO.Error.mkEofError are Lean's exports, not runtime words (review tr-p3b M2).
T{ s" mk-io-user-error" lf-rt search-wordlist s" mk-io-error-eof" lf-rt search-wordlist -> 0 0 }T

\ ---- Handles on scratch files.
s" rt-io-a.txt" scratch-file 2constant file-a
s" rt-io-b.txt" scratch-file 2constant file-b
: name-a ( -- s ) file-a str ;
: ok-value ( r -- x ) dup io-result-is-ok 0= abort" IO error" io-result-take-value ;
: open-a ( mode -- h ) name-a tuck swap io-prim-handle-mk swap dec ok-value ;
\ Who lists the files is told each name before it is opened, there or not.
variable wanted
: ?wanted ( c-addr u -- ) s" /nonexistent/w" compare 0= if 1 wanted +! then ;
T{ ' ?wanted bytes-wanted!  s" /nonexistent/w" str dup 0 io-prim-handle-mk io-result-is-error 0<> swap dec
   0 bytes-wanted!  wanted @ -> true 1 }T
: put ( h addr u -- ) str 2dup io-prim-handle-put-str ok-value drop dec drop ;
: write-a ( addr u -- ) 1 open-a dup >r -rot put r> dec ;
T{ s\" one\ntwó\nlast" write-a 0 open-a dup io-prim-handle-get-line ok-value s\" one\n" text=
   over io-prim-handle-get-line ok-value s\" twó\n" text= 2 pick io-prim-handle-get-line ok-value
   s" last" text= 3 roll dup io-prim-handle-get-line ok-value s" " text= swap dec -> true true true true }T
T{ 0 open-a dup 100 io-prim-handle-read ok-value dup sarray-size swap dec over
   io-prim-handle-is-eof rot dec -> 13 1 }T
T{ 0 open-a dup 3 io-prim-handle-read ok-value sarray-size over io-prim-handle-rewind ok-value
   2 pick 0 io-prim-handle-read ok-value sarray-size 3 roll dec -> 3 0 box 0 }T
: size-a ( -- n ) file-a r/o open-file throw dup file-size throw d>s swap close-file throw ;
T{ 4 open-a dup s" +more" put dec size-a -> 18 }T                      \ append mode
T{ name-a dup 2 io-prim-handle-mk dup io-result-is-error swap io-result-get-error ptr-tag rot dec
   -> true 0 }T                                             \ writeNew on an existing file
T{ 3 open-a dup 3 io-prim-handle-read ok-value dec dup io-prim-handle-truncate ok-value swap dec
   size-a -> 0 box 3 }T
T{ 1 open-a 0 box mk-empty-byte-array 65 byte-array-push 2dup io-prim-handle-write ok-value
   swap dec swap dup io-prim-handle-flush ok-value swap dec -> 0 box 0 box }T
\ What an open file has in its buffer is written by io-flush-all.
T{ 1 open-a dup s" abc" put size-a io-flush-all size-a rot dec -> 0 3 }T
\ The last count of a handle closes its file (the finalizer), which writes what is buffered.
T{ 1 open-a dup s" closed" put dec 0 open-a dup io-prim-handle-get-line ok-value s" closed" text=
   swap dec -> true }T
T{ name-a file-b str 2dup io-rename ok-value -rot dec dec file-b str dup io-remove-file ok-value
   swap dec -> 0 box 0 box }T
T{ file-b str dup io-remove-file io-result-get-error ptr-tag swap dec -> 11 }T
T{ s" /nonexistent/x" str dup 0 io-prim-handle-mk io-result-get-error 0 ctor-get dup inc s" /nonexistent/x"
   text= swap dec -> true }T
\ A program can keep names from the code it runs (io-closed!): each way to write, rename or
\ remove ends with "permission denied" (13), naming the file, which stays as it is; reading does
\ not; each refusal is noted, and handed on with the mask of those not supported.
: closed-b? ( c-addr u -- flag ) file-b compare 0= ;
: denied? ( r -- flag )   \ about file b, or about nothing
  dup io-result-is-ok if drop false exit then
  io-result-get-error dup ptr-tag 13 = swap 0 ctor-get 0 ctor-get string-text file-b compare 0= and ;
: name-b ( -- s ) file-b str ;
: shut-mode? ( mode -- flag ) name-b swap io-prim-handle-mk denied? ;
: tried? ( -- flag ) io-closed-tried?  io-refused-clear ;
: size-of ( c-addr u -- n ) r/o open-file throw dup file-size throw d>s swap close-file throw ;
: made-b ( -- ) file-b w/o create-file throw >r s" mine" r@ write-file throw r> close-file throw ;
made-b io-refused-clear
T{ s" x" io-closed?  file-b io-closed?  tried? -> false false false }T
' closed-b? io-closed!
T{ 1 shut-mode? tried?  2 shut-mode? tried?  3 shut-mode? tried?  4 shut-mode? tried?  file-b size-of
   -> true true true true true true true true 4 }T
T{ name-b 0 io-prim-handle-mk ok-value dec  1 open-a dec  tried? -> false }T
T{ name-b io-remove-file denied?  tried?  file-b size-of -> true true 4 }T
\ (An error of a rename names both, as Lean's.)
: moved-b ( -- r ) name-b name-a io-rename ;
: both-named? ( r -- flag )
  io-result-get-error 0 ctor-get 0 ctor-get string-text  file-b s"  and/or " s+ file-a s+ compare 0= ;
T{ moved-b both-named?  tried?  file-b size-of -> true true 4 }T
T{ name-a name-b io-rename dup io-result-is-ok swap io-result-get-error ptr-tag  tried?
   file-b size-of  file-a size-of -> false 13 true 4 0 }T
\ IO.setAccessRights: the bits as they are given; an error names the file.
: rights ( mode -- r ) name-b tuck swap chmod swap dec ;
[defined] process-copies? [if] process-copies? [if]
: b-rights ( -- mode ) file-b false name-mode 511 and ;
T{ b-rights  292 rights denied?  tried?  rot b-rights = -> true true true }T
0 io-closed!
T{ 292 rights ok-value b-rights  file-b w/o open-file nip 0<> process-user 0= or
   420 rights ok-value b-rights  tried? -> 0 box 292 true 0 box 420 false }T
T{ s" /nonexistent/x" str dup 420 chmod io-result-get-error dup ptr-tag swap 0 ctor-get dup inc
   s" /nonexistent/x" text= rot dec -> 11 true }T
T{ file-b s\" \zx" s+ str dup 420 chmod io-result-get-error error-parts s" string contains NUL bytes" compare
   3 roll dec  b-rights -> 12 22 0 420 }T
' closed-b? io-closed!
[then] [then]
T{ file-b io-closed? io-refused-mask@ io-refused-clear io-closed-tried? swap io-refused-mask! tried?
   -> true false true }T
0 io-closed!
\ The names that are asked about and not opened are told (io-asks!), before the answer: by the two
\ questions; as acts by writing, removing, renaming both, changing the rights; no reading is told so.
variable told-asks   2variable told-name   variable told-how
: asks-told ( c-addr u how -- ) told-how !  told-name 2!  1 told-asks +! ;
: told-b? ( -- n how flag ) told-asks @ told-how @ told-name 2@ file-b compare 0=  0 told-asks ! ;
made-b  ' asks-told io-asks!  0 told-asks !
[defined] process-copies? [if] process-copies? [if]
T{ name-b io-metadata drop told-b?  name-b io-symlink-metadata drop told-b? -> 1 asks-through true 1 asks-itself true }T
T{ name-b 420 chmod drop told-b? -> 1 asks-act true }T
[then] [then]
T{ name-b 0 io-prim-handle-mk ok-value dec  told-asks @ -> 0 }T
T{ name-a name-b io-rename drop told-b? -> 2 asks-act true }T
T{ name-b io-remove-file drop told-b? -> 1 asks-act true }T
: told-mode? ( mode -- n how flag ) name-b swap io-prim-handle-mk drop told-b? ;
T{ 1 told-mode?  2 told-mode? -> 1 asks-act true 1 asks-act true }T
T{ 3 told-mode?  4 told-mode? -> 1 asks-act true 1 asks-act true }T
\ (A closed one is not opened, and no act.)
T{ ' closed-b? io-closed!  1 told-mode? 2drop  0 io-closed!  io-refused-clear -> 0 }T
0 io-asks!
T{ name-b io-remove-file drop told-asks @ -> 0 }T
made-b
\ What is there can be the program's to say (io-answers!): a name with an answer is never
\ opened, nor asked of the disk, whatever is there; each of the four answers, and none.
variable answer
: only-b ( c-addr u -- n ) closed-b? if answer @ else 0 then ;
: read-refused? ( -- flag ) name-b 0 io-prim-handle-mk denied? ;
: b-asked ( -- r ) name-b dup io-metadata swap dec ;
: b-type ( -- n )
  b-asked dup io-result-is-ok if io-result-take-value 32 ctor-get-uint8
  else io-result-get-error ptr-tag 100 + then ;
' only-b io-answers!
T{ s" x" io-answer  0 answer ! file-b io-answer -> 0 0 }T
T{ name-b 0 io-prim-handle-mk ok-value dec  tried? -> false }T
[defined] process-copies? [if] process-copies? [if]
T{ 1 answer ! b-type  2 answer ! b-type  3 answer ! b-type  4 answer ! b-type -> 111 1 0 113 }T
T{ name-b io-symlink-metadata io-result-get-error ptr-tag -> 13 }T
T{ name-a dup 1 io-prim-handle-mk ok-value dec dup io-metadata io-result-is-ok swap dec -> true }T
[then] [then]
T{ io-refused-clear 2 answer ! read-refused? tried?  1 answer ! read-refused? tried?
   -> true true true true }T
0 io-answers!
T{ file-b io-answer  name-b 0 io-prim-handle-mk ok-value dec  tried? -> 0 false }T
T{ name-b io-remove-file ok-value tried? -> 0 box false }T
\ A ~ at the beginning is a character of the name, as for Lean, and not the home folder.
[defined] setenv [if]
: folder-of-b ( -- c-addr u ) file-b [char] / before-last-char ;
s" HOME" folder-of-b 1 setenv drop   made-b
: tilde-b ( -- s ) s" ~/" str file-b [char] / after-last-char str swap over string-append swap dec ;
: none? ( r -- flag ) io-result-get-error ptr-tag 11 = ;
T{ tilde-b string-text file-opens?  tilde-b 0 io-prim-handle-mk none?  tilde-b 1 io-prim-handle-mk none?
   tilde-b io-remove-file none?  tilde-b name-a io-rename none?  file-b size-of -> true true true true true 4 }T
T{ s" " str 0 io-prim-handle-mk none?  s" " str io-remove-file none? -> true true }T   \ no name at all
[then]
T{ stdout-handle rc@ stdout-handle io-prim-handle-is-tty -> 0 0 }T
T{ stdout-handle 1 io-prim-handle-try-lock ok-value stdout-handle io-prim-handle-unlock ok-value
   -> 1 box 0 box }T

\ ---- Time, randomness, environment, heartbeats.
T{ io-mono-ms-now io-mono-ms-now nat-le  io-mono-nanos-now scalar? -> true true }T
\ (They are the clock by which IO.sleep waits, which is not the wall clock.)
: between? ( u u1 u2 -- flag ) 1+ within ;
T{ steady-us io-mono-nanos-now unbox 1000 / swap steady-us between?
   steady-us 1000 / io-mono-ms-now unbox swap steady-us 1000 / between? -> true true }T
T{ get-current-time ok-value dup 0 ctor-get int-dec-nonneg swap 1 ctor-get int-dec-nonneg -> 1 1 }T
T{ 16 io-get-random-bytes ok-value sarray-size 0 io-get-random-bytes ok-value sarray-size
   -> 16 0 }T
T{ s" HOME" str io-getenv ptr-tag s" LF_SURELY_UNSET_VAR" str io-getenv -> 1 0 box }T
T{ heartbeats@ io-get-num-heartbeats unbox - 77 box io-set-heartbeats heartbeats@ -> 0 0 box 77 }T
\ IO.getTID: one thread, so one id, the process's (part P3c: the elaborator's async tasks).
T{ io-get-tid io-get-tid = -> true }T
[defined] getpid [if] T{ io-get-tid -> getpid }T [then]
\ IO.Process.getPID: the process id, never an error (a BaseIO); main's thread id is it.
T{ io-process-get-pid io-get-tid = -> true }T
[defined] getpid [if] T{ io-process-get-pid -> getpid }T [then]

\ ---- Streams: made by the hook stream-of-handle (IO.FS.Stream.ofHandle's export sets it), a
\ DEFER of lf-rt-hooks, not a word of lf-rt (review tr-p3b M2).
T{ s" stream-of-handle" lf-rt search-wordlist s" stream-of-handle" lf-rt-hooks search-wordlist
   nip -> 0 -1 }T
T{ ' get-stdout catch -> rt-unlinked }T
: handle-as-stream ( h -- s ) io-result-mk-ok ;
' handle-as-stream is stream-of-handle
T{ get-stdout dup 0 ctor-get stdout-handle = swap rc@ -> true 2 }T
T{ 5 box get-set-stderr 0 ctor-get get-stderr -> stderr-handle 5 box }T

\ ---- Stubs: Lean's unsupportedOperation.
T{ s" ls" str io-process-spawn io-result-get-error ptr-tag io-current-dir io-result-is-error
   -> 4 true }T
\ Each one refused is noted, once, by its Lean name, until the notes are cleared; a word that
\ answers is not. The arguments are dropped, however many.
variable noted#   2variable noted
: note+ ( c-addr u -- ) noted 2! 1 noted# +! ;
: noted-ops ( -- n ) 0 noted# ! ['] note+ io-refused-each noted# @ ;
T{ noted-ops io-refused-clear noted-ops -> 2 0 }T
T{ 7 1 box 2 box io-process-child-wait drop 3 box io-realpath drop 4 box io-realpath drop noted-ops
   -> 7 2 }T
T{ io-refused-clear 1 box 2 box io-hard-link drop noted-ops noted 2@ s" IO.FS.hardLink" compare
   -> 1 0 }T
T{ io-refused-clear get-stdout drop s" PATH" str io-getenv drop noted-ops -> 0 }T
\ Every one of them: an IO error of that kind, and a bit of its own.
: args ( n -- i*x ) 0 ?do 5 box loop ;
: op-refuses? ( op -- flag )
  >r r@ op-args# args r@ 0 op-text lf-rt search-wordlist drop execute
  io-result-get-error ptr-tag 4 =  r> op-noted? and ;
: all-refuse? ( -- flag ) true #ops 0 do i op-refuses? and loop ;
process-copies? [if] 16 [else] 18 [then] constant all-ops   \ (metadata only without stat)
T{ io-refused-clear all-refuse? noted-ops #ops -> true all-ops dup }T
\ The questions to the kernel are noted by hand (bridge/ask.fs), each with its own name
\ and a bit apart from the operations'.
T{ asked-whnf io-asked-noted noted-ops noted 2@ s" Lean.Kernel.whnf" compare -> all-ops 1+ 0 }T
T{ io-refused-clear asked-check io-asked-noted noted-ops noted 2@ s" Lean.Kernel.check" compare
   -> 1 0 }T
T{ io-refused-clear asked-def-eq io-asked-noted noted-ops noted 2@ s" Lean.Kernel.isDefEq" compare
   -> 1 0 }T
\ A mask from outside: a bit for each of them and the one of io-closed?, no other.
T{ -1 io-refused-mask! noted-ops io-refused-mask@ dup 0< swap #noted rshift 1 and  tried?
   -> #noted false 0 true }T
io-refused-clear

\ ---- Init/Util.lean's debugging aids: the line goes to IO.eprintln's export.
2variable said   variable said#
: said-line ( s -- r ) string-text said 2! 1 said# +! io-ok-unit ;
T{ s" x" str ' io-eprintln catch nip -> rt-unlinked }T
' said-line is io-eprintln
: said? ( c-addr u -- flag ) said 2@ compare 0=  said# @ 1 = and  0 said# ! ;
T{ s" hello" str thunk42 thunk-m-closure @ dbg-trace s" hello" said? -> 42 box true }T
T{ 0 thunk42 thunk-m-closure @ dbg-sleep said# @ -> 42 box 0 }T
\ The line comes before the function runs; the sleep takes its time.
: lines-so-far ( unit -- n ) drop said# @ box ;
: lines-fn ( -- fn ) ['] lines-so-far 1 0 alloc-closure ;
T{ s" hello" str lines-fn dbg-trace s" hello" said? -> 1 box true }T
: slept ( ms -- us ) utime 2>r lines-fn dbg-sleep drop utime 2r> d- drop ;
T{ 40 slept 40000 < -> false }T
\ A sleep executes nothing that stands in Gforth's event pipe, as Gforth's own ms does.
[defined] epiper process-copies? and [if]
variable run-from-pipe   : planted ( -- ) 1 run-from-pipe +! ;   create token ' planted ,
T{ token 1 cells epipew @ fileno fd-write-all 5 slept 5000 < run-from-pipe @ -> true false 0 }T
T{ 1 ms run-from-pipe @ -> 1 }T
[then]
\ A value that others hold too is told of, and one of the seeds (count 0); a scalar or one
\ held once is not. The value is given back as it was; the text is borrowed.
: if-shared ( x -- x n ) s" v" str tuck swap dbg-trace-if-shared swap rc@ ;
: shared-given ( -- same? n ) leaf dup inc dup if-shared >r = r> ;
T{ shared-given s" shared RC v" said? -> true 1 true }T
T{ leaf if-shared nip said# @ 7 box if-shared said# @ -> 1 0 7 box 1 0 }T
T{ leaf dup mark-persistent if-shared nip s" shared RC v" said? -> 1 true }T
\ Interfaces: the return stack stays balanced.
T{ 5 box ' st-mk-ref rs-checked st-ref-get -> 5 box }T

\ ---- Branch coverage round (S1c): the panic switch, the refusals of the file words, the streams, exit.
: refused ( i*x xt -- code ) catch >r depth 0 ?do drop loop r> ;
\ exit-on-panic: after its message a panic ends the process with status 1 (lean_set_exit_on_panic).
false set-panic-messages
T{ true set-exit-on-panic leaf s" fatal" str ' panic-fn refused bye-code @ false set-exit-on-panic
   -> -9999 1 }T
T{ leaf s" kept" str ' panic-fn refused -> 0 }T
true set-panic-messages
\ lean_io_exit and lean_io_force_exit end the process with the code they are given.
T{ 3 ' io-exit refused bye-code @ -> -9999 3 }T
\ A command's own way out, until it is taken back.
T{ ' noop io-exit! 3 io-exit 0 io-exit! -> 3 }T
T{ 4 ' io-force-exit refused bye-code @ -> -9999 4 }T
\ A file error without a file name has the empty one (errno 2 is "no such file", a kind with a name).
T{ 2 0 decode-io-error dup 0 ctor-get string-text nip swap dec -> 0 }T
\ Files made by their mode: writeNew on a new file, append to a file that is not there.
s" rt-io-c.txt" scratch-file 2constant file-c
: name-c ( -- s ) file-c str ;
: open-c ( mode -- r ) name-c tuck swap io-prim-handle-mk swap dec ;
: remove-c ( -- ) name-c dup io-remove-file drop dec ;
remove-c
T{ 2 open-c dup io-result-is-ok swap io-result-take-value dec remove-c 4 open-c dup io-result-is-ok
   swap io-result-take-value dec -> true true }T
remove-c
\ A handle that cannot do what is asked answers with the error of the system, never a THROW: writing to
\ a read handle, reading from a write handle, truncating a handle whose file was closed under it.
s" some text" write-a
: put-fails? ( h -- flag ) s" x" str tuck io-prim-handle-put-str io-result-is-error swap dec ;
T{ 0 open-a dup put-fails? swap dec -> true }T
T{ 1 open-a dup 5 io-prim-handle-read io-result-is-error swap dec -> true }T
T{ 3 open-a dup dup fid close-fid io-prim-handle-truncate io-result-is-error nip -> true }T   \ the handle is not freed: its file is closed already
T{ 3 open-a dup 1 io-prim-handle-lock ok-value swap dec -> 0 box }T
\ Metadata, as stat gives it: type dir 0, file 1, symlink 2, other 3; the size, the links and
\ when it was written. A pipe is never opened, which would wait for its other end.
: asked-by ( c-addr u xt -- m ) >r str dup r> execute ok-value swap dec ;
: type-of ( c-addr u -- n ) ['] io-metadata asked-by 32 ctor-get-uint8 ;
: link-type ( c-addr u -- n ) ['] io-symlink-metadata asked-by 32 ctor-get-uint8 ;
: made-by ( c-addr u -- ) system $? abort" a shell command failed" ;
: size-links ( c-addr u -- size links )
  ['] io-metadata asked-by dup 16 ctor-get-uint64 swap 24 ctor-get-uint64 ;
: written-at ( c-addr u -- sec nsec )
  ['] io-metadata asked-by 1 ctor-get dup 0 ctor-get int-unbox swap 8 ctor-get-uint32 ;
process-copies? [if]
T{ s" tests/rt" type-of s" tests/rt/io.fs" type-of s" /dev/null" type-of -> 0 1 3 }T
s" rt-io-p" scratch-file 2constant pipe-p   s" rt-io-l" scratch-file 2constant link-l
s" rt-io-h" scratch-file 2constant link-h
: shell ( c-addr1 u1 c-addr2 u2 -- ) s+ made-by ;   \ a command on a name
: gone ( c-addr u -- ) delete-file drop ;
pipe-p gone link-l gone link-h gone  s" 12345" write-a
s" mkfifo " pipe-p shell
T{ pipe-p type-of pipe-p size-links drop -> 3 0 }T
s" ln -s io.fs " link-l shell  s" ln -s rt-io-nowhere " link-h shell
T{ link-l link-type link-h link-type s" tests/rt" link-type -> 2 2 0 }T
T{ link-h str dup io-metadata io-result-is-error swap dec -> true }T
link-h gone
T{ file-a size-links -> 5 1 }T
s" ln " file-a s+ s"  " s+ link-h shell
T{ file-a size-links -> 5 2 }T
s" touch -m -d @1234567890.25 " file-a shell
T{ file-a written-at -> 1234567890 250000000 }T
pipe-p gone link-l gone link-h gone
\ A name with a NUL is no name (Lean: invalidArgument, tag 12), whatever stands before it.
T{ s\" tests/rt\zx" str dup io-metadata dup io-result-get-error ptr-tag nip swap dec -> 12 }T
[else]
T{ io-refused-clear name-a dup io-metadata io-result-is-error swap dec noted-ops -> true 1 }T
io-refused-clear
[then]
\ A folder or a file asked about is closed again (Linux: the process's open files, counted).
include ../support/open-files.fs
: looked-at ( c-addr u -- ) str dup io-metadata dec dec ;
T{ open# s" tests/rt" looked-at s" tests/rt/io.fs" looked-at open# - -> 0 }T
\ metadata of a file that is not there.
T{ s" /nonexistent/m" str dup io-metadata io-result-is-error swap dec -> true }T
\ The standard streams, made by the stream-of-handle set above; each get-set gives the old one.
T{ get-stdin dup 0 ctor-get stdin-handle = swap dec -> true }T
T{ 7 box get-set-stdin 0 ctor-get get-stdin -> stdin-handle 7 box }T
T{ 8 box get-set-stdout 0 ctor-get get-stdout -> stdout-handle 8 box }T
\ /dev/urandom that cannot be opened: the error of the system, not a THROW.
T{ true open-refused ! 4 io-get-random-bytes io-result-is-error false open-refused ! -> true }T
\ A stub of two arguments.
T{ 1 box 2 box io-process-child-wait io-result-is-error -> true }T
cr .( src/rt/io.fs: all tests passed) cr
bye
