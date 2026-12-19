\ Unit tests of src/rt/io.fs (group 8 of the runtime): thunks, references, panics, tasks
\ run at once, IO results and errors, handles on scratch files (write, read, lines, append,
\ writeNew, metadata, rename, remove), time, random bytes, the environment, streams and
\ the stubs. Run through scripts/with-scratch.sh (tests/support/scratch.fs).
include ../support/tester.fs
include ../support/checks.fs
require ../../src/rt/io.fs
include ../support/scratch.fs
lf-rt-private order+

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
T{ 0 ' sorry catch nip -> rt-internal-panic }T

\ ---- IO results.
T{ 5 box io-result-mk-ok dup io-result-is-ok over io-result-is-error rot io-result-take-value
   -> true false 5 box }T
T{ 3 box io-result-mk-error dup io-result-is-error swap io-result-get-error -> true 3 box }T
T{ io-mk-world -> 0 box }T

\ ---- Tasks, finished at once: pure, spawn, map, bind and the IO forms.
: add1 ( x -- y ) unbox 1+ box ;
: add1-io ( x w -- y ) drop add1 ;
: to-task ( x -- t ) add1 task-pure ;
: to-task-io ( x w -- t ) drop to-task ;
: c1 ( xt -- c ) 1 0 alloc-closure ;
: c2 ( xt -- c ) 2 0 alloc-closure ;
T{ 3 box task-pure dup ptr-tag over io-get-task-state rot task-get -> tag-task 2 3 box }T
T{ ' add1 c1 0 box task-spawn task-get -> 1 box }T   \ run on box 0, as Unit
T{ ' add1 c1 4 box task-pure 0 box 0 task-map task-get -> 5 box }T
T{ 4 box task-pure ' to-task c1 0 box 0 task-bind task-get -> 5 box }T
T{ ' add1 c1 0 box io-as-task task-get -> 1 box }T   \ run on the world, box 0
T{ ' add1-io c2 6 box task-pure 0 box 0 io-map-task task-get -> 7 box }T
T{ 6 box task-pure ' to-task-io c2 0 box 0 io-bind-task task-get -> 7 box }T
T{ leaf dup task-pure io-wait = 8 box task-pure 0 box list-cons io-wait-any -> true 8 box }T
T{ 1 box task-pure dup io-cancel swap task-get io-check-canceled -> 0 box 1 box 0 }T
T{ leaf dup task-pure io-wait drop rc@ -> 1 }T   \ the value outlives its task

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
T{ s" boom" str mk-io-user-error dup ptr-tag swap 0 ctor-get dup inc s" boom" text= 0 mk-io-error-eof
   -> 18 true 17 box }T

\ ---- Handles on scratch files.
s" rt-io-a.txt" scratch-file 2constant file-a
s" rt-io-b.txt" scratch-file 2constant file-b
: name-a ( -- s ) file-a str ;
: ok-value ( r -- x ) dup io-result-is-ok 0= abort" IO error" io-result-take-value ;
: open-a ( mode -- h ) name-a tuck swap io-prim-handle-mk swap dec ok-value ;
: put ( h addr u -- ) str 2dup io-prim-handle-put-str ok-value drop dec drop ;
: write-a ( addr u -- ) 1 open-a dup >r -rot put r> dec ;
T{ s\" one\ntwó\nlast" write-a 0 open-a dup io-prim-handle-get-line ok-value s\" one\n" text=
   over io-prim-handle-get-line ok-value s\" twó\n" text= 2 pick io-prim-handle-get-line ok-value
   s" last" text= 3 roll dup io-prim-handle-get-line ok-value s" " text= swap dec -> true true true true }T
T{ 0 open-a dup 100 io-prim-handle-read ok-value dup byte-array-size swap dec over
   io-prim-handle-is-eof rot dec -> 13 1 }T
T{ 0 open-a dup 3 io-prim-handle-read ok-value byte-array-size over io-prim-handle-rewind ok-value
   2 pick 0 io-prim-handle-read ok-value byte-array-size 3 roll dec -> 3 0 box 0 }T
T{ 4 open-a dup s" +more" put dec name-a dup io-metadata ok-value dup 16 ctor-get-uint64 swap
   32 ctor-get-uint8 rot dec -> 18 1 }T                      \ append mode
T{ name-a dup 2 io-prim-handle-mk dup io-result-is-error swap io-result-get-error ptr-tag rot dec
   -> true 0 }T                                             \ writeNew on an existing file
T{ 3 open-a dup 3 io-prim-handle-read ok-value dec dup io-prim-handle-truncate ok-value swap dec
   name-a dup io-metadata ok-value 16 ctor-get-uint64 swap dec -> 0 box 3 }T
T{ 1 open-a 0 box mk-empty-byte-array 65 byte-array-push 2dup io-prim-handle-write ok-value
   swap dec swap dup io-prim-handle-flush ok-value swap dec -> 0 box 0 box }T
\ The last count of a handle closes its file (the finalizer), which writes what is buffered.
T{ 1 open-a dup s" closed" put dec 0 open-a dup io-prim-handle-get-line ok-value s" closed" text=
   swap dec -> true }T
T{ name-a file-b str 2dup io-rename ok-value -rot dec dec file-b str dup io-remove-file ok-value
   swap dec -> 0 box 0 box }T
T{ file-b str dup io-remove-file io-result-get-error ptr-tag swap dec -> 11 }T
T{ s" /nonexistent/x" str dup 0 io-prim-handle-mk io-result-get-error 0 ctor-get dup inc s" /nonexistent/x"
   text= swap dec -> true }T
T{ stdout-handle rc@ stdout-handle io-prim-handle-is-tty -> 0 0 }T
T{ stdout-handle 1 io-prim-handle-try-lock ok-value stdout-handle io-prim-handle-unlock ok-value
   -> 1 box 0 box }T

\ ---- Time, randomness, environment, heartbeats.
T{ io-mono-ms-now io-mono-ms-now swap nat-le io-mono-nanos-now scalar? -> true true }T
T{ get-current-time ok-value dup 0 ctor-get int-dec-nonneg swap 1 ctor-get int-dec-nonneg -> 1 1 }T
T{ 16 io-get-random-bytes ok-value byte-array-size 0 io-get-random-bytes ok-value byte-array-size
   -> 16 0 }T
T{ s" HOME" str io-getenv ptr-tag s" LF_SURELY_UNSET_VAR" str io-getenv -> 1 0 box }T
T{ heartbeats@ io-get-num-heartbeats unbox - 77 box io-set-heartbeats heartbeats@ -> 0 0 box 77 }T

\ ---- Streams: made by the deferred stream-of-handle (P2's Stream.ofHandle).
T{ ' get-stdout catch -> rt-unlinked }T
: handle-as-stream ( h -- s ) io-result-mk-ok ;
' handle-as-stream is stream-of-handle
T{ get-stdout dup 0 ctor-get stdout-handle = swap rc@ -> true 2 }T
T{ 5 box get-set-stderr 0 ctor-get get-stderr -> stderr-handle 5 box }T

\ ---- Stubs: Lean's unsupportedOperation.
T{ s" ls" str io-process-spawn io-result-get-error ptr-tag io-current-dir io-result-is-error
   -> 4 true }T
\ Interfaces: the return stack stays balanced.
T{ 5 box ' st-mk-ref rs-checked st-ref-get -> 5 box }T
cr .( src/rt/io.fs: all tests passed) cr
bye
