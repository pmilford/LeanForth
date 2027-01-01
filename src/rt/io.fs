\ Lean's thunks, ST and IO references, panics, IO results and minimal IO (lean.h of
\ Lean 4.35.0, lines 1510-1545 and 3160-3235; src/runtime/object.cpp 115-210, 520-545;
\ src/runtime/io.cpp; Init/System/IOError.lean): group 8 of the runtime
\ (docs/development/RUNTIME.md); its tasks are tasks.fs's. Untrusted.
\
\ Thunks (tag 251) hold a value or a closure run once on box 0 (lean_thunk_get_core); a
\ thunk forced again while it runs is an internal panic until tasks.fs is loaded, which
\ waits for it, as Lean's other thread would.
\ References (tag 253) hold one value; single-threaded (the multi-threaded path of io.cpp
\ comes with part P6). Panics print a String's text and a newline on stderr unless
\ messages are off (set-panic-messages), exit 1 when asked (set-exit-on-panic), and give
\ the default; no backtrace is printed.
\
\ IO, as Lean 4.35.0 compiles it: an IO function takes no world argument and gives an
\ IO result, a constructor of one field, ok (tag 0, the value) or error (tag 1, an
\ IO.Error); a BaseIO function gives its value; an IO action held as a value is a closure
\ applied to the world token box 0 (io-mk-world). IO.Error's constructors are those of
\ IOError.lean (alreadyExists 0 .. noSuchThing 16, unexpectedEof box 17, userError 18);
\ decode-io-error maps an errno as io.cpp's decode_uv_error_impl does, with libuv's
\ texts, for the errnos in its table (others: otherError, "unknown error"). Gforth's
\ file words give an ior of -512 - errno. Handles are external objects (tag 254) whose
\ data is a Forth file id, closed when the last count goes; stdin-handle, stdout-handle
\ and stderr-handle are persistent. get-stdout and the other streams hold a Lean
\ IO.FS.Stream made from them by the hook stream-of-handle (lf-rt-hooks), which a seed's
\ export of IO.FS.Stream.ofHandle (lean_stream_of_handle) sets. Approximations: is-tty is
\ always false; lock and unlock do nothing; the monotonic clocks count microseconds (the
\ sleeps' clock, lib/process.fs's steady-us); getenv's empty value reads as unset.
\ Processes, folder listings and new links give unsupportedOperation (tag 4, details "not
\ supported by the LeanForth runtime") and are noted, as does metadata on a host without
\ lib/process.fs's stat; the network has no words. dbg-sleep waits by the system: Gforth's
\ ms executes what stands in Gforth's event pipe, where a file's code can write
\ (/proc/self/fd).
\
\ State: the three standard handles (persistent) and the errno table, made while
\ loading; the panic switches, the streams and a one-byte read buffer are fields of the
\ current task's record (heap.fs). Requires object.fs, ctor.fs, closure.fs, nat.fs,
\ array.fs, string.fs, texts.fs and process.fs.
\ Example: a reference and a thunk.
\   5 box st-mk-ref dup 7 box st-ref-put drop st-ref-get unbox .
\   ' 1+ 1 0 alloc-closure mk-thunk thunk-get unbox .   \ prints: 7 1

base @ decimal
require ./object.fs
require ./ctor.fs
require ./closure.fs
require ./nat.fs
require ./array.fs
require ./string.fs
require ../lib/texts.fs
require ../lib/bytes-used.fs
require ../lib/bounds.fs
require ../lib/bits.fs
require ../lib/process.fs
require ../lib/bytes.fs

rt-open
lf-rt set-current
\ ---- Thunks (lean.h 1510-1545, object.cpp 524-545): small objects, one heartbeat.
: mk-thunk ( c -- t )
  tag-thunk 0 /thunk alloc-small 0 over thunk-m-value ! tuck thunk-m-closure ! ;
: thunk-pure ( v -- t )
  tag-thunk 0 /thunk alloc-small tuck thunk-m-value ! 0 over thunk-m-closure ! ;
lf-rt-private set-current
\ Waits until the cell at addr is filled: the value of a thunk that another task is
\ computing, or of a reference that one has taken and will put back (tasks.fs).
defer fill-wait ( addr -- )
:noname ( addr -- )
  drop s" a thunk or reference read while it has no value" internal-panic ; is fill-wait
\ A cell was filled or a lock let go: a task that waits for it has its turn (tasks.fs).
defer cell-given ( addr -- )   ' drop is cell-given
lf-rt set-current
\ lean_thunk_get_core: the closure run once on box 0, its result kept (borrowed).
: thunk-get-core ( t -- v )
  dup thunk-m-closure cell-take ?dup 0= if thunk-m-value dup fill-wait @ exit then
  apply-unit tuck swap thunk-m-value ! ;
: thunk-get ( t -- v ) dup thunk-m-value @ ?dup if nip else thunk-get-core then ;
: thunk-get-own ( t -- v ) thunk-get dup inc ;

\ ---- References (io.cpp 1435-1545); ST and IO alike. One that is taken (0) is waited
\ for, as Lean does for a reference that several threads can reach.
lf-rt-private set-current
macro: ref-cell ( r -- addr ) ref-m-value dup @ 0= if dup fill-wait then ;macro
lf-rt set-current
: st-mk-ref ( a -- r ) tag-ref 0 /ref alloc-small tuck ref-m-value ! ;
: st-ref-get ( r -- a ) ref-cell @ dup inc ;
: st-ref-take ( r -- a ) ref-cell cell-take ;
\ The old value is let go only then: that can run a task that reads r.
: st-ref-put ( r a -- x ) over ref-m-value dup @ -rot !  ?dup if dec then
  waiters @ if ref-m-value cell-given else drop then 0 box ;
: st-ref-swap ( r a -- a' ) swap ref-cell dup @ -rot ! ;
: st-ref-ptr-eq ( r1 r2 -- u8 ) = 1 and ;

\ ---- Panics (object.cpp 115-210)
: set-panic-messages ( flag -- ) panic-messages ! ;
: set-exit-on-panic ( flag -- ) exit-on-panic ! ;
lf-rt-private set-current
: ?exit-on-panic ( -- ) exit-on-panic @ if 1 (bye) then ;
lf-rt set-current
\ lean_panic_fn (consumes msg, a String; gives the default) and its borrowing twin.
: panic-fn ( default msg -- default )
  dup >r string-text panic-text r> dec ?exit-on-panic ;
: panic-fn-borrowed ( default msg -- default ) over inc panic-fn ;
: sorry ( u8 -- ) drop s" executed 'sorry'" internal-panic ;

\ ---- IO results (lean.h 3160-3200)
: io-mk-world ( -- w ) 0 box ;
: io-result-mk-ok ( a -- r ) 0 ctor-1 ;
: io-result-mk-error ( e -- r ) 1 ctor-1 ;
: io-result-is-ok ( r -- flag ) ptr-tag 0= ;
: io-result-is-error ( r -- flag ) ptr-tag 1 = ;
: io-result-get-value ( r -- a ) 0 ctor-get ;
\ An error's field is an ok result's value field (lean.h: both lean_ctor_get(r, 0)).
: io-result-get-error ( r -- e ) io-result-get-value ;
: io-result-take-value ( r -- a ) 0 take-field ;
: io-ok-unit ( -- r ) 0 box io-result-mk-ok ;

\ ---- IO.Error (Init/System/IOError.lean; io.cpp decode_uv_error_impl).
\ lean_mk_io_user_error and lean_mk_io_error_eof are Lean's own exports (IO.userError,
\ IO.Error.mkEofError), bound from the seed (review tr-p3b M2; RUNTIME.md, "Exports and
\ runtime words").
lf-rt-private set-current
\ Kinds 1-9 hold osCode and details; 10 and 11 a file name too; 0 and 12-16 an Option.
: code-error ( code details tag -- e ) 1 4 alloc-ctor 0 field! 8 u32-field! ;
: file-error ( name code details tag -- e )
  2 4 alloc-ctor 1 field! 16 u32-field! 0 field! ;
: name-arg ( fname|0 kind -- x )
  10 12 within if ?dup if dup inc else empty-string then exit then
  ?dup if dup inc option-some else 0 box then ;
: kind-error ( fname|0 code details kind -- e )
  dup 1 10 within if >r rot drop r> code-error exit then
  >r rot r@ name-arg -rot r> file-error ;
\ A row of errno-rows: errno, kind, then the text up to the next " as a counted cell.
: row" ( errno kind "text<quote>" -- ) swap , , [char] " parse dup , bytes, align ;
create errno-rows   \ errno, kind, the length of libuv's text, the text; errno 0 ends
1 13 row" operation not permitted"  2 11 row" no such file or directory"
3 16 row" no such process"  4 10 row" interrupted system call"
5 5 row" i/o error"
6 16 row" no such device or address"  7 14 row" argument list too long"
8 12 row" exec format error"  9 12 row" bad file descriptor"
11 14 row" resource temporarily unavailable"  12 14 row" not enough memory"
13 13 row" permission denied"  16 2 row" resource busy or locked"
17 0 row" file already exists"  20 15 row" not a directory"
21 15 row" illegal operation on a directory"  22 12 row" invalid argument"
23 14 row" file table overflow"  24 14 row" too many open files"
27 13 row" file too large"  28 14 row" no space left on device"
30 13 row" read-only file system"  31 14 row" too many links"
32 3 row" broken pipe"  36 12 row" name too long"  0 ,
: row-next ( row -- row' ) dup 2 cells + @ aligned 3 cells + + ;
: row-find ( errno rows -- row|0 )
  begin dup @ while 2dup @ = if nip exit then row-next repeat 2drop 0 ;
: row-text ( row -- addr u ) dup 3 cells + swap 2 cells + @ ;
: errno-row ( errno -- row|0 ) errno-rows row-find ;
: errno-kind ( errno -- addr u kind )
  errno-row ?dup 0= if s" unknown error" 1 exit then dup row-text rot cell+ @ ;
\ C's strerror of the errnos whose glibc text is not libuv's (glibc's words): Lean's C++
\ prints strerror where it reads a file itself (module.cpp's lean_compacted_region_read).
create glibc-rows
5 0 row" Input/output error"  12 0 row" Cannot allocate memory"
16 0 row" Device or resource busy"  17 0 row" File exists"  21 0 row" Is a directory"
23 0 row" Too many open files in system"  36 0 row" File name too long"  0 ,
\ strerror's text of an errno: glibc's own row, else libuv's (its first letter glibc's in
\ capital, which a caller writes).
: strerror ( errno -- addr u )
  dup glibc-rows row-find ?dup if nip row-text exit then errno-kind drop ;
lf-rt set-current
\ lean_decode_io_error: an errno and the file it is about (0 for none) as an IO.Error.
: decode-io-error ( errno fname|0 -- e ) swap dup errno-kind >r mk-string r> kind-error ;
\ The errno of one of Gforth's iors (-512 - errno; EIO for its own codes).
: ior-errno ( ior -- errno ) dup -512 < if -512 swap - else drop 5 then ;
: io-error ( ior fname|0 -- r ) >r ior-errno r> decode-io-error io-result-mk-error ;
lf-rt-private set-current
: ior-result ( ior -- r ) ?dup if 0 io-error else io-ok-unit then ;
: name-result ( fname ior -- r ) ?dup if swap io-error else drop io-ok-unit then ;

\ ---- What a program that runs Lean code keeps for itself in its context: its own way
\ out (io-exit! below), and the files that such code may not write, remove or rename:
\   io-closed! ( xt | 0 -- )  xt ( c-addr u -- flag ) says it of a name; 0: none
\   io-closed? ( c-addr u -- flag )  asked before each such act; when true it is noted,
\   io-closed-tried? ( -- flag ), and the act ends as Lean's does for a file that the
\       user may not write;
\   io-answers! ( xt | 0 -- )  xt ( c-addr u -- n ) says what is there under a name for
\       such code, and the disk is not asked: 1 nothing, 2 a file, 3 a folder; 4 what may
\       not be asked; 0 for a name that the disk answers. No name that has an answer is
\       opened for reading either; a module read by its path (region.fs) is given for
\       a name that is a file or the disk's. They are answer-disk (0), answer-none,
\       answer-file, answer-folder and answer-refused;
\   io-asks! ( xt | 0 -- )  xt ( c-addr u how -- ) gets each name that such code asks
\       about without opening it, before the answer: whether it is there and what it is,
\       asks-itself, or asks-through of what a link leads to; and asks-act: each name
\       that it is about to write, save a module to, remove, rename or give rights, for
\       how such an act ends hangs on more than the name
\ Which word tells what, and which tells nothing: docs/development/FILE_WORDS.md.
begin-structure /io-state
  field: io-way-out         \ the command's own way out, or 0
  field: io-refused         \ the operations refused, a bit for each
  field: io-closed          \ xt, or 0
  field: io-answers         \ xt, or 0
  field: io-asks            \ xt, or 0
end-structure
/io-state context-record: io-state
: op-note ( op -- ) 1 swap lshift io-state io-refused dup @ rot or swap ! ;
cell-bits 2 - constant noted-closed   \ its bit, far above those of the operations
lf-rt set-current
: io-closed! ( xt | 0 -- ) io-state io-closed ! ;
0 constant answer-disk  1 constant answer-none  2 constant answer-file
3 constant answer-folder  4 constant answer-refused
: io-answers! ( xt | 0 -- ) io-state io-answers ! ;
: io-answer ( c-addr u -- n ) io-state io-answers @ asked-or-0 ;
: io-asks! ( xt | 0 -- ) io-state io-asks ! ;
0 constant asks-itself  -1 constant asks-through  1 constant asks-act
: io-asked ( c-addr u how -- )
  io-state io-asks @ ?dup if execute else drop 2drop then ;
: io-acted ( c-addr u -- ) asks-act io-asked ;
: io-closed-tried? ( -- flag ) io-state io-refused @ noted-closed mask-bit? ;
: io-closed? ( c-addr u -- flag )
  io-state io-closed @ ?dup 0= if 2drop false exit then
  execute dup if noted-closed op-note then ;
\ A name as Lean's system calls read it: Gforth takes a ~ at its beginning for the user's
\ home folder, Lean for a character. Owned; fname is borrowed.
: io-own-name ( fname -- fname' )
  dup string-text if c@ [char] ~ = else drop false then
  if s" ./" mk-string swap string-append else dup inc then ;
lf-rt-private set-current
-525 constant ior-closed      \ EACCES, Lean's "permission denied"

\ ---- Handles: external objects of a class ( finalize-xt foreach-xt ) and data.
lf-rt set-current
: alloc-external ( class data -- o )
  tag-external 0 /external alloc-small tuck external-m-data ! tuck external-m-class ! ;
: get-external-data ( o -- data ) external-m-data @ ;
lf-rt-private set-current
: close-fid ( fid -- ) close-file drop ;
create handle-class ' close-fid , ' drop ,
create std-class ' drop , ' drop ,
: std-handle ( fid -- h )
  align here >r tag-external 0 /external object-header rc-mask invert and , std-class , ,
  r> ;
: fid ( h -- fid ) get-external-data ;
\ IO.FS.Mode's opening: read, write, writeNew, readWrite, append (io.cpp 395-443).
: open-read ( addr u -- fid ior ) r/o bin open-file ;
: open-write ( addr u -- fid ior ) w/o bin create-file ;
: open-new ( addr u -- fid ior )
  2dup open-read 0= if close-fid 2drop 0 -529 exit then drop open-write ;
: open-rw ( addr u -- fid ior ) r/w bin open-file ;
: to-end ( fid -- fid 0 ) dup >r file-size drop r@ reposition-file drop r> 0 ;
: open-append ( addr u -- fid ior )
  2dup w/o bin open-file ?dup if 2drop open-write exit then nip nip to-end ;
create open-modes ' open-read , ' open-write , ' open-new , ' open-rw , ' open-append ,
\ Up to n bytes of fid in a new ByteArray, as an IO result.
: read-bytes ( fid n -- r )
  1 0 rot alloc-sarray tuck dup sarray-cptr swap sarray-capacity rot read-file
  ?dup if nip swap dec 0 io-error exit then over sarray-m-size ! io-result-mk-ok ;
\ The next byte of fid; a read error ends the line, as the end of the file does.
: next-byte ( fid -- c true | false )
  line-byte 1 rot read-file or 1 <> if false exit then line-byte c@ true ;
: line ( fid a -- a' )
  begin over next-byte while dup >r byte-array-push r> 10 = until then nip ;
lf-rt set-current
stdin std-handle constant stdin-handle
stdout std-handle constant stdout-handle
stderr std-handle constant stderr-handle
lf-rt-private set-current
: answered? ( c-addr u -- flag ) io-answer 0<> dup if noted-closed op-note then ;
: shut-to-write? ( c-addr u -- flag )   \ when it is not: an act, and told as one
  2dup io-closed? if 2drop true else io-acted false then ;
: shut? ( mode c-addr u -- flag )   \ (mode 0 only reads)
  rot if shut-to-write? else answered? then ;
: file-opened ( mode c-addr u -- fid ior )
  3dup shut? if 3drop 0 ior-closed exit then
  2dup bytes-wanted  rot cells open-modes + @ execute ;
lf-rt set-current
\ lean_io_prim_handle_mk (borrows fname): a handle, or the error naming the file.
: io-prim-handle-mk ( fname mode -- r )
  over io-own-name  tuck string-text file-opened  rot dec
  ?dup if nip swap io-error exit then
  nip handle-class swap alloc-external io-result-mk-ok ;
\ The handle operations (io.cpp 526-682); each borrows its handle and its argument.
: io-prim-handle-put-str ( h s -- r ) string-text rot fid write-file ior-result ;
: io-prim-handle-write ( h a -- r ) sarray-span rot fid write-file ior-result ;
: io-prim-handle-flush ( h -- r ) fid flush-file ior-result ;
\ What Lean code left in the buffer of any open file, written now (C's fflush of no
\ stream); else the process's end writes it, after all that is printed later.
: io-flush-all ( -- ) 0 flush-file drop ;
: io-prim-handle-rewind ( h -- r ) fid 0 0 rot reposition-file ior-result ;
: io-prim-handle-truncate ( h -- r )
  fid dup file-position ?dup if nip nip nip ior-result exit then
  rot resize-file ior-result ;
: io-prim-handle-is-tty ( h -- u8 ) drop 0 ;
: io-prim-handle-is-eof ( h -- u8 )
  fid dup file-position drop rot file-size drop d= 1 and ;
: io-prim-handle-lock ( h u8 -- r ) 2drop io-ok-unit ;
: io-prim-handle-try-lock ( h u8 -- r ) 2drop 1 box io-result-mk-ok ;
: io-prim-handle-unlock ( h -- r ) drop io-ok-unit ;
\ Handle.read (n unboxed): up to n bytes, fewer at the end of the file.
: io-prim-handle-read ( h n -- r ) swap fid swap read-bytes ;
\ Handle.getLine: the bytes up to and with the next LF, "" at the end of the file.
: io-prim-handle-get-line ( h -- r )
  fid 0 box mk-empty-byte-array line dup sarray-span mk-string-from-bytes swap dec
  io-result-mk-ok ;

\ ---- Streams: Lean's IO.FS.Stream, made from a handle by Lean code (part P2).
-4312 constant rt-unlinked   \ a word whose Lean code is not translated yet
export-hook stream-of-handle ( h -- stream )   \ IO.FS.Stream.ofHandle's export
\ A hook of one argument whose export no seed has bound yet.
: hook-unlinked ( x -- ) drop rt-unlinked throw ;
' hook-unlinked is stream-of-handle
\ IO.userError's export (lean_mk_io_user_error): the runtime's IO errors made of a text
\ (region.fs) are userErrors, as Lean's C++ io_result_mk_error makes them.
export-hook mk-io-user-error ( s -- e )
' hook-unlinked is mk-io-user-error
\ ---- Init/Util.lean's debugging aids (object.cpp 2876-2892). A line goes to Lean's own
\ standard error, which a file may have redirected (as #eval does): IO.eprintln's export.
export-hook io-eprintln ( s -- r )
' hook-unlinked is io-eprintln
lf-rt-private set-current
: err-line ( s -- ) io-eprintln dec ;
lf-rt set-current
: dbg-trace ( s fn -- x ) swap err-line apply-unit ;
\ How a sleep waits: other tasks run meanwhile (set by tasks.fs, the layer above).
lf-rt-private set-current
defer sleep-wait ( ms -- )   ' sleep-ms is sleep-wait
lf-rt set-current
: dbg-sleep ( ms fn -- x ) swap sleep-wait apply-unit ;
\ (An object of the seeds counts as shared, as Lean's persistent ones do. s is borrowed.)
: dbg-trace-if-shared ( s a -- a )
  dup scalar? if nip exit then  dup is-exclusive if nip exit then
  swap s" shared RC " mk-string swap string-append err-line ;
lf-rt-private set-current
\ streams (heap.fs): stdin, stdout, stderr, made at the first get.
: stream ( handle i -- stream )
  cells streams + dup @ ?dup if nip nip exit then swap stream-of-handle tuck swap ! ;
: set-stream ( s i -- old ) cells streams + dup @ -rot ! ;
lf-rt set-current
\ lean_get_stdin .. lean_get_stderr (owned) and lean_get_set_stdin .. (consume s).
: get-stdin ( -- s ) stdin-handle 0 stream dup inc ;
: get-stdout ( -- s ) stdout-handle 1 stream dup inc ;
: get-stderr ( -- s ) stderr-handle 2 stream dup inc ;
: get-set-stdin ( s -- old ) get-stdin dec 0 set-stream ;
: get-set-stdout ( s -- old ) get-stdout dec 1 set-stream ;
: get-set-stderr ( s -- old ) get-stderr dec 2 set-stream ;

\ ---- Files by name, time, randomness, environment, exit
lf-rt-private set-current
: removed ( c-addr u -- ior )
  2dup io-acted  2dup io-closed? if 2drop ior-closed else delete-file then ;
: renamed ( c-addr u c-addr2 u2 -- ior )
  2over io-acted  2dup io-acted
  2dup io-closed? if true else 2over io-closed? then
  if 2drop 2drop ior-closed else rename-file then ;
\ The name in an error of a rename, both (io.cpp's lean_io_rename): owned.
: rename-names ( from to -- s )
  {: from to :}  from string-text mk-string s"  and/or " push-chars
  to string-text push-chars ;
: rename-result ( from to ior -- r )
  {: ior :}  ior 0= if 2drop io-ok-unit exit then
  rename-names {: names :}  names ior name-result  names dec ;
lf-rt set-current
: io-remove-file ( fname -- r )
  dup io-own-name {: own :}  own string-text removed  own dec  name-result ;
: io-rename ( from to -- r )
  over io-own-name over io-own-name {: from to :}
  from string-text to string-text renamed  from dec to dec  rename-result ;
lf-rt-private set-current
\ (A Lean String ends in a 0; one with another inside names no file.)
: nul-inside? ( c-addr u -- flag ) tuck 0 byte-index <> ;
: nul-error ( fname -- r )
  22 s" string contains NUL bytes" mk-string 12 kind-error io-result-mk-error ;
: rights-put ( mode c-addr u -- errno | 0 )
  2dup io-acted  2dup io-closed? if 3drop errno-denied else rot name-mode! then ;
lf-rt set-current
\ lean_chmod (borrows fname): the rights of a file, as chmod's, a UInt32.
: chmod ( fname mode -- r )
  over string-text nul-inside? if drop nul-error exit then
  over io-own-name  tuck string-text rights-put  swap dec
  dup if errno>ior then name-result ;
lf-rt-private set-current
\ IO.FS.SystemTime, FileType and Metadata (io.cpp metadata_core): when last read and
\ written, size, links, type. The system is asked (stat) and the file never opened: to
\ open a pipe waits for its other end. A host without that call refuses both below.
: system-time ( sec nsec -- t )
  swap cell-to-int swap 0 1 4 alloc-ctor 8 u32-field! 0 field! ;
: file-type ( mode -- u8 )
  dup stat-folder? if drop 0 exit then  dup stat-plain? if drop 1 exit then
  stat-link? if 2 else 3 then ;
: metadata-new ( size links type -- m )   \ without the times
  {: size links type :}
  0 2 17 alloc-ctor  size swap 16 u64-field!  links swap 24 u64-field!
  dup 32 type ctor-set-uint8 ;
: metadata-times ( m read-sec read-nsec written-sec written-nsec -- m )
  {: m rs rn ws wn :}  rs rn system-time m 0 field!  ws wn system-time swap 1 field! ;
: metadata-of ( stat -- m ) {: st :}
  st stat-size st stat-links st stat-mode file-type metadata-new
  st stat-accessed st stat-modified metadata-times ;
: stat-result ( fname follow? st -- r ) {: name follow? st :}
  name string-text drop st follow? file-stat ?dup
  if name decode-io-error io-result-mk-error else st metadata-of io-result-mk-ok then ;
\ The answers of io-answers!: a file or a folder, of no size and time, or an error.
: answer-made ( type -- r ) 0 1 rot metadata-new 0 0 0 0 metadata-times io-result-mk-ok ;
: answer-given ( fname n -- r )
  case answer-file of drop 1 answer-made endof
    answer-folder of drop 0 answer-made endof
    answer-none = if errno-none else errno-denied then
    swap decode-io-error io-result-mk-error 0 endcase ;
: stat-asked ( fname follow? -- r )
  /stat allocate throw  ['] stat-result [: free drop ;] finally ;
: asked-metadata ( fname follow? -- r )
  over string-text nul-inside? if drop nul-error exit then
  over string-text 2 pick io-asked
  over string-text io-answer ?dup if nip answer-given exit then
  stat-asked ;
\ Nanoseconds since 1970: Gforth 1.0's ntime, else (Gforth 0.7.3) utime's microseconds.
[defined] ntime [if] : now-ns ( -- u ) ntime drop ;
[else] : now-ns ( -- u ) utime drop 1000 * ; [then]
lf-rt set-current
process-copies? [if]
: io-metadata ( fname -- r ) true asked-metadata ;
: io-symlink-metadata ( fname -- r ) false asked-metadata ;
[then]
: io-mono-ms-now ( -- x ) steady-us 1000 / cell-to-nat ;
: io-mono-nanos-now ( -- x ) steady-us 1000 * cell-to-nat ;
\ lean_get_current_time: seconds and nanoseconds since 1970, two Ints, as an IO result.
: get-current-time ( -- r )
  now-ns 1000000000 /mod cell-to-int swap cell-to-int 0 ctor-2 io-result-mk-ok ;
: io-get-num-heartbeats ( -- x ) heartbeats@ cell-to-nat ;
lf-rt-private set-current
\ The process id: Gforth's getpid, 0 on an engine without it (as Lean's Emscripten build).
: process-id ( -- u ) [defined] getpid [if] getpid [else] 0 [then] ;
lf-rt set-current
\ lean_io_process_get_pid (IO.Process.getPID, a BaseIO: it cannot fail): the process id.
: io-process-get-pid ( -- u32 ) process-id ;
\ lean_io_get_tid: the calling thread's id (process.cpp: syscall(SYS_gettid)). Main's is
\ the process id, as Linux gives the main thread; a task's is the process id plus 1, one
\ id for every task and not main's, as a Lean with one pool worker gives (review tr-p3c
\ L1).
: io-get-tid ( -- u64 ) process-id current-task @ if 1+ then ;
: io-set-heartbeats ( x -- x' ) dup nat-low-bits heartbeats! dec 0 box ;
\ lean_io_get_random_bytes (n unboxed): n bytes of /dev/urandom.
: io-get-random-bytes ( n -- r )
  s" /dev/urandom" open-read ?dup if nip nip 0 io-error exit then
  tuck swap read-bytes swap close-fid ;
: io-getenv ( name -- o )
  string-text getenv dup if mk-string option-some else 2drop 0 box then ;
\ lean_io_exit and lean_io_force_exit: the process ends with code (standard out flushed).
\ A command whose exit status says something of its own, elab, sets another way out for
\ its context: io-exit! ( xt -- ), xt ( u8 -- ); 0 for the process's own.
: io-exit! ( xt | 0 -- ) io-state io-way-out ! ;
: io-exit ( u8 -- )
  stdout flush-file drop io-state io-way-out @ ?dup if execute else (bye) then ;
: io-force-exit ( u8 -- ) io-exit ;

\ ---- Operations this runtime does not have: Lean's IO error unsupportedOperation
\ (tag 4), the arguments dropped. Lean code can catch that error and go on, so each one
\ refused is noted in its context: io-refused-each ( xt -- ) runs xt ( c-addr u -- ) on
\ the Lean names of those refused since io-refused-clear ( -- ), each once; as a mask of
\ bits they are handed to another process: io-refused-mask@ ( -- mask ), io-refused-mask!
\ ( mask -- ). The questions to the kernel are no IO: bridge/ask.fs gives their error and
\ notes the refusal with io-asked-noted ( ask -- ), ask one of asked-check, asked-whnf,
\ asked-def-eq.
lf-rt-private set-current
\ Three texts each: the runtime word, how many arguments it has, the Lean name.
\ (IO.Process.Child.pid has no word: it gives a number, no IO result to refuse it with.)
texts-begin
  s" io-process-spawn" text,  s" 1" text,  s" IO.Process.spawn" text,
  s" io-process-child-wait" text,  s" 2" text,  s" IO.Process.Child.wait" text,
  s" io-process-child-try-wait" text,  s" 2" text,  s" IO.Process.Child.tryWait" text,
  s" io-process-child-kill" text,  s" 2" text,  s" IO.Process.Child.kill" text,
  s" io-process-child-take-stdin" text,  s" 2" text,  s" IO.Process.Child.takeStdin" text,
  s" io-process-get-current-dir" text,  s" 0" text,  s" IO.Process.getCurrentDir" text,
  s" io-process-set-current-dir" text,  s" 1" text,  s" IO.Process.setCurrentDir" text,
  s" io-read-dir" text,  s" 1" text,  s" System.FilePath.readDir" text,
  s" io-create-dir" text,  s" 1" text,  s" IO.FS.createDir" text,
  s" io-remove-dir" text,  s" 1" text,  s" IO.FS.removeDir" text,
  s" io-hard-link" text,  s" 2" text,  s" IO.FS.hardLink" text,
process-copies? 0= [if]
  s" io-metadata" text,  s" 1" text,  s" System.FilePath.metadata" text,
  s" io-symlink-metadata" text,  s" 1" text,  s" System.FilePath.symlinkMetadata" text,
[then]
  s" io-realpath" text,  s" 1" text,  s" IO.FS.realPath" text,
  s" io-current-dir" text,  s" 0" text,  s" IO.currentDir" text,
  s" io-app-path" text,  s" 0" text,  s" IO.appPath" text,
  s" io-create-tempfile" text,  s" 0" text,  s" IO.FS.createTempFile" text,
  s" io-create-tempdir" text,  s" 0" text,  s" IO.FS.createTempDir" text,
texts-end constant missing-ops
: ops-counted ( -- n ) 0 begin dup missing-ops texts-at nip while 3 + repeat 3 / ;
ops-counted constant #ops
texts-begin
  s" Lean.Kernel.check" text,  s" Lean.Kernel.whnf" text,  s" Lean.Kernel.isDefEq" text,
  s" Lean.Environment.addDeclCore" text,  s" Lean.Kernel.getDiagnostics" text,
  s" Lean.CompactedRegion.save (allowClosures := true)" text,
texts-end constant asked-names
#ops 6 + constant #noted
: op-text ( op i -- c-addr u ) swap 3 * + missing-ops texts-at ;
: op-args# ( op -- n ) 1 op-text drop c@ [char] 0 - ;
#noted noted-closed >
[if] .( io.fs: more operations than bits of a cell) cr abort [then]
: args-dropped ( i*x op -- op ) dup op-args# 0 ?do nip loop ;
: op-refused ( op -- r )
  op-note
  0 s" not supported by the LeanForth runtime" mk-string 4 code-error io-result-mk-error ;
: op-word ( op -- )
  dup 0 op-text lf-rt ['] create named-in , does> ( i*x -- r ) @ args-dropped op-refused ;
:noname ( -- ) #ops 0 do i op-word loop ; execute
: op-noted? ( op -- flag ) io-state io-refused @ swap mask-bit? ;
: op-name ( op -- c-addr u )
  dup #ops < if 2 op-text else #ops - asked-names texts-at then ;
lf-rt set-current
#ops constant asked-check   #ops 1+ constant asked-whnf   #ops 2 + constant asked-def-eq
#ops 3 + constant asked-decl   #ops 4 + constant asked-counts
#ops 5 + constant asked-closures   \ region-write.fs's own refusal
: io-asked-noted ( ask -- ) op-note ;
: io-asked-name ( ask -- c-addr u ) op-name ;   \ the function's Lean name
: io-refused-clear ( -- ) 0 io-state io-refused ! ;
: io-refused-mask@ ( -- mask ) io-state io-refused @ ;
: io-refused-mask! ( mask -- )
  [ 1 #noted lshift 1-  1 noted-closed lshift or ] literal and io-state io-refused ! ;
: io-refused-each ( xt -- )
  #noted 0 do i op-noted? if i op-name 2 pick execute then loop drop ;

rt-close
base !
