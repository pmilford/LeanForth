\ Lean's functions as machine code (docs/design/MACHINE_CODE.md, slice 2; ADR 0034). A
\ declaration of the intermediate language (il.fs) becomes x86-64 code where emit.fs makes
\ a Forth word of it; emit.fs is the reference, and does it when this file cannot.
\ Untrusted: compiled code is never evidence for a proof.
\
\ lean-functions-native ( -- )  from now on: bodies are compiled to machine code
\     (emit.fs's compile-decl), and what stands for one not compiled yet is an entry of
\     routines.fs (stubs.fs's function-stub). Nothing changes on a Gforth that
\     native-engine? does not know. After words-translated, before the first seed.
\ lean-functions? ( -- flag )  whether machine code is made
\
\ A function is made in two passes: the first counts each variable's uses and gives it a
\ home (emit.fs's maps, shared), the second lays down the code (statements.fs). A body
\ that is refused, for whatever reason, is given to emit.fs, which has the last word, and
\ counted (emit.fs's bodies-refused, which the report of elab gives).
\ When three quarters of the region are full, the rest of the functions become Forth
\ words, counted too; the last quarter is for the ways into the engine that they need.
\
\ A frame touches its new end, a large one each half page: so a recursion that keeps
\ nothing on the data stack still meets the guard page under it.
\
\ State: the region and the records of the declarations, which grow as a run needs more
\ functions; so one task compiles at a time, as in stubs.fs. What belongs to the function
\ being made is in its emitter's arena.

base @ decimal
require ../../lib/native/noted.fs
native-host? [if]
require ./statements.fs

lf-il order+  lf-il-private order+  lf-native order+  lf-il-native module-open
\ ---- The first pass.
: use-counted ( a -- )
  dup 0< if drop exit then  lw lw-em @ swap in-range nip  1 swap uses-of +! ;
: args-expected ( n -- ) lw lw-args-most @ max lw lw-args-most ! ;
: uses-counted ( ys -- )
  dup items args-expected  item-bounds ?do i @ use-counted cell +loop ;
\ The kinds that read no variable but their arguments.
create without-x il-ctor , il-fap , il-pap , il-num , il-str ,
: reads-x? ( e -- flag ) expr-kind @ without-x 5 cells-has? 0= ;
: value-uses ( e -- )
  dup reads-x? if dup expr-x @ use-counted then
  expr-ys @ ?dup if uses-counted then ;
: variable-uses ( node -- ) dup known? if drop else node-e @ value-uses then ;
: x-use ( node -- ) node-x @ use-counted ;
: y-use ( node -- ) node-y @ use-counted ;
: both-uses ( node -- ) dup x-use y-use ;
: jump-uses ( node -- ) node-ys @ uses-counted ;
13 ' x-use xt-table: uses-by-kind
' variable-uses il-vdecl uses-by-kind xt-table!  ' drop il-jdecl uses-by-kind xt-table!
' both-uses il-set uses-by-kind xt-table!   ' both-uses il-uset uses-by-kind xt-table!
' both-uses il-sset uses-by-kind xt-table!       ' y-use il-ret uses-by-kind xt-table!
' jump-uses il-jmp uses-by-kind xt-table!   ' drop il-unreachable uses-by-kind xt-table!
: noted ( em node -- em )
  dup dup node-kind @ uses-by-kind xt-table@ execute  note-node ;
\ (Beside a statement's arguments a call has at most a few numbers of its own.)
: args-room ( -- )
  8 lw lw-args-most +!  lw lw-args-most @ 2* cells lw-arena il-allot lw lw-args ! ;
: work-prepared ( em decl -- )
  2dup sized drop {: em decl :}  em lw lw-em !
  em map lw lw-uses !  em map lw lw-jumps !
  em ['] noted assigned
  decl decl-xs @ items lw lw-params !  em em-frame @ lw lw-frame !  args-room ;

\ ---- The second.
2048 constant half-page
: frame-touched, ( -- )
  lw lw-frame @ cells half-page / 0 ?do 0 i 1+ half-page * negate r13 st#, loop ;
: frame-made, ( -- )   \ (without parameters r8 is the caller's: pushed)
  lw lw-params @ 0= if r8 0 r13 st, then
  frame-touched,  lw lw-params @ lw lw-frame @ - 1- r13-moved,  r8 0 r13 st, ;
: last-param-in ( decl -- )
  decl-xs @ dup items dup if 1- triple param-x @ r8 now-in else 2drop then ;
: loop-begun ( em -- )
  em-tail @ if flushed all-forgotten  code-here lw lw-loop ! then ;
: body, ( em decl -- )
  frame-made,  dup last-param-in  swap loop-begun  decl-body @ statements, ;
: or-back ( i*x xt -- j*x )   \ a THROW gives the region's bytes back
  code-here >r catch dup if r@ code-state ! then rdrop throw ;
: room-left? ( -- flag ) code-end @ code-here - code-size 4 / u> ;
: prepared, ( em decl -- addr )
  2dup work-prepared  code-aligned -rot ['] body, or-back  calls-directed ;
: function, ( em decl -- addr )
  over em-arena @ /lean-work swap il-allot  ['] prepared, swap now-made cell-with ;

\ ---- Declarations.
: its-entry ( info -- xt )   \ the one its callers may have already
  dup info-xt @ ?dup if nip dup native-entry? 0= if native-unknown throw then exit then
  entry-new tuck swap info-xt ! ;
: named ( info -- ) dup info-xt @ swap info-name@ lean-code ['] alias named-in ;
: function-made ( em decl -- )
  over em-info @ dup its-entry {: em decl info entry :}
  info-function info info-kind !  em decl ['] function, with-codes entry !
  em nameless? 0= if info named then ;
: constant-made ( em decl -- )
  over em-info @ >r  ['] function, with-codes  entry-new tuck !  r> constant-done ;
: native-made ( em decl -- )
  dup decl-xs @ items if over >r function-made else over >r constant-made then
  1 r> em-bodies +! ;

\ ---- What emit.fs and stubs.fs call.
: otherwise-made ( em decl -- ) 1 bodies-refused +!  compile-threaded ;
: native-or-threaded ( em decl -- )
  room-left? 0= if otherwise-made exit then
  over em-arena @ arena-used dup @ {: em decl used-at was :}
  em decl ['] native-made catch if
    2drop  was used-at !  em decl otherwise-made then ;
: stub-made ( info -- )
  dup entry-new {: info entry :}  ['] first-call, with-codes entry !
  entry info info-xt !  info-function info info-kind ! ;
: native-stub ( info -- ) room-left? if stub-made else deferred-stub then ;
: native-stub-set ( xt stub -- )
  dup native-entry? if swap ['] entry-code with-codes swap ! else defer! then ;
lf-il set-current
: machine-code-chosen ( -- )
  ['] native-stub-set is stub-set
  ['] native-or-threaded is compile-decl  ['] native-stub is function-stub ;
: lean-functions-native ( -- ) native-engine? if machine-code-chosen then ;
: lean-functions? ( -- flag )
  ['] compile-decl defer@ ['] native-or-threaded = ;
module-close order- order- order-
[else]
lf-il-private module-open
lf-il set-current
: lean-functions-native ( -- ) ;
: lean-functions? ( -- false ) false ;
module-close
[then]
base !
