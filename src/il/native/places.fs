\ Where the variables of a function are while its machine code is made. Untrusted; loaded
\ where native-host? is true. (Stack items of colon words, whose places regs.fs keeps,
\ come and go; a variable is written once and its uses can be counted before.)
\
\ Each variable has a home, a cell of the data stack: [r13] is spare, then come the
\ function's own, then its parameters, where the caller left them. The registers of
\ regs.fs's pool hold variables between statements; one that is newer than its home is
\ stored when the register is needed, or before a call, a loop or a join point (flushed),
\ but only while the variable is live, that is, has uses still to come. A variable whose
\ value is known (emit.fs's known) has no home and no register: it is a number. One that
\ only the next statement reads (passed?) has no home either; a body that reads it
\ elsewhere is malformed, and refused when its home is asked for.
\
\   use ( var -- reg )  its value in a register, pinned for this statement; one use less
\   fresh-reg ( -- reg )  a register for a new value, pinned
\   now-in ( var reg -- )  the variable's value is there from now on
\   arg-number ( a -- n true | a false )  whether an argument is a number: an erased one
\       is box 0; a known one counts as used
\   arg-to, arg-stored  an argument into a register (never one of the pool that holds
\       something) or into memory; rax changes
\   places-kept ( -- a-addr ), places-back ( a-addr -- )  the registers' state, for the
\       arms of a case
\
\ State: a record, lw, for each function while it is made, in the arena of its emitter; a
\ cell of the context says which one it is (compile.fs's function,).

base @ decimal
require ../../lib/context.fs
require ./routines.fs

lf-il order+  lf-il-private order+  lf-native order+  lf-il-native module-open
begin-structure /places
  16 cells +field place-var     \ of each register: the variable it holds + 1, or 0
  16 cells +field place-newer   \ whether the variable's home does not have it yet
end-structure
begin-structure /lean-work
  /places +field lw-places
  field: lw-pinned    \ a bit for each register in use by the statement
  field: lw-victim    \ the register given up last, by its place in pool
  field: lw-uses      \ map: variable -> uses still to come
  field: lw-jumps     \ map: join point -> the jumps to it, linked (stmts.fs)
  field: lw-em        \ the emitter's record
  field: lw-params    \ how many parameters
  field: lw-frame     \ parameters and other variables with a home
  field: lw-loop      \ where a call of itself in tail position goes
  field: lw-args      \ the arguments gathered for a call: pairs (calls.fs)
  field: lw-args#     \ how many there are
  field: lw-args-most \ and how many there is room for
  field: lw-late      \ the calls to fill in after the function, linked (calls.fs)
end-structure
1 cells context-record: now-made
: lw ( -- a-addr ) now-made @ ;
: lw-arena ( -- arena ) lw lw-em @ em-arena @ ;

\ ---- Variables.
: uses-of ( var -- a-addr ) cells lw lw-uses @ + ;
: live? ( var -- flag ) uses-of @ 0> ;
: used ( var -- ) -1 swap uses-of +! ;
: home ( var -- disp )   \ from r13
  lw lw-em @ swap slot  dup lw lw-params @ < if
    lw lw-frame @ swap - else lw lw-params @ - 1+ then cells ;
: known-var ( var -- n true | false )
  lw lw-em @ swap slot-cell @ dup 0< if
    negate il-known else drop false then ;
: arg-number ( a -- n true | a false )
  dup 0< if drop 1 true exit then
  dup known-var dup if rot used then ;

\ ---- Registers.
: var-in ( reg -- a-addr ) cells lw lw-places place-var + ;
: newer ( reg -- a-addr ) cells lw lw-places place-newer + ;
: all-forgotten ( -- ) lw lw-places /places erase ;
: pin ( reg -- ) 1 swap lshift lw lw-pinned @ or lw lw-pinned ! ;
: unpin-all ( -- ) 0 lw lw-pinned ! ;
: pinned? ( reg -- flag ) 1 swap lshift lw lw-pinned @ and 0<> ;
: emptied ( reg -- ) 0 over var-in !  false swap newer ! ;
: now-in ( var reg -- )
  over live? if true over newer !  swap 1+ swap var-in ! else nip emptied then ;
: held-in ( var -- reg true | false )
  1+ pool# 0 do i pool-reg 2dup var-in @ = if nip true unloop exit then drop loop
  drop false ;
: put-home ( reg -- ) dup var-in @ 1-  dup live? if home r13 st, else 2drop then ;
: stored ( reg -- ) dup newer @ if dup put-home  false swap newer ! else drop then ;
: flushed ( -- ) pool# 0 do i pool-reg stored loop ;
: free? ( reg -- flag )
  dup pinned? if drop false exit then  var-in @ ?dup if 1- live? 0= else true then ;
: victim ( -- reg )
  begin lw lw-victim @ 1+ pool# mod dup lw lw-victim !  pool-reg
    dup pinned? while drop repeat ;
: claimed ( reg -- reg ) dup emptied dup pin ;
: fresh-reg ( -- reg )
  pool# 0 do i pool-reg dup free? if claimed unloop exit then drop loop
  victim dup stored claimed ;

\ ---- Reading.
: loaded ( var -- reg )
  fresh-reg {: var reg :}  var home r13 reg ld,  var 1+ reg var-in !  reg ;
: number-in ( n -- reg ) fresh-reg tuck lit, ;
: use ( var -- reg )
  arg-number if number-in exit then
  dup held-in if dup pin else dup loaded then  swap used ;
: var-to ( var reg -- )
  {: var reg :}  var used
  var held-in if reg mov, else var home r13 reg ld, then ;
: arg-to ( a reg -- ) >r arg-number if r> lit, else r> var-to then ;
: number-stored ( n disp base -- )
  2 pick n32? if st#, else 2>r rax lit, rax 2r> st, then ;
: var-stored ( var disp base -- )
  2>r  dup held-in if swap used else rax var-to rax then  2r> st, ;
: arg-stored ( a disp base -- )
  2>r arg-number if 2r> number-stored else 2r> var-stored then ;

\ ---- The state at a branch.
: places-kept ( -- a-addr )
  /places lw-arena il-allot  lw lw-places over /places move ;
: places-back ( a-addr -- ) lw lw-places /places move ;
module-close order- order- order-
base !
