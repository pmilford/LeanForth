\ A finished colon body read as a list of steps, short words spliced in. A general tool
\ with no Lean knowledge; untrusted. Loaded only where native-host? is true (noted.fs).
\
\ A body is a row of cells: primitives (known by the notes of noted.fs), each with its
\ operands. Macros, locals and constants are resolved in it. Only primitives of one
\ table are understood; prim:, prim1: and prim2: enter one, with 0, 1 or 2 operands:
\   prim: dup ( -- ) 0 th-item copied ;
\ defines the word that makes dup's machine code (prims.fs), in a word list of its own,
\ so that dup stays Forth's. jumps marks the newest as one whose operand is a place in
\ the body. Whatever is not in the table makes body-read THROW native-unknown.
\
\ body-read ( xt n -- ) puts the steps of xt's body into the list steps. A call of a
\ colon word of at most n cells is replaced by that word's own steps, between a step
\ entered-op and a step left-op, unless it is being read already. A jump's operand
\ becomes the number of the step it goes to, whose step-label is set to wanted.
\ body-end ( xt -- addr ) the address after a body, whose last primitive is the first
\ ;s or branch that no jump goes over.
\
\ THROW code: native-unknown (-4144).
\ State: the table, filled while loading; the notes by address, from notes-indexed to
\ notes-forgotten; the steps of the body read last. Single-threaded.
\ Example: how many steps a word has.
\   lf-native order+  notes-indexed
\   : square ( n -- n*n ) dup * ;
\   ' square 0 body-read  steps slab-count .   \ prints: 3
\   notes-forgotten order-

base @ decimal
require ./engine.fs
require ../outcome.fs
require ../slab.fs
require ../memo.fs

lf-lib-private module-open
lf-lib set-current
-4144 constant native-unknown   \ a body uses something that is not translated
module-close

lf-native module-open
: unknown ( -- ) native-unknown throw ;
: ok-or-full ( outcome -- ) if native-full throw then ;

\ ---- The table of primitives.
begin-structure /op
  field: op-prim       \ Gforth's primitive (0: a step of our own)
  field: op-run        \ ( operand .. -- ) makes the machine code
  field: op-operands   \ cells after it
  field: op-jumps      \ whether the first operand is a place in the body
  field: op-replaced   \ whether machine code of ours stands for it
end-structure
create ops /memo allot   1 1 ops memo-init ok-or-full
wordlist constant op-words
: op, ( prim run n -- op ) here >r rot , swap , , false , false , r> ;
: op-entered ( op prim -- ) 0 ops memo! ok-or-full ;
: op-of ( prim -- op | 0 ) 0 ops memo-or-0 ;
: primitive ( c-addr u -- prim )
  forth-wordlist find-name-in dup 0= abort" no such primitive" name>interpret ;
: op: ( n "name" -- )   \ goes on as : does
  parse-name 2dup primitive {: n a u prim :}
  align prim 0 n op, {: op :}  op prim op-entered
  a u op-words ['] : named-in  latestxt op op-run !  true op op-replaced ! ;
: prim: ( "name" -- ) 0 op: ;
: prim1: ( "name" -- ) 1 op: ;
: prim2: ( "name" -- ) 2 op: ;
: jumps ( "name" -- ) true parse-name primitive op-of op-jumps ! ;

\ ---- The notes, by address: the primitive's entry in the table, or 0.
create noted-ops /memo allot
: note-kept ( prim addr -- ) swap op-of swap 0 noted-ops memo! ok-or-full ;
: notes-indexed ( -- ) 1 1 noted-ops memo-init ok-or-full  ['] note-kept noted-each ;
: notes-forgotten ( -- ) noted-ops memo-free ;
: op-at ( addr -- op ) 0 noted-ops memo-or-0 dup 0= if unknown then ;

\ ---- The end of a body: farthest is where the farthest jump so far goes.
: past ( addr op -- addr' ) op-operands @ 1+ cells + ;
: farther ( farthest addr op -- farthest' )
  op-jumps @ if cell+ @ umax else drop then ;
: may-end? ( op -- flag ) op-prim @ dup ['] ;s =  swap ['] branch =  or ;
: scan-step ( farthest addr -- farthest' addr' ended? )
  dup op-at {: farthest addr op :}
  farthest addr op farther  addr op past  2dup u<  op may-end? and ;
\ Gforth's replace-word writes a branch over a finished body, of which no note tells.
: replaced? ( body -- flag )
  dup @ ['] branch >code-address =  swap op-at op-prim @ ['] branch <> and ;
: body-scan ( xt most -- addr true | false )   \ false: most bytes were not enough
  swap >body dup replaced? if unknown then
  tuck + {: limit :}  dup begin
    dup limit u< 0= if 2drop false exit then  scan-step until  nip true ;
: body-end ( xt -- addr ) max-n body-scan drop ;

\ ---- The steps.
begin-structure /step
  field: step-op
  field: step-operand
  field: step-label    \ 0; wanted: a jump comes here; else the label's number, less one
  field: step-at       \ the address read from, until its body's jumps are resolved
end-structure
-1 constant wanted
4000 constant steps-most
create steps /slab allot   /step steps-most steps slab-init ok-or-full
create reading /slab allot   \ the words being read
1 cells 8 reading slab-init ok-or-full
: step ( i -- a-addr ) steps slab-at ;
: step, ( at operand op -- )
  steps slab-claim-one if unknown then {: s :}
  s step-op !  s step-operand !  0 s step-label !  s step-at ! ;
defer entered  defer left  defer returned  defer called  ( xt -- )
0 ' entered 0 op, constant entered-op
0 ' left 0 op, constant left-op
0 ' returned 1 op, constant returned-op   \ its operand: the number of the body's left-op
0 ' called 1 op, constant called-op       \ its operand: the xt

: being-read? ( xt -- flag ) reading slab-data cells-has? ;
: short? ( xt n -- flag )   \ at most n cells
  cells ['] body-scan catch if 2drop false else dup if nip then then ;
defer stays-called? ( xt -- flag )   \ translate.fs's: its class is threaded-word
: spliceable? ( xt -- flag )
  dup colon? 0= if drop false exit then  dup being-read? if drop false exit then
  stays-called? 0= ;
: spliced? ( xt n -- flag )
  dup 0= if 2drop false exit then  over spliceable? 0= if 2drop false exit then
  reading slab-count reading slab-limit < if short? else 2drop false then ;

\ ---- One body's steps, then its jumps. (A return out of the word itself has no label.)
: step-from ( addr from -- i )   \ the step read from addr
  steps slab-count swap ?do
    dup i step step-at @ = if drop i unloop exit then loop unknown ;
: goes-to ( i step -- ) over step step-label wanted swap !  step-operand ! ;
: jump-resolved ( from step -- )
  tuck step-operand @ swap step-from swap goes-to ;
: return-resolved ( step -- )   \ out of a spliced body: to its last step
  reading slab-count 1 = if drop exit then
  steps slab-count 1- swap goes-to ;
: step-resolved ( from step -- )   \ those of a spliced body are, already: step-at is 0
  dup step-at @ 0= if 2drop exit then
  dup step-op @ returned-op = if return-resolved drop exit then
  dup step-op @ op-jumps @ if jump-resolved else 2drop then ;
: resolved ( from -- )
  steps slab-count over ?do dup i step step-resolved loop
  steps slab-count swap ?do 0 i step step-at ! loop ;
defer body-steps ( n xt -- )
: call-step ( n addr -- )
  dup cell+ @ {: n addr xt :}
  xt n spliced? if addr 0 entered-op step,  n xt body-steps
  else addr xt called-op step, then ;
: other-step ( addr op -- )
  {: addr op :}  addr  op op-operands @ case
    0 of 0 endof  1 of addr cell+ @ endof  addr cell+ swap endcase  op step, ;
: one-step ( n end addr op -- )
  {: n end addr op :}
  op op-prim @ ['] call = if n addr call-step exit then
  op op-prim @ ['] ;s <> if addr op other-step exit then
  addr cell+ end <> if addr 0 returned-op step, then ;
: all-steps ( n end addr -- )
  begin 2dup u> while
    dup op-at {: n end addr op :}  n end addr op one-step  n end addr op past repeat
  2drop drop ;
\ (A jump to the last ;s goes to the left-op, which so stands for its cell.)
: body-steps-1 ( n xt -- )
  dup reading slab-push ok-or-full
  steps slab-count over body-end {: n xt from end :}
  n end xt >body all-steps  end cell - 0 left-op step,
  from resolved  reading slab-drop ;
' body-steps-1 is body-steps
: body-read ( xt n -- )
  steps slab-clear reading slab-clear  swap body-steps ;
module-close
base !
