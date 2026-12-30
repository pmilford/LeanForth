\ Where a word's stack items are while its machine code is written. A general tool with
\ no Lean knowledge; untrusted. Loaded only where native-host? is true (noted.fs).
\
\ An item of the data stack is a register and an offset, reg disp: its value is their
\ sum. With reg none it is the number disp itself. So lit, +, 1+ and cells of numbers
\ make no code. The newest items are held so (w-items of them, a ring); older ones lie
\ in memory, the newest of those at [r13 + 8*w-memory]. r13 itself moves only at calls,
\ and at a label that is reached with another w-memory than first. Eight registers hold
\ items; rax, rcx and rdx are for the code of one step.
\
\ A register may also be known to equal a local, a cell of the return stack or the user
\ area's address (kinds local, returned, user): a second read then makes no code. w-uses
\ counts for each register the items and the known things that name it.
\
\ Taking an item off the stack (item>, clean>, own>) gives its register to the caller,
\ who gives it back with let-go or puts it on with >item. clean> gives a plain register,
\ own> one that nothing else names and that may be changed.
\
\ Locals: rbp moves only at calls and labels too; w-locals is the distance in bytes. A
\ word that takes a local's address (w-shared) reads its locals from memory each time.
\ The return stack: w-returns cells are this word's own; under w-floor of them lie those
\ of the words that a spliced body stands in. A word that reaches below its own part
\ uses its caller's return address: below-own? THROWs native-caller.
\
\ Labels. The first jump to a label, or the code that runs into it, settles its state:
\ at most five items, each in a register of its own, the rest in memory, and w-memory as
\ it is then. Later ones move theirs there (fit-label). The flags live through all of it,
\ so a condition may be tested before and used after.
\ canonical is the state at a call: one item, in r8.
\
\ State: one record, valid while one word is translated. Single-threaded.

base @ decimal
require ./body.fs

lf-native module-open
begin-structure /native-work
  field: w-low         \ the ring's index of the deepest item held
  field: w-items       \ how many are held
  field: w-memory      \ cells from r13 to the newest item in memory
  field: w-locals      \ bytes from rbp to the newest local
  field: w-returns     \ cells on the return stack since the word began
  field: w-floor       \ of these, those below the body being read
  field: w-dead        \ true after a jump: nothing comes here but by a label
  field: w-shared      \ true when a local's address is taken
  field: w-refused     \ true when a primitive met makes the word stay threaded
  field: w-known-next  \ the known thing to be forgotten next
  field: w-placed      \ fit-label: a bit for each item that has its register
  16 cells +field w-uses
  128 cells +field w-ring
  36 cells +field w-known
end-structure
create nw /native-work allot
-1 constant none

\ ---- Registers and how many name each.
: uses ( reg -- a-addr ) cells nw w-uses + ;
: held ( reg -- ) dup 0< if drop else 1 swap uses +! then ;
: let-go ( reg -- ) dup 0< if drop else -1 swap uses +! then ;
: alone? ( reg -- flag ) uses @ 1 = ;
create pool rsi , rdi , r9 , r10 , r11 , r15 , rbx , r8 ,   8 constant pool#

\ ---- Known things.
begin-structure /known
  field: known-kind   \ 0: nothing
  field: known-key    \ a local's place, a return cell's number
  field: known-reg
end-structure
12 constant known#
1 constant local   2 constant returned-cell   3 constant user
: known ( i -- a-addr ) /known * nw w-known + ;
: forget ( i -- )
  known dup known-kind @ if dup known-reg @ let-go then  0 swap known-kind ! ;
: forget-all ( -- ) known# 0 do i forget loop ;
: is-known? ( kind key a-addr -- flag )
  tuck known-key @ = >r  known-kind @ =  r> and ;
: known-at ( kind key -- i | -1 )
  known# 0 do 2dup i known is-known? if 2drop i unloop exit then loop 2drop -1 ;
: forget-one ( kind key -- ) known-at dup 0< if drop else forget then ;
: known-in ( kind key -- reg true | false )
  known-at dup 0< if drop false else known known-reg @ true then ;
: next-known ( -- a-addr )
  nw w-known-next @ dup 1+ known# mod nw w-known-next !  dup forget known ;
: keep? ( kind -- flag ) local = nw w-shared @ and 0= ;
: now-known ( reg kind key -- )
  2dup forget-one  over keep? 0= if 2drop drop exit then
  next-known {: reg kind key k :}
  kind k known-kind !  key k known-key !  reg k known-reg !  reg held ;

\ ---- Items. th-from-low: number 0 is the deepest.
: from-low ( i -- a-addr ) nw w-low @ + 63 and 2* cells nw w-ring + ;
: item@ ( i -- reg disp ) from-low 2@ ;
: item! ( reg disp i -- ) from-low 2! ;
60 constant items-most
: plain-move ( reg disp dst -- )   \ the item's value into a register; the flags stay
  {: reg disp dst :}
  reg 0< if disp dst keep-lit, exit then
  disp if disp reg dst lea, else reg dst mov, then ;
: store-reg ( reg disp place -- )
  >r dup if rdx plain-move rdx else drop then r> cells r13 st, ;
: store-number ( n place -- )
  over n32? if cells r13 st#, exit then  swap rdx keep-lit,  rdx swap cells r13 st, ;
\ The deepest item to its place in memory.
: store-item ( reg disp place -- )   \ and gives the register back
  {: reg disp place :}
  reg 0< if disp place store-number else reg disp place store-reg  reg let-go then ;
: spill ( -- )
  nw w-items @ 0= if unknown then
  -1 nw w-memory +!  0 item@ nw w-memory @ store-item
  1 nw w-low +!  -1 nw w-items +! ;
: free-reg ( -- reg | -1 )
  pool# 0 do i cells pool + @ dup uses @ 0= if unloop exit then drop loop -1 ;
: forgetting ( -- reg | -1 )   \ known things are forgotten until a register is free
  known# 0 do i forget  free-reg dup 0< 0= if unloop exit then drop loop -1 ;
: spilling ( -- reg ) begin spill free-reg dup 0< while drop repeat ;
: new-reg ( -- reg )   \ held for the caller
  free-reg dup 0< if drop forgetting then  dup 0< if drop spilling then  dup held ;

: far-item ( reg disp -- reg' 0 )   \ an offset of more than 32 bits is added
  over alone? if swap else over new-reg tuck mov, rot let-go then
  swap rax keep-lit,  rax over add,  0 ;
: fitting ( reg disp -- reg disp )
  over 0< if exit then  dup n32? 0= if far-item then ;
: >item ( reg disp -- )
  fitting  nw w-items @ items-most = if spill then
  nw w-items @ item!  1 nw w-items +! ;
: copied ( reg disp -- ) over held >item ;
: >number ( n -- ) none swap >item ;
: >reg ( reg -- ) 0 >item ;
: from-memory ( -- reg ) new-reg  nw w-memory @ cells r13 2 pick ld,  1 nw w-memory +! ;
: item> ( -- reg disp )
  nw w-items @ 0= if from-memory 0 exit then
  -1 nw w-items +!  nw w-items @ item@ ;
: deeper ( -- ) from-memory  -1 nw w-low +!  1 nw w-items +!  0 0 item! ;
: th-item ( n -- reg disp )   \ 0 is the top; it stays
  begin dup nw w-items @ u< 0= while deeper repeat
  nw w-items @ 1- swap - item@ ;
: cleaned ( reg disp -- reg' )
  over 0< if new-reg dup >r plain-move r> exit then
  dup 0= if drop exit then
  over alone? if over dup >r plain-move r> exit then
  new-reg {: reg disp new :} reg disp new plain-move  reg let-go new ;
: owned ( reg -- reg' )
  dup alone? if exit then  new-reg 2dup mov, swap let-go ;
: clean> ( -- reg ) item> cleaned ;
: own> ( -- reg ) clean> owned ;
: dropped ( -- ) nw w-items @ if item> drop let-go else 1 nw w-memory +! then ;
: number? ( reg disp -- flag ) n32? swap 0< and ;

\ ---- The stack pointers brought up to date.
: rekeyed ( bytes a-addr -- )
  dup known-kind @ local = if known-key +! else 2drop then ;
: locals-settled ( -- )
  nw w-locals @ dup 0= if drop exit then
  dup rbp rbp lea,  known# 0 do dup negate i known rekeyed loop drop  0 nw w-locals ! ;
: stack-settled ( n -- )   \ memory's newest item n cells from r13
  nw w-memory @ over - dup if cells r13 r13 lea, else drop then  nw w-memory ! ;
: recounted ( -- )
  nw w-uses 16 cells erase  nw w-items @ 0 ?do i item@ drop held loop ;
: only-r8 ( -- ) 0 nw w-low !  1 nw w-items !  r8 0 0 item!  recounted ;
: canonical ( -- )
  forget-all  0 th-item 2drop  begin nw w-items @ 1 > while spill repeat
  0 item@ r8 plain-move  only-r8  1 stack-settled locals-settled ;
: after-call ( -- ) only-r8  1 nw w-memory ! ;

\ ---- The return stack.
: below-own? ( n -- )   \ the word must have more than n cells there
  nw w-returns @ swap - nw w-floor @ > 0= if native-caller throw then ;
: >returns ( reg -- )
  dup push,  1 nw w-returns +!  dup returned-cell nw w-returns @ now-known  let-go ;
: return-key ( n -- kind key ) nw w-returns @ swap - returned-cell swap ;
: th-return ( n -- )   \ the n-th cell, copied to the data stack
  dup below-own?  dup return-key known-in if nip 0 copied exit then
  new-reg {: n reg :}  n cells rsp reg ld,  reg n return-key now-known  reg >reg ;
: returns-dropped ( n -- )
  dup 1- below-own?
  dup 0 ?do 0 return-key forget-one  -1 nw w-returns +! loop  cells rsp rsp lea, ;

\ ---- Locals, by their distance in bytes from the locals pointer as the source has it.
: local-place ( n -- disp ) nw w-locals @ + ;
: local@ ( n -- )
  local-place dup local swap known-in if nip 0 copied exit then
  new-reg {: place reg :}  place rbp reg ld,  reg local place now-known  reg >reg ;
: local! ( n -- )
  local-place clean> {: place reg :}
  reg place rbp st,  reg local place now-known  reg let-go ;
module-close
base !
