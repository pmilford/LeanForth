\ The places a word's jumps go to: the state each must be reached in, and the jumps laid
\ down before their target. A general tool with no Lean knowledge; untrusted. Loaded
\ only where native-host? is true (noted.fs). The rules are in regs.fs's header.
\
\   goes ( i -- )  a jump to step i;  goes-if ( cc i -- )  the same on a condition,
\   whose flags were set before;  arrived ( i -- )  step i, a label, begins here;
\   jumps-landed ( -- )  each jump gets its target.
\ State: the labels and jumps of the word being translated. Single-threaded.

base @ decimal
require ./regs.fs

lf-native module-open
5 constant label-most       \ items in registers at a label
begin-structure /label
  field: label-code         \ 0: not reached yet
  field: label-items        \ -1: no state yet
  field: label-memory       \ w-memory there: r13 moves only when a later jump has another
  field: label-returns
  label-most cells +field label-regs
end-structure
create labels /slab allot   /label steps-most labels slab-init ok-or-full
create jumps-open /slab allot   2 cells steps-most jumps-open slab-init ok-or-full
: label-new ( -- number )
  labels slab-count  labels slab-claim-one ok-or-full
  0 over label-code !  -1 swap label-items ! ;
: label ( i -- label )   \ until the next label is made
  step step-label dup @ wanted = if label-new 1+ over ! then @ 1- labels slab-at ;
: label? ( i -- flag ) step step-label @ 0<> ;

\ ---- The first to reach a label settles its state.
: earlier-same? ( i -- flag )   \ whether a deeper item has the same register
  dup item@ drop swap 0 ?do
    dup i item@ drop = if drop true unloop exit then loop drop false ;
: plain? ( i -- flag ) dup item@ 0= swap 0< 0= and swap earlier-same? 0= and ;
\ (At most five items and eight registers: once nothing is known, one is free.)
: label-reg ( -- reg ) free-reg dup 0< if drop forget-all free-reg then dup held ;
: made-plain ( i -- )
  dup plain? if drop exit then
  dup item@ label-reg {: i reg disp new :}
  reg disp new plain-move  reg let-go  new 0 i item! ;
: normal ( -- )
  begin nw w-items @ label-most > while spill repeat
  nw w-items @ 0 ?do i made-plain loop  locals-settled ;
: state-noted ( label -- )
  nw w-items @ over label-items !  nw w-memory @ over label-memory !
  nw w-returns @ over label-returns !
  nw w-items @ 0 ?do i item@ drop over label-regs i cells + ! loop drop ;

\ ---- A later one moves its items to the registers the label has. An item can go
\ when none still to go is in its register; when none can, one register goes to rcx.
: placed? ( i -- flag ) 1 swap lshift nw w-placed @ and 0<> ;
: now-placed ( i -- ) 1 swap lshift nw w-placed @ or nw w-placed ! ;
: waits-in? ( reg i -- flag ) dup placed? if 2drop false else item@ drop = then ;
: in-the-way? ( i reg -- flag )
  nw w-items @ 0 ?do
    over i <> if dup i waits-in? if 2drop true unloop exit then then loop 2drop false ;
: its-reg ( label i -- reg ) cells swap label-regs + @ ;
: try-place ( label i -- flag )
  dup placed? if 2drop false exit then
  tuck its-reg {: i reg :}  i reg in-the-way? if false exit then
  i item@ reg plain-move  reg 0 i item!  i now-placed true ;
: placing-round ( label -- label moved? )
  false nw w-items @ 0 ?do over i try-place or loop ;
: first-waiting ( -- i ) 0 begin dup placed? while 1+ repeat ;
: moved-aside ( reg i -- ) nip dup item@ nip rcx swap rot item! ;
: aside ( -- )   \ breaks a ring of registers
  first-waiting item@ drop dup rcx mov,
  nw w-items @ 0 ?do dup i waits-in? if dup i moved-aside then loop drop ;
: all-placed? ( -- flag ) nw w-placed @ 1+ 1 nw w-items @ lshift = ;
: fit-items ( label -- )
  0 nw w-placed !
  begin all-placed? 0= while placing-round 0= if aside then repeat drop ;
: same-depth ( n -- )
  begin nw w-items @ over > while spill repeat  ?dup if 1- th-item 2drop then ;
: fit-label ( label -- )
  nw w-returns @ over label-returns @ <> if native-caller throw then
  forget-all  dup label-items @ same-depth  dup fit-items
  recounted  label-memory @ stack-settled  locals-settled ;
: settled ( label -- ) dup label-items @ 0< if normal state-noted else fit-label then ;

\ ---- Jumps and labels.
: open-jump ( i at -- ) jumps-open slab-2push ok-or-full ;
: goes ( i -- ) dup label settled  jump-later, open-jump  true nw w-dead ! ;
: goes-if ( cc i -- ) dup label settled  swap jump-if-later, open-jump ;
: items-revived ( label -- )
  dup label-items @ dup 0< if unknown then
  nw w-items !  dup label-memory @ nw w-memory !  0 nw w-low !
  nw w-items @ 0 ?do dup i its-reg 0 i item! loop drop ;
: revived ( label -- )
  dup items-revived  label-returns @ nw w-returns !  0 nw w-locals !
  nw w-known /known known# * erase  recounted
  false nw w-dead ! ;
: arrived ( i -- )
  label nw w-dead @ if dup revived else dup settled forget-all then
  code-here swap label-code ! ;
: jump-landed ( a-addr -- )
  2@ swap label label-code @ dup 0= if unknown then swap lands-at ;
: jumps-landed ( -- ) ['] jump-landed jumps-open slab-each ;
module-close
base !
