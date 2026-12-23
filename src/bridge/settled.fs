\ Whether what the kernel checked is what a finished file says (docs/development/
\ BRIDGE.md, "The constants of the finished file"). Lean code of a file can add a
\ constant, have a theorem checked over it, take the Environment back, add another
\ constant of the name and put the theorem there again without the kernel. The kernel
\ accepted that theorem, over a constant the finished file does not have; its text now
\ says something else. So a slot stands for a declaration of the finished file only
\ when every constant it rests on, all the way down, is what the final Environment has
\ under that name. On the trust boundary.
\
\ A slot's own constant is, in the final Environment, one of:
\   - the same: the very object, or for one the session inserted an equal one (kind,
\     parameters, type, value and flags; compare.fs's same?, but for the names of
\     binders). The constants an equal one names are asked about by their own slots;
\   - changed: another constant has the name;
\   - dropped: nothing has it.
\ An imported constant is the same only when the closure wrote that very object
\ (cl-written?) and the session did not insert it: then it has a library slot, and the
\ library set has one slot a name, so it is the slot's. (The session can have a slot of
\ the file's too with that name, whose object is written as well.) In a file with a
\ `module` header the imports' slots are the real constants behind what the file sees, and
\ recheck.fs compared those that it sees: they count as the same. One that the file does
\ not see is changed when the finished file gives its name to another constant (an equal
\ theorem is the same, as in recheck.fs).
\ A slot rests on a changed one when it or a slot it uses does; a block's members, and a
\ mutual declaration's, count as one.
\
\ Words (lf-bridge):
\   settle ( kenv imports? -- )  asks every slot of the open session about the final
\       Kernel.Environment kenv (borrowed); imports? true: the imports' slots
\       too (false after recheck.fs, whose state it then reads)
\   settle-by ( xt -- )  the same, xt ( d -- state ) saying of each slot with a constant
\       how that one stands in the finished file: state-same, state-changed or
\       state-dropped
\   changed-under ( d -- d2 | -1 )  a slot whose constant changed, that d rests on or is
\   dropped-under ( d -- d2 | -1 )  the same for one that nothing has the name of
\   slot-lean-name ( d -- name )  a slot's name, a new Lean Name
\   own-constants-each ( xt kenv -- )  xt ( cinfo -- ) on each constant of a
\       Kernel.Environment that is not an import's; own-constants? ( kenv -- flag ) false:
\       it cannot tell them
\   settled-free ( -- )
\
\ Example (cli/elab.fs):  final-kenv true settle   d changed-under 0< if ... then
\
\ State: one context record, st; its answers hold until a slot is added.

base @ decimal
require ../lib/slab.fs
require ./session.fs
require ./compare.fs
require ./recheck.fs

bridge-open
lf-bridge-private set-current
lf-bridge set-current
0 constant state-same   1 constant state-changed   2 constant state-dropped
lf-bridge-private set-current
begin-structure /st
  field: st-kenv            \ the final Kernel.Environment (borrowed), while settle runs
  field: st-imports         \ true: the imports' slots are asked too
  field: st-xt              \ settle-by's xt
  /slab +field st-changed   \ by a step's first slot: 1 + the slot found changed, or 0
  /slab +field st-dropped   \ the same for one dropped
end-structure
/st context-record: st

\ ---- The file's own constants. Lean's are an SMap: map1 of the imports, map2 (a
\ PersistentHashMap, whose one field is its root) of the file; still in stage 1, all of
\ them are in map1, which nothing here can tell apart.
\ A node: an array of entries (tag 0), each a key and value (tag 0), a node (tag 1) or
\ empty (a scalar), or the keys and the values of one hash (tag 1).
defer node-each ( xt node -- xt )   \ xt ( cinfo -- )
: entry-each ( xt entry -- xt )
  dup scalar? if drop exit then
  dup obj-tag if 0 ctor-get node-each else 1 ctor-get over execute then ;
:noname ( xt node -- xt )
  dup obj-tag if 1 ctor-get [: ( xt cinfo -- xt ) over execute ;]
  else 0 ctor-get ['] entry-each then array-each ;
is node-each
lf-bridge set-current
: own-constants? ( kenv -- flag ) 0 ctor-get 2 cells ctor-get-uint8 0= ;
: own-constants-each ( xt kenv -- ) 0 ctor-get 1 ctor-get node-each drop ;
: settled-free ( -- ) st st-changed slab-free  st st-dropped slab-free  st /st erase ;
' settled-free context-teardown

\ ---- A slot's name as a Lean Name.
lf-bridge-private set-current
: last-of ( name id -- name' )
  dup lf-name-tier name-tag@ 2 =
  if lf-name-tier name-number@ cell-to-nat name-mk-num
  else lf-name-tier-text mk-string name-mk-str then ;
: lean-name ( id -- name ) recursive
  dup 0= if drop 0 box exit then dup lf-name-tier-prefix lean-name swap last-of ;
lf-bridge set-current
: slot-lean-name ( d -- name ) lf-input-name lean-name ;
lf-bridge-private set-current

\ ---- One slot's constant.
: in-final ( name -- cinfo | 0 )   \ name consumed
  st st-kenv @ counted swap environment-find option-held ;
: own-same? ( cinfo final -- flag )
  2dup = if 2drop true exit then ['] expr-eqv same? ;
: library-same? ( final -- flag ) dup cl-written? swap ks-inserted? 0= and ;
: same-in? ( d final -- flag )   \ d is a library's or has an owner (accepted-slot?)
  over ks-library? if nip library-same? else swap ks-owner swap own-same? then ;
\ The cell of slot d's step, and the slot found there; the first one found stays.
: step-cell ( d slab -- a-addr ) swap lf-env-first-of swap slab-at ;
: found-under ( d slab -- d2 | -1 ) step-cell @ 1- ;
: found! ( d2 d slab -- ) step-cell swap 1+ swap cell-first! ;
: passed-on ( d d2 slab -- ) {: d d2 slab :}
  d2 slab found-under dup 0< if drop else d slab found! then ;
: own-state ( d -- state )
  dup slot-lean-name in-final ?dup 0= if drop state-dropped exit then
  same-in? if state-same else state-changed then ;
: asked? ( d -- flag ) ks-library? 0= st st-imports @ or ;
\ In a `module` file: an import the file cannot see, whose name it gives to another.
: other-there? ( name final -- flag )
  swap mp-find if same-theorem? 0= else drop true then ;
: file's-own ( name -- cinfo | 0 ) dup home 0< if counted in-final else drop 0 then ;
: shadowed? ( d -- flag )
  slot-lean-name {: n :}  n file's-own dup if n swap other-there? then  n dec ;
: slot-state ( d -- state )
  dup asked? if own-state exit then
  shadowed? if state-changed else state-same then ;
: settled! ( d state -- ) case
    state-changed of dup st st-changed found! endof
    state-dropped of dup st st-dropped found! endof nip endcase ;
: accepted-slot? ( d -- flag ) dup ks-library? swap ks-owner 0<> or ;

\ ---- What it rests on: a slot uses only slots of earlier steps and of its own.
: from-use ( d d2 -- d )
  2dup st st-changed passed-on  2dup st st-dropped passed-on  drop ;
: settle-one ( d -- )
  dup accepted-slot? 0= if drop exit then
  dup dup st st-xt @ execute settled!  dup ['] from-use ks-deps drop ;
: st-slab ( slab -- ) lf-input-count swap cells-zeroed ;
lf-bridge set-current
: settle-by ( xt -- )
  st st-xt !  st st-changed st-slab  st st-dropped st-slab
  lf-input-count 0 ?do i settle-one loop ;
: settle ( kenv imports? -- )
  settled-free st st-imports ! st st-kenv !  ['] slot-state settle-by ;
: changed-under ( d -- d2 | -1 ) st st-changed found-under ;
: dropped-under ( d -- d2 | -1 ) st st-dropped found-under ;
bridge-close
base !
