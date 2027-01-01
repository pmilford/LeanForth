\ What Lean's elaborator took the names of a text for, held against what the reader took
\ them for (docs/design/LEANFORTH_TEXT.md, "What can change the meaning"). Untrusted: it
\ decides which text is refused, never what is proved.
\
\ Lean records where each name in its source was bound and what it stands for (its info
\ trees: a TermInfo with the syntax, the term, and whether the name is bound there). The
\ reader knows the same of its own reading: local+ of read.fs notes each name that a word
\ of the text binds, and piece-local for which of them a name further on stands. Lean has
\ it otherwise where
\   - a name that the text binds, or that stands for one it bound, is a constant for Lean:
\     struct[ field fast .. ] in an alternative, where a constructor fast is open;
\   - Lean gave a bound name to nothing, and yet has a variable where the text uses it, so
\     an older one of that name: h by-obtain[ << h >> ] of a value that has no such part.
\     Where the text knows of no older one, only the new one can be meant: some steps
\     bind a name and do not say so to Lean.
\ What Lean did not look at has no record, and is not refused: steps for a goal that is
\ not there, a quotation, the steps that a field has when none are given.
\
\   records-new ( -- )    at the beginning of a text: nothing noted
\   variables-noted ( -- )    the command that was read: each name of its variables
\   command-kept ( state -- )   Lean's Command.State behind that command (borrowed)
\   others-each ( i*x xt -- j*x )   at the end of the text, xt ( i*x a-addr -- j*x ) on
\       each name that Lean has otherwise, as they were read; none of a command in which
\       Lean found an error. It waits for the proofs that Lean still makes.
\   lost-name ( a-addr -- a-addr' | 0 )   the record of the name that it stands for, where
\       Lean gave that one to nothing
\   seen-from seen-bound seen-word seen-constant   the fields of such a record
\
\ Example:  records-new  .. variables-noted  .. state command-kept
\           [: seen-from @ . ;] others-each    \ prints the places
\
\ State: one record in the task's context, rc, for one text in a run.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ../lib/memo.fs
require ../rt/persistent.fs
require ./tree.fs
require ./read.fs

bridge-open
import: errors-in? Lean.MessageLog.hasErrors ( log -- u8 )
text-open
lf-text set-current
begin-structure /seen
  field: seen-from       \ the name's first byte in the text
  field: seen-bound      \ where the name that it stands for was bound, its own place for
                         \ one that is bound there; -1: by no word of this text
  field: seen-word       \ where the word begins that binds it, -1 where none does
  field: seen-over       \ not 0: a variable of that name was there when the word bound it
  field: seen-how        \ what Lean recorded there: the sum of the three below
  field: seen-constant   \ the constant's Name (borrowed), or 0
end-structure
1 constant as-variable   2 constant as-constant   4 constant as-binder
lf-text-private set-current
begin-structure /recorded
  /memo +field rc-names    \ a name's first byte -> /seen
  field: rc-commands       \ of each command InfoState, messages, tasks: an Array (owned)
end-structure
/recorded context-record: rc
lf-text set-current
: seen-of ( from -- a-addr | 0 ) 0 rc rc-names memo-at ;

lf-text-private set-current
\ ---- What the reader took the names for.
: seen-new ( from -- a-addr ) 0 rc rc-names memo-claim ?room  dup /seen erase ;
: seen+ ( over bound word from -- )   \ unless it is there
  dup seen-of if 2drop 2drop exit then
  dup seen-new  tuck seen-from !  tuck seen-word !  tuck seen-bound !  seen-over ! ;
: bound-entered ( k -- )
  nth-bound dup binding-over @ swap binding-places 2@ over seen+ ;
: variable-noted ( place -- )
  dup place-local @ ?dup 0= if drop exit then
  text-offset swap place-from @  false -rot -1 swap seen+ ;
lf-text set-current
: records-new ( -- )
  rc rc-names memo-free  1 /seen cell / rc rc-names memo-init ?room
  mk-empty-array rc rc-commands held! ;
: variables-noted ( -- )
  rd rd-bound slab-count 0 ?do i bound-entered loop  ['] variable-noted places-each
  0 box rc rc-commands held+ ;
\ (#guard_msgs runs a command inside its own: the last one kept is the whole.)
: command-kept ( state -- )
  dup 8 ctor-get counted  over 1 ctor-get counted  rot 10 ctor-get counted  0 ctor-3
  rc rc-commands cell-take dup array-size 1- rot array-uset rc rc-commands ! ;

\ ---- Whether Lean found no error in a command (Lean/Language/Basic.lean: a SnapshotTree
\ is a snapshot, whose second field has the messages, and the tasks of more trees).
lf-text-private set-current
defer task-clean? ( task -- flag )
: tasks-clean? ( array -- flag ) ['] task-clean? array-every? ;
:noname ( task -- flag )
  3 ctor-get task-get
  dup 0 ctor-get 1 ctor-get 0 ctor-get errors-in? if drop false exit then
  1 ctor-get tasks-clean? ; is task-clean?
: clean? ( command -- flag )
  dup scalar? if drop false exit then
  dup 1 ctor-get errors-in? if drop false else 2 ctor-get tasks-clean? then ;

\ ---- What Lean recorded (Lean/Elab/InfoTree/Types.lean; the fields by their order).
: behind-arguments ( expr -- expr' ) recursive   \ and behind notes: the head
  dup obj-tag 5 = if 0 ctor-get behind-arguments exit then
  dup obj-tag 10 = if 1 ctor-get behind-arguments then ;
: recorded+ ( bits a-addr -- ) tuck seen-how @ or swap seen-how ! ;
: constant-noted ( expr a-addr -- )
  as-constant over recorded+  swap 0 ctor-get swap seen-constant ! ;
: term-noted ( expr a-addr -- )
  over obj-tag 1 = if as-variable swap recorded+ drop exit then
  over obj-tag 4 = if constant-noted else 2drop then ;
: binder? ( terminfo -- flag ) 4 cells ctor-get-uint8 0<> ;
\ A name alone; where one is bound Lean can have the whole declaration, NAME first.
: info-syntax ( terminfo -- stx ) dup 0 ctor-get 1 ctor-get swap binder? if
  ['] any-leaf first-leaf ?dup 0= if 0 box then then ;
: name-place ( stx -- from true | false )
  dup scalar? 0= if dup ident? if leaf-place if true else drop false then exit then then
  drop false ;
: name-recorded ( terminfo -- a-addr | 0 )
  info-syntax name-place dup if drop seen-of then ;
: what-recorded ( terminfo a-addr -- )
  over binder? if as-binder over recorded+ then
  swap 3 ctor-get dup scalar? if 2drop else behind-arguments swap term-noted then ;
: term-recorded ( terminfo -- )
  dup name-recorded ?dup if what-recorded else drop then ;
defer tree-recorded ( infotree -- )
: trees-recorded ( parray -- ) ['] tree-recorded swap lean-array-each ;
: info-recorded ( info -- ) dup obj-tag 1 = if 0 ctor-get term-recorded else drop then ;
\ A context around a tree, a node, or a hole, which one that is awaited fills.
:noname ( tree -- )
  dup obj-tag 0= if 1 ctor-get tree-recorded exit then
  dup obj-tag 1 <> if drop exit then
  dup 0 ctor-get info-recorded  1 ctor-get trees-recorded ;
is tree-recorded
: awaited-recorded ( task -- ) task-get tree-recorded ;
: command-recorded ( command -- )
  dup clean? 0= if drop exit then
  0 ctor-get dup 2 ctor-get trees-recorded  1 ctor-get
  ['] awaited-recorded swap lean-map-each ;

\ ---- What Lean has otherwise.
\ (Of a Lean text each name is taken for one that it may bind: no word promises it.)
: promised? ( a-addr -- flag ) seen-bound @ dup 0< if drop true else seen-of 0<> then ;
: constant-there? ( a-addr -- flag )
  dup seen-how @ 7 and as-constant = if promised? else drop false then ;
\ (A variable of a pattern that Lean finds to be an older one, by the type of what is
\ matched, is a variable there and is not said to be bound.)
: unbound-there? ( a-addr -- flag )   \ given by a word, and by Lean not
  dup seen-word @ 0<  swap seen-how @ as-binder as-variable or and or 0= ;
lf-text set-current
: lost-name ( a-addr -- a-addr' | 0 )   \ the one it stands for, where Lean bound none
  seen-bound @ seen-of dup if dup unbound-there? 0= if drop 0 then then ;
lf-text-private set-current
: lost? ( a-addr -- flag )   \ Lean has a name there, and an older one can be meant
  dup seen-how @ if lost-name else drop 0 then  dup if seen-over @ 0<> then ;
: otherwise? ( a-addr -- flag ) dup constant-there? swap lost? or ;
: if-otherwise ( i*x xt a-addr -- j*x xt )
  dup otherwise? if over >r swap execute r> else drop then ;
lf-text set-current
: others-each ( i*x xt -- j*x )
  rc rc-commands @ ['] command-recorded array-each
  ['] if-otherwise rc rc-names memo-each drop ;
text-close
bridge-close
base !   \ the BASE this file was loaded with
