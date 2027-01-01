\ What Lean's elaborator took the names of a text for, held against what the reader took
\ them for (docs/design/LEANFORTH_TEXT.md, "What can change the meaning"). Untrusted: it
\ decides which text is refused, never what is proved.
\
\ Lean records where each name in its source was bound and what it stands for (its info
\ trees: a TermInfo with the syntax, the term, and whether the name is bound there). The
\ reader knows the same of its own reading: local+ of read.fs notes each name that a word
\ of the text binds, and piece-local for which of them a name further on stands. Lean has
\ it otherwise where a name that the text binds, or that stands for one it bound, is
\   - a constant: struct[ field fast .. ] in an alternative, where a constructor fast is
\     open;
\   - a variable that was there, by that name, before the word of the text that binds it:
\     h by-obtain[ << h >> ] of a value that has no such part leaves the older h. Lean's
\     own id of the variable tells this (older.fs), so each goal is asked about by
\     itself; one that Lean has at the binding name too is what the word gave:
\     h by-obtain[ h ]. Where a match takes apart what the type of a variable depends on,
\     Lean renews the variable under another id: the ids that it had are asked about too.
\ Each record is asked about by itself: Lean reads one name for several goals (behind
\ <;>) or alternatives (| p | q =>), and one that is otherwise is enough.
\ What Lean did not look at has no record, and is not refused: steps for a goal that is
\ not there, a quotation, the steps that a field has when none are given.
\
\   records-new ( -- )    at the beginning of a text: nothing noted
\   variables-noted ( -- )    the command that was read: each name of its variables
\   command-kept ( state -- )   Lean's Command.State behind that command (borrowed)
\   others-each ( i*x xt -- j*x )   at the end of the text, xt ( i*x a-addr -- j*x ) on
\       each name that Lean has otherwise, as they were read; none of a command in which
\       Lean found an error. It waits for the proofs that Lean still makes.
\   given-by ( a-addr -- a-addr' | 0 )   the record of the name that it stands for,
\       where a word of the text gave that one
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
require ./older.fs
require ./read.fs

bridge-open
import: errors-in? Lean.MessageLog.hasErrors ( log -- u8 )
text-open
lf-text set-current
begin-structure /seen
  field: seen-from       \ the name's first byte in the text
  field: seen-bound      \ where the name that it stands for was bound, its own place for
                         \ one that is bound there; -1: by no word of this text
  field: seen-word       \ where the word begins that binds it, -1: none promises it
  field: seen-some       \ true: a pattern p | q binds it in one of the two only
  field: seen-met        \ true: Lean has a variable there, in some goal
  field: seen-constant   \ the constant that Lean has there, a Name (borrowed), or 0
  field: seen-older      \ true: Lean has an older variable there
end-structure
lf-text-private set-current
begin-structure /recorded
  /memo +field rc-names    \ a name's first byte -> /seen
  field: rc-commands       \ of each command InfoState, messages, tasks: an Array (owned)
  field: rc-around         \ where the term or step begins in which the walk is, or -1
  field: rc-sought         \ the place of h.symm, whose h has not been met yet, or -1
end-structure
/recorded context-record: rc
lf-text set-current
: seen-of ( from -- a-addr | 0 ) 0 rc rc-names memo-at ;

lf-text-private set-current
\ ---- What the reader took the names for.
: seen-new ( from -- a-addr ) 0 rc rc-names memo-claim ?room  dup /seen erase ;
: seen+ ( bound word from -- )   \ unless it is there
  dup seen-of if drop 2drop exit then
  dup seen-new  tuck seen-from !  tuck seen-word !  seen-bound ! ;
: bound-entered ( k -- )
  nth-bound dup binding-home @ over binding-by @ 2 pick binding-from @ seen+
  dup binding-some @ swap binding-from @ seen-of seen-some ! ;
: variable-noted ( place -- )
  dup place-local @ ?dup 0= if drop exit then
  text-offset swap place-from @  -1 swap seen+ ;
lf-text set-current
: records-new ( -- )
  rc rc-names memo-free  1 /seen cell / rc rc-names memo-init ?room
  mk-empty-array rc rc-commands held! ;
: variables-noted ( -- )
  bound# 0 ?do i bound-entered loop  ['] variable-noted places-each
  0 box rc rc-commands held+ ;
\ Lean's Command.State (Lean/Elab/Command.lean), its fields by their order.
lf-text-private set-current
: state-log ( state -- log ) 1 ctor-get ;
: state-infos ( state -- infostate ) 8 ctor-get ;
: state-tasks ( state -- array ) 10 ctor-get ;
: kept-of-state ( state -- command )
  dup state-infos counted swap  dup state-log counted swap
  state-tasks counted  0 ctor-3 ;
lf-text set-current
\ (#guard_msgs runs a command inside its own: the last one kept is the whole.)
: command-kept ( state -- )
  rc rc-commands @ array-size 0= abort" Lean ran a command that nobody read"
  kept-of-state  rc rc-commands cell-take
  dup array-size 1- rot array-uset  rc rc-commands ! ;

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
: binds-there? ( a-addr -- flag ) dup seen-bound @ swap seen-from @ = ;
\ (Behind h by-clear the name has the place of that h, which binds nothing.)
: whose ( a-addr -- a-addr' | 0 )   \ the name it stands for, where this text binds it
  seen-bound @ seen-of dup if dup binds-there? 0= if drop 0 then then ;
: info-syntax ( info -- stx ) 0 ctor-get 1 ctor-get ;
: info-head ( info -- leaf | box0 )
  info-syntax ['] any-leaf first-leaf ?dup 0= if 0 box then ;
: binder? ( terminfo -- flag ) 4 cells ctor-get-uint8 0<> ;
\ A name alone; where one is bound Lean can have the whole declaration, NAME first.
: name-syntax ( terminfo -- stx ) dup binder? if info-head else info-syntax then ;
: name-place ( stx -- from true | false )
  dup scalar? 0= if dup ident? if leaf-place if true else drop false then exit then then
  drop false ;
: term-head ( terminfo -- expr )   \ behind arguments and notes
  3 ctor-get dup scalar? 0= if peeled-spine drop then ;
: single-name? ( stx -- flag )
  2 ctor-get dup scalar? if drop true else 0 ctor-get scalar? then ;
\ (A function's own name is a constant where it is bound.)
: constant-met ( terminfo expr from -- )
  seen-of  rot binder? 0= over whose and
  if swap const-name swap seen-constant ! else 2drop then ;
: variable-seen ( terminfo fvar from -- ) dup seen-of seen-met on  variable-met ;
: term-met ( terminfo expr from -- )
  over scalar? if 2drop drop exit then
  over expr-kind k-fvar = if variable-seen exit then
  over expr-kind k-const = if constant-met else 2drop drop then ;
: name-seen ( terminfo -- stx from true | false )   \ the reader took it for a variable
  name-syntax dup name-place if dup seen-of if true exit then drop then drop false ;
: h-found ( from -- ) rc rc-sought @ = if -1 rc rc-sought ! then ;
: term-recorded ( terminfo -- )
  dup name-seen 0= if drop exit then  swap single-name? 0= if 2drop exit then
  dup h-found  over term-head swap term-met ;
: info-begins ( info -- from | -1 )
  info-head dup scalar? if drop -1 exit then  leaf-place 0= if drop -1 then ;
\ (What Lean's own steps say of a part, `| refl =>` or `case h =>`, they say of a node
\ without a kind, null, and when its names are given: no context before them.)
: whole-step? ( info -- flag ) info-syntax s" null" kind-is? 0= ;
: goes-around? ( from -- flag ) rc rc-around @ = ;
\ (One in another that begins at the same byte can know names that the word gave.)
: context-recorded ( info -- )
  dup 0 ctor-get dup whole-step? if info-begins else drop -1 then
  dup 0< over goes-around? or if 2drop exit then
  dup rc rc-around !  context-met ;
0 constant of-tactic   1 constant of-term   11 constant of-renewal
: work-recorded ( info -- )   \ of a step or a term
  dup context-recorded  dup obj-tag of-term = if 0 ctor-get term-recorded else drop then ;
: info-recorded ( info -- )
  dup obj-tag of-renewal = if 0 ctor-get renewal-met exit then
  dup obj-tag of-term > if drop else work-recorded then ;
defer tree-recorded ( infotree -- )
: trees-recorded ( parray -- ) ['] tree-recorded swap lean-array-each ;
: parts-recorded ( node -- )
  rc rc-around @ swap
  dup 0 ctor-get info-recorded  1 ctor-get trees-recorded  rc rc-around ! ;
\ h.symm, a name of two parts: Lean has the variable h below it, as a name by itself. If
\ it has none there, the whole is a constant's name.
: whole-name ( info -- from true | false )
  dup obj-tag of-term <> if drop false exit then
  0 ctor-get name-seen if swap single-name? if drop false else true then else false then ;
: none-below ( node from -- )   \ its constant is the whole name's
  swap 0 ctor-get 0 ctor-get  dup term-head rot term-met ;
: found-below ( from sought -- sought' )   \ for the same name around it too; -1: none
  tuck = if drop -1 then ;
: h-below? ( node from -- flag )
  dup rc rc-sought !  swap parts-recorded  rc rc-sought @ <> ;
: whole-recorded ( node from -- )
  rc rc-sought @ >r  2dup h-below?
  if nip else none-below -1 then  r> found-below  rc rc-sought ! ;
: node-recorded ( node -- )
  dup 0 ctor-get whole-name if whole-recorded else parts-recorded then ;
\ A context around a tree, a node, or a hole, which one that is awaited fills.
:noname ( tree -- )
  dup obj-tag 0= if 1 ctor-get tree-recorded exit then
  dup obj-tag 1 = if node-recorded else drop then ; is tree-recorded
: awaited-recorded ( task -- ) task-get tree-recorded ;
: infos-recorded ( infostate -- )
  older-new  -1 rc rc-around !  -1 rc rc-sought !
  dup 2 ctor-get trees-recorded  1 ctor-get ['] awaited-recorded swap lean-map-each ;

\ ---- What Lean has otherwise.
lf-text set-current
: given-by ( a-addr -- a-addr' | 0 )   \ the name that it stands for, where a word gave it
  whose dup if dup seen-word @ 0< if drop 0 then then ;
lf-text-private set-current
\ h of [ h | h' ] is given in the first goal; in the second it is an older one, rightly.
: of-one-goal? ( a-addr -- flag ) dup seen-some @ swap seen-met @ and ;
: at-name? ( met a-addr -- flag ) seen-from @ met-at? ;
: before-word? ( met a-addr -- flag ) seen-word @ there-before? ;
\ Of the ids that a variable had, the newest first, one that Lean has at the name too is
\ what the word gave; one that was there before the word is an older variable's.
: older-by-id? ( met a-addr -- flag )
  renewals# 1+ 0 ?do
    2dup at-name? ?leave  2dup before-word? if 2drop true unloop exit then
    over earlier-id? 0= ?leave
  loop 2drop false ;
: older? ( met a-addr -- flag )   \ than the word that gave the name, and not the name's
  dup of-one-goal? if 2drop false else older-by-id? then ;
: met-judged ( met -- )
  dup met-from @ seen-of  tuck given-by dup if older? else nip then
  if true swap seen-older ! else drop then ;
: command-judged ( command -- )
  dup clean? if 0 ctor-get infos-recorded  ['] met-judged met-each  older-free
  else drop then ;
: otherwise? ( a-addr -- flag ) dup seen-constant @ swap seen-older @ or 0<> ;
: if-otherwise ( i*x xt a-addr -- j*x xt )
  dup otherwise? if item-given else drop then ;
lf-text set-current
: others-each ( i*x xt -- j*x )
  rc rc-commands @ ['] command-judged array-each
  ['] if-otherwise rc rc-names memo-each drop ;
text-close
bridge-close
base !   \ the BASE this file was loaded with
