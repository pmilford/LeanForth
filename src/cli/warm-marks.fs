\ Which of the examples that a process has added are the file's now (bin/leanforth warm's
\ `after`; docs/adr/0035-warm.md). A process that goes on from an earlier text of the file
\ has in the kernel's session what every text added. A declaration with a name is the
\ file's when the final environment holds it. An `example` is in none, so for each one
\ added the command is noted that added it: Lean's front end has one Syntax object for a
\ command, and an unchanged command keeps it, with all that it came to. (Its proof can be
\ checked in a task of its own later: a task has the mark of the task that made it,
\ rt/tasks.fs.) A command that runs another (`#guard_msgs in`) is the one noted: the inner
\ one is no command of the text. An example is left out only when it is known to be an
\ earlier text's: what nobody knows of is told, and in a process of one text all is.
\ Untrusted, as all of this process.
\
\ Words (lf-bridge-private, for cli/warm-attempt.fs):
\   commands-marked ( -- )  Lean's function for a command replaced by one that notes the
\       command first; before the imports are bound
\   text-commands! ( snap -- )  what Lean makes of a text (an InitialSnapshot, borrowed,
\       and kept as long as this process lives, for a command is known by its address):
\       the examples of its commands are the file's from now on, and those of no other.
\       It is looked at when the first example is asked about, the text's tasks done: in
\       the copy that hands the text over, so once for a text
\   text-known? ( -- flag )  each of its commands has its Syntax: one with
\       `set_option internal.cmdlineSnapshots true` has not, and Lean cannot go on from it
\ State: one context record, mk.

base @ decimal
require ../lib/memo.fs
require ./elab.fs

bridge-open
lf-bridge-private set-current
begin-structure /mk
  field: mk-process         \ Lean's function that command-hook stands for
  /memo +field mk-added     \ an example's ConstantInfo -> the command that added it
  field: mk-text            \ the text's snapshot, or 0
  /memo +field mk-commands  \ its commands, empty until they are asked for
  /memo +field mk-earlier   \ those of the texts before it
end-structure
/mk context-record: mk
: mk-free ( -- )
  mk mk-added memo-free  mk mk-commands memo-free  mk mk-earlier memo-free
  mk /mk erase ;
' mk-free context-teardown

\ ---- The command that is run, and what it adds.
: command-hook ( stx cmds ctx ref w -- r )
  task-mark @ if mk mk-process @ execute exit then
  4 pick task-mark !  mk mk-process @ execute  0 task-mark ! ;
lf-il order+ lf-il-private order+
: lean-function ( c-addr u -- info )
  info-find dup 0= if
    drop s" the seeds lack Lean's front end" exit-malformed fail then ;
: commands-marked ( -- )
  s" Lean.Elab.Command.elabCommandTopLevel" lean-function
  ['] command-hook swap function-replaced mk mk-process ! ;
order- order-
: example-added ( infos -- )
  task-mark @ {: infos mark :}  mark 0= if exit then
  infos 0 array-uget-borrowed dup info-name example? 0= if drop exit then
  1 1 mk mk-added memo-once ?room  mark swap 0 mk mk-added memo! ?room ;
' example-added is step-shown

\ ---- The commands of a text (Lean/Language/Lean/Types.lean; the fields by their order,
\ the Syntax is the one at 1).
: task-result ( snapshot-task -- x ) 3 ctor-get task-get ;
: first-command ( snap -- command )   \ (there is one, where the header came)
  4 ctor-get 0 ctor-get 1 ctor-get task-result
  2 ctor-get 0 ctor-get 1 ctor-get task-result ;
: next-command ( command -- command' | 0 )
  4 ctor-get dup scalar? if drop 0 else 0 ctor-get task-result then ;
: command-each ( i*x snap xt -- j*x )   \ xt ( i*x command -- j*x )
  swap first-command {: xt c :}
  begin c xt execute  c next-command dup to c 0= until ;
: command+ ( memo command -- memo )
  over {: m :}  true swap 1 ctor-get 0 m memo! ?room ;
: commands-into ( snap memo -- )
  {: m :}  1 1 m memo-once ?room  m swap ['] command+ command-each drop ;
: text-commands! ( snap -- )
  mk mk-text @ ?dup if mk mk-earlier commands-into then  counted mk mk-text ! ;
: text-known? ( -- flag )
  true mk mk-text @ [: ( flag command -- flag' ) 1 ctor-get scalar? 0= and ;]
  command-each ;
: commands-known ( -- )
  mk mk-commands memo-live? if mk mk-commands memo-count if exit then then
  mk mk-text @ mk mk-commands commands-into ;
: marked-in? ( mark memo -- flag )
  dup memo-live? 0= if 2drop false exit then  0 swap memo@ dup if nip then ;
: of-the-text? ( cinfo -- flag )
  0 mk mk-added memo@ 0= if true exit then  {: mark :}
  commands-known  mark mk mk-commands marked-in?  mark mk mk-earlier marked-in? 0= or ;
\ (One that no command added, or before there was a text: as in a process of one text.)
:noname ( cinfo -- flag )
  mk mk-added memo-live? mk mk-text @ 0<> and
  if of-the-text? else drop true then ; is example-stays?
bridge-close
base !
