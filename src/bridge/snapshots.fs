\ What Lean's front end keeps of a command that ran (Lean/Language/Basic.lean), as far as
\ more than one file asks: its snapshots, of which some come from tasks, and its messages.
\ Untrusted, as all that reads what the elaborator made.
\
\ Words (lf-bridge; every argument and result borrowed):
\   task-result ( snapshot-task -- x )   what the task of a Lean SnapshotTask came to; it
\       waits for the task
\   errors-in? ( log -- u8 )   an import: whether a Lean MessageLog has an error
\
\ Example, of a snapshot task t whose snapshot has its messages in its first field:
\   t task-result 0 ctor-get 1 ctor-get 0 ctor-get errors-in? if ." it failed" then
\
\ State: none.

base @ decimal
require ./words.fs
require ../rt/tasks.fs

bridge-open
import: errors-in? Lean.MessageLog.hasErrors ( log -- u8 )
lf-bridge set-current
: task-result ( snapshot-task -- x ) 3 ctor-get task-get ;
bridge-close
base !
