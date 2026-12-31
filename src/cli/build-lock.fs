\ The folder that a build writes to, held for one build at a time (ADR 0025, W10), and
\ known as one that a build made. Its file .lock is both: the system's lock on it is had
\ from before anything there is read until the process ends, however that ends, and its
\ text says whose folder it is. A folder that holds anything but was not made by a build,
\ a toolchain say, is refused before anything is made there.
\
\ Words (lf-bridge-private, for cli/build.fs):
\   lock-taken ( s -- 0 | c-addr u )  the folder s (a String, its real path, borrowed)
\       held by this process; else why not, and nothing is held
\   lock-held? ( -- flag )  it is, and .lock is still the file that was locked
\   lock-shut ( -- )  let go; in a copy of the process, its own descriptor closed, for one
\       that lives on would hold the folder. (lib/copies.fs closes what a copy does not
\       need, that descriptor too: this keeps its number from standing for another file)
\ Example (cli/build.fs):  folder-string lock-taken ?dup if type then
\ State: one context record, lk.

base @ decimal
require ../lib/folders.fs
require ../lib/process.fs
require ./elab-all.fs

bridge-open
lf-bridge-private set-current
begin-structure /lk
  field: lk-fd                 \ 1 + the descriptor, or 0
  field: lk-name               \ the lock's path, a String
end-structure
/lk context-record: lk
: lock-shut ( -- ) lk lk-fd cell-take ?dup if 1- fd-close then ;
: lock-free ( -- ) lock-shut lk lk-name held-go ;
' lock-free context-teardown
: lock-file ( -- c-addr u ) lk lk-name @ string-text ;
: lock-held? ( -- flag )
  lk lk-fd @ ?dup if 1- lock-file rot lock-stands? else false then ;
: lock-mark ( -- c-addr u ) s\" leanforth build folder 0.1\n" ;

\ ---- Whose folder it is.
: not-lock? ( c-addr u -- flag ) s" .lock" compare 0<> ;
: others-in? ( s -- flag )   \ (one that cannot be read may hold anything)
  ['] not-lock? swap string-text ['] folder-any? catches? if 2drop drop true then ;
: lock-text= ( c-addr u -- flag )   \ .lock is a plain file with that text
  lock-file file-slurped 0= if 2drop false exit then
  {: a u :}  a u compare 0=  a free drop ;
: lock-marked? ( -- flag ) lock-mark lock-text= ;
: lock-marked-now? ( -- flag ) lock-mark lk lk-fd @ 1- fd-write-all ;
: foreign ( -- c-addr u ) s" it holds something, and no build made it" ;
: ?ours ( s -- 0 | c-addr u )
  lock-marked? if drop 0 exit then  others-in? if foreign exit then
  s" " lock-text= 0= if foreign exit then
  lock-marked-now? if 0 else s" its file .lock cannot be written" then ;
: unlocked-why ( errno -- c-addr u )
  errno-busy = if s" another build is at work there"
  else s" its file .lock cannot be locked" then ;
: lock-got ( s -- 0 | c-addr u )
  lock-file file-locked ?dup if nip unlocked-why exit then  1+ lk lk-fd !
  ?ours dup if exit then
  lock-held? 0= if drop s" its file .lock was replaced" then ;
: lock-taken ( s -- 0 | c-addr u )
  lock-free  dup string-text msg-new s" /.lock" msg+ lk lk-name !
  lock-marked? 0= if dup others-in? if drop foreign exit then then
  lock-got  dup if lock-shut then ;
bridge-close
base !
