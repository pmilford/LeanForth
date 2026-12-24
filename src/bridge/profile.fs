\ lean_profileit (library/time_task.cpp 85-90; part P3a of
\ docs/design/TRANSLATION_ROUTE.md, docs/development/BRIDGE.md), as a runtime word of
\ lf-rt. Untrusted.
\
\ profileit ( category opts fn decl -- r ) is Lean.profileit: fn applied to Unit, as
\ Lean's does when the option `profiler` is off (its default), read by Lean's own code
\ through the export lean_get_profiler. The category "import", which Lean's importModules
\ alone gives, is a part of its own for elab --times (times.fs). With `profiler` on, Lean
\ also prints how long fn
\ took and adds it to the category's total (time_task); that report is not written here,
\ so it is an internal panic, not a run without it. category and opts are borrowed, fn
\ and decl owned.
\
\ after-import ( xt -- )  xt ( r -- ) is run once, on what the next import gives (an
\ Except, borrowed), not on one made inside it. A file's own import, which its text asks
\ for, is the first of its run, and ends before the file's first command.
\
\ State: one context record, pf: the xt that waits. Example, the seeds of
\ Lean loaded, OPTS an Options and F a closure of one argument:
\   s" x" mk-string OPTS F 0 box profileit   \ F's value at Unit

base @ decimal
require ../lib/bounds.fs   \ cell-take
require ../lib/context.fs
require ./words.fs
require ./times.fs
require ../rt/closure.fs
require ../rt/string.fs

bridge-open
import: get-profiler _private.Lean.Util.Profile.0.Lean.get_profiler   ( opts -- u8 )
lf-bridge-private set-current
\ The option `profiler` of opts (borrowed; the export owns its argument).
: profiler? ( opts -- flag ) dup inc get-profiler ;
: unsupported ( -- )
  s" profileit: the profiler's report is not written yet" internal-panic ;
: import? ( category -- flag ) string-text s" import" compare 0= ;
begin-structure /pf
  field: pf-then            \ what waits for the next import, or 0
end-structure
/pf context-record: pf
\ (Taken before the import runs: one made inside it finds nothing.)
: import-run ( fn -- r )
  pf pf-then cell-take swap apply-unit  swap ?dup if over swap execute then ;
lf-bridge set-current
: after-import ( xt -- ) pf pf-then ! ;
lf-rt set-current
: profileit ( category opts fn decl -- r )
  dec swap profiler? if unsupported then
  swap import? if ['] import-run part-imports during else apply-unit then ;
bridge-close
base !
