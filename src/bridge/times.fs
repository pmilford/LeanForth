\ Where the time of bin/leanforth elab goes (docs/user/ELAB.md, --times): a stopwatch
\ (lib/stopwatch.fs) with a part for the seeds, the imports, Lean's code, and, for each of
\ the two checks of a file, the imported constants and the file's own. Untrusted, and only
\ ever written here: no word of the kernel, the session or the report's verdicts reads it.
\
\ Words (lf-bridge):
\   times-on ( -- )  the clocks started, in part-rest; without it the words below only run
\       their xt, and no clock is read
\   during ( i*x xt part -- j*x )  xt run in a part: part-seeds, part-imports, part-lean
\   during-imported ( i*x xt -- j*x )  xt run in part-imported, of the check going on
\   during-own ( i*x xt -- j*x )  and in part-own
\   times-second ( -- )  the second check begins (bridge/recheck.fs's)
\   times-lap ( -- )  the time up to now charged; times-part ( part -- cpu wall )
\       microseconds charged so far; times? ( -- flag )
\ A second stopwatch divides the steps of the kernel's session (bridge/session.fs), for
\ bridge/library-session.fs's caller:
\   steps-on ( -- )  its clock started, in step-rest; without it step-in only runs its xt
\   step-in ( i*x xt part -- j*x )  xt run in a part: step-write (a step's records written
\       and fed), step-set (its visible set), step-check (the kernel's check)
\   step-time ( part -- cpu )  microseconds of processor time so far
\ A part's time leaves out what runs in another part inside it: Lean's code calls the
\ kernel, whose check of a declaration first asks for the imported constants.
\
\ State: two context records, tm and ts. Example:
\   times-on  ' seeds-loaded part-seeds during  times-lap  part-seeds times-part

base @ decimal
require ../lib/context.fs
require ../lib/stopwatch.fs
require ./words.fs

bridge-open
lf-bridge set-current
0 constant part-rest   1 constant part-seeds   2 constant part-imports
3 constant part-lean
4 constant part-imported   5 constant part-own   \ of the first check; the second's follow
8 constant #times-parts
lf-bridge-private set-current
begin-structure /tm
  field: tm-on              \ true: the clocks are read
  field: tm-check           \ added to a check's parts: 0, or 2 in the second
  #times-parts /stopwatch +field tm-watch
end-structure
/tm context-record: tm
: clocks-on ( tm -- )   \ from 0, in the first part (the rest)
  dup /tm erase  true over tm-on !  part-rest swap tm-watch sw-start ;
lf-bridge set-current
: times? ( -- flag ) tm tm-on @ ;
: times-on ( -- ) tm clocks-on ;
: during ( i*x xt part -- j*x ) times? if tm tm-watch sw-in else drop execute then ;
: during-check ( i*x xt part -- j*x ) tm tm-check @ + during ;
: during-imported ( i*x xt -- j*x ) part-imported during-check ;
: during-own ( i*x xt -- j*x ) part-own during-check ;
: times-second ( -- ) 2 tm tm-check ! ;
: times-lap ( -- ) tm tm-watch sw-lap ;
: times-part ( part -- cpu wall ) tm tm-watch sw-time ;
0 constant step-rest   1 constant step-write   2 constant step-set   3 constant step-check
lf-bridge-private set-current
/tm context-record: ts      \ the second watch: its parts are a step's
lf-bridge set-current
: steps-on ( -- ) ts clocks-on ;
: step-in ( i*x xt part -- j*x )
  ts tm-on @ if ts tm-watch sw-in else drop execute then ;
: step-time ( part -- cpu ) ts tm-watch dup sw-lap sw-time drop ;
bridge-close
base !
