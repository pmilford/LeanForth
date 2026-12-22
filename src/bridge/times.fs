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
\   times-part ( part -- cpu wall )  microseconds so far; times? ( -- flag )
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
\   times-on  ' seeds-loaded part-seeds during  part-seeds times-part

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
lf-bridge set-current
: times? ( -- flag ) tm tm-on @ ;
: times-on ( -- ) tm /tm erase  true tm tm-on !  part-rest tm tm-watch sw-start ;
: during ( i*x xt part -- j*x ) times? if tm tm-watch sw-in else drop execute then ;
: during-check ( i*x xt part -- j*x ) tm tm-check @ + during ;
: during-imported ( i*x xt -- j*x ) part-imported during-check ;
: during-own ( i*x xt -- j*x ) part-own during-check ;
: times-second ( -- ) 2 tm tm-check ! ;
: times-part ( part -- cpu wall ) tm tm-watch dup sw-lap sw-time ;
0 constant step-rest   1 constant step-write   2 constant step-set   3 constant step-check
lf-bridge-private set-current
begin-structure /ts
  field: ts-on              \ true: the clock is read
  4 /stopwatch +field ts-watch
end-structure
/ts context-record: ts
lf-bridge set-current
: steps-on ( -- ) ts /ts erase  true ts ts-on !  step-rest ts ts-watch sw-start ;
: step-in ( i*x xt part -- j*x )
  ts ts-on @ if ts ts-watch sw-in else drop execute then ;
: step-time ( part -- cpu ) ts ts-watch dup sw-lap sw-time drop ;
bridge-close
base !
