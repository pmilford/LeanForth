\ The library checked once for the files of a run (ADR 0025, "Stage B", B-b, B-d): in the
\ process that has one index of all the modules those files import (module-view.fs), the
\ constants that a file will need are checked before the file's own check asks for them,
\ in one session of the kernel that goes on from file to file. Which they are is read from
\ the module that Lean built of the file: all that its constants use of its imports. A
\ guess, no more: what the file's check then finds missing it checks itself. No code of a
\ module is run, and nothing that a file's code wrote is read.
\ On the trust boundary as library-session.fs is: only the kernel accepts a constant,
\ over what one file's imports, or one module's, have under each name. Whether another
\ file's imports have the same is asked for every slot by that file's check
\ (units-check.fs).
\
\ Words (lf-bridge), after mp-index-all:
\   library-plan ( md after -- flag )  what the constants of a module's data md (borrowed,
\       for as long as the index) use of its imports, checked; after ( -- ), or 0, is run
\       after each step, when a copy of the process may be made. False: nothing was
\       checked for it: its imports cannot be in a view, or have no Eq and quotient of
\       Lean's to begin the session over
\       What after throws is the caller's own and is thrown on, and so is Ctrl-C, also one
\       that came in a check of the kernel; any other throw, as when memory is short, is
\       caught here: false, and the library is broken
\   library-broken? ( -- flag )  a check or a plan threw: nothing more is checked in this
\       process, nor may a copy made from now on go on from it
\   library-refused# ( -- n )  how often something needed was not taken into the library
\       (refused, or two modules' constants of one name)
\   library-taken# ( -- n )  the constants it has accepted, those of the base with them;
\       library-stated# ( -- n )  those of them that are theorems given by their statement,
\       whose proof was checked before (kept.fs)
\   library-session-left ( -- )  library-left, but the index stays
\   library-close ( -- )  the session closed, the index let go
\   library-left ( -- )  the same in a copy of the process that ends soon: nothing of
\       either can be found or used any more, but the memory stays taken. (To let go of
\       each of the hundred thousands of objects would first copy the memory it is in.)
\
\ Example (cli/elab-all.fs):  number md@ ' copies-looked library-plan drop
\
\ State: one context record, lp, and those of session.fs and module-view.fs.

base @ decimal
require ./module-view.fs
require ./kept.fs
require ./recheck.fs

bridge-open
lf-bridge-private set-current
begin-structure /lp
  /memo +field lp-clashes   \ a name that the view has two constants of -> box 1
  field: lp-refused
  field: lp-after           \ library-plan's after, while it runs
  field: lp-thrown          \ what that threw, or 0
  field: lp-fault           \ true: a plan threw
end-structure
/lp context-record: lp
lf-bridge set-current
: library-refused# ( -- n ) lp lp-refused @ ;
: library-taken# ( -- n ) ks-accepted# ;
: library-stated# ( -- n )
  0 kss-open? if lf-input-count [: ( d -- flag )
    dup ks-stated? swap ks-accepted? and ;] count-index then ;
: library-broken? ( -- flag )
  lp lp-fault @ if true exit then  kss-open? if kss-ready? 0= else lf-env-spent? then ;
: library-close ( -- )
  ks-close 0 0 0 ks-over! mp-view-free mp-free  lp lp-clashes nmap-free  lp /lp erase ;
' library-close context-teardown
: library-left ( -- ) ks-left mp-view-left  lp lp-clashes /memo erase  library-close ;
: library-session-left ( -- ) ks-left ks-close  0 0 0 ks-over! ;

lf-bridge-private set-current
\ ---- What a name means in the view: the object that has a slot already, if the view has
\ it, so that no equal theorem is checked beside it.
: two-constants ( name number -- ) drop 1 box swap lp lp-clashes nmap! ;
: this-one ( cinfo flag cinfo' place -- cinfo flag' ) drop 2 pick = or ;
: slotted ( name -- cinfo | 0 )
  dup ks-library-of dup 0= if nip exit then
  false rot ['] this-one mp-seen-each 0= if drop 0 then ;
: two-refused ( name -- 0 )
  two-of s" this run's library" msg+ outcome-unsupported cl-refuse 0 ;
: plan-finds ( name -- cinfo | 0 )
  dup lp lp-clashes nmap@ if drop two-refused exit then
  dup slotted ?dup if nip exit then  mp-found ;

: view-made ( md -- flag )
  lp lp-clashes nmap-free  ['] file-of ['] 2drop ['] two-constants mp-view-again
  md-imports mp-view ;
: in-view? ( c-addr u -- flag ) dotted dup mp-find dup if nip then swap dec ;
\ (Over the small base of a file without them no other file could go on.)
: begun-over? ( -- flag )
  \ (What the imports do not have is the module's own.)
  ['] plan-finds ['] ks-library? ['] mp-lacks? ks-over!  ['] kept-proof? ks-stated!
  0 ks-enter ok?  ks-own-base? 0= and ;
: session-begun? ( -- flag )
  kss-open? if true exit then
  s" Eq" in-view? s" Quot" in-view? and 0= if false exit then
  begun-over? dup 0= if ks-close then ;
: needs-checked ( cinfo -- )
  library-broken? if drop exit then
  term-needs  cl-ok? 0= if 1 lp lp-refused +! cl-again then ;
\ (What the caller's word throws ends the plan, and is told apart from a fault of it.)
: after-step ( -- ) lp lp-after @ catch dup lp lp-thrown !  throw ;
: after-set ( -- ) lp lp-after @ if ['] after-step else 0 then ks-after! ;
: plan-made ( md -- flag )
  dup view-made if session-begun? else false then 0= if drop false exit then
  after-set  md-constants ['] needs-checked array-each  true ;
\ (Ctrl-C, which Gforth throws, is the user's, and no fault either. In a check of the
\ kernel it is noted as what the check threw, which breaks the session.)
-28 constant user-interrupt
: not-ours? ( code -- flag ) user-interrupt =  lp lp-thrown @ 0<> or ;
: plan-threw ( code -- false )
  dup not-ours? if throw then drop  true lp lp-fault !  false ;
: check-stopped? ( -- flag )
  library-broken?  ks-code lf-diag-publisher-fault = and
  ks-numbers nip user-interrupt = and ;
: planned-by ( x xt -- flag )   \ xt ( x -- flag )
  0 lp lp-thrown !  catch ?dup if nip plan-threw then  0 ks-after!
  check-stopped? if user-interrupt throw then ;
lf-bridge set-current
: library-plan ( md after -- flag )
  library-broken? if 2drop false exit then
  lp lp-after !  ['] plan-made planned-by ;

bridge-close
base !
