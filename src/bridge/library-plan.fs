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
\   library-taken# ( -- n )  the constants it has accepted, those of the base with them
\   library-doubles ( day after -- )  before the first plan, when rows of proofs checked
\       before are used (kept.fs): of each theorem that two modules prove otherwise the
\       proofs without a row checked, each proof in a session of its own, and their rows
\       put. (A file may use rows only when all have one.) after as for library-plan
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
  field: lp-round           \ library-doubles: which proof of a theorem of several
end-structure
/lp context-record: lp
lf-bridge set-current
: library-refused# ( -- n ) lp lp-refused @ ;
: library-taken# ( -- n ) ks-accepted# ;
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
\ (What the imports do not have is the module's own.)
: plan-mine? ( name -- flag ) mp-find if drop false else true then ;

: view-made ( md -- flag )
  lp lp-clashes nmap-free  ['] file-of ['] 2drop ['] two-constants mp-view-again
  md-imports mp-view ;
: in-view? ( c-addr u -- flag ) dotted dup mp-find dup if nip then swap dec ;
\ (Over the small base of a file without them no other file could go on.)
: begun-over? ( -- flag )
  ['] plan-finds ['] ks-library? ['] plan-mine? ks-over!  ['] kept-proof? ks-stated!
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

\ ---- The proofs of theorems of several. In round j each such name means its j-th.
lf-bridge-private set-current
: place-nth ( places|0 j -- place | 0 )
  begin over 0= if 2drop 0 exit then  over scalar? if 2drop 0 exit then
  dup while 1- swap tl swap repeat  drop hd ;
: in-round ( name -- place | 0 ) places-of lp lp-round @ place-nth ;
: of-doubles? ( name -- flag ) vw vw-proofs @ named-in? ;
: round-finds ( name -- cinfo | 0 )
  dup of-doubles? if dup in-round ?dup if nip placed exit then then  mp-found ;
: lacks-proof? ( name -- flag ) in-round dup if place-row 0= then ;
: round-lacks? ( -- flag )
  vw vw-proofs @ [: ( name -- name|0 ) dup lacks-proof? 0= if drop 0 then ;]
  array-first 0<> ;
: proof-asked ( name -- )
  library-broken? if drop exit then
  dup lacks-proof? if ks-dump cl-ok? 0= if cl-again then else drop then ;
: round-made ( day -- )
  ['] round-finds ['] ks-library? ['] plan-mine? ks-over!  ['] kept-proof? ks-stated!
  0 ks-enter ok? if
    after-set  vw vw-proofs @ ['] proof-asked array-each  rows-checked rows-taken
  else drop then  ks-close ;
: more-rounds? ( -- flag )   \ a name has a proof of this number
  vw vw-proofs @ [: ( name -- name|0 ) dup in-round 0= if drop 0 then ;]
  array-first 0<> ;
: rounds-made ( day -- true )
  0 lp lp-round !  begin more-rounds? while
    round-lacks? if dup round-made then  1 lp lp-round +! repeat  drop true ;
lf-bridge set-current
\ (Where two modules have two constants of one name no file uses rows.)
: library-doubles ( day after -- )
  kept-on? 0= library-broken? or  vw vw-odd @ array-size 0<> or if 2drop exit then
  lp lp-after !  ['] rounds-made planned-by drop ;
bridge-close
base !
