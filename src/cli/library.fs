\ check --olean MODULE --lean-path DIR --session [--constants N] (ADR 0025, slice 1;
\ docs/user/COMMAND_LINE.md, "A library in one session"): the constants of MODULE's module
\ files and of all it imports, checked one after another in one session of the kernel
\ (bridge/library-session.fs), with what it costs as the session grows. It prints
\   - a line at every 10,000 constants and at the end: the constants accepted, the steps,
\     the process's memory now, and for the steps since the line before the milliseconds
\     of processor time a step: its records written and fed, its visible set, the kernel's
\     check;
\   - "refused: NAME: why" for each constant not accepted, and why the run ended early;
\   - the largest growth of the memory during one constant, and which;
\   - "NAME; NOT PROVED: depends on AXIOM" for each constant that rests on an axiom
\     outside the allowlist (status 6 with --strict-axioms), as check says it;
\     (after the name of a second proof, whose it is: "(its proof in MODULE)");
\   - the totals: the constants the kernel accepted, those refused, the unsafe and partial
\     ones left out, the theorems of two modules and how many second proofs were checked;
\   - "PARTIAL: ..." when not every constant was gone through: why (--constants, or an
\     early end), how many of the modules read were not checked, and whether more come
\     after them;
\   - in place of the totals and of PARTIAL, an error and the code of a fault when the
\     counts do not add up to the constants met: then none of them can be believed.
\ Exit codes are check's; a check that throws ends the session, and the run, with 5.
\
\ State: one context record, ls. Loaded after cli/olean.fs, whose command it answers for
\ when --session is given.
base @ decimal
require ../bridge/library-session.fs
require ./olean.fs

bridge-open forth-wordlist set-current
10000 constant ls-every
begin-structure /ls
  field: ls-next                    \ the constants at the next line
  field: ls-steps                   \ the steps at the last line
  3 cells +field ls-times           \ and each part's time then, step-write to step-check
  field: ls-resident                \ the memory after the last constant, in bytes
  field: ls-jump                    \ the largest growth during one constant
  field: ls-jump-name               \ and its Name (borrowed from its module), or 0
end-structure
/ls context-record: ls
: ls-or0 ( u true | false -- u | 0 ) 0= if 0 then ;
: ls-resident@ ( -- u ) resident-bytes ls-or0 ;
: ls-name. ( name -- ) s" " msg-new swap msg-name+ dup string-text type dec ;

\ ---- The lines: numbers in columns; a part's milliseconds a step, with one decimal.
: ls-since ( n a-addr -- n' ) dup @ >r over swap ! r> - ;
: ls-part. ( steps part -- )
  dup step-time swap 1- cells ls ls-times + ls-since swap 1 max 100 * / 10 .tenths ;
: ls-heads. ( -- )
  ."  constants     steps  memory MB  ms a step: written       set     check" cr ;
: ls-line. ( -- )
  cl-done n>decimal 10 type-right  ks-steps# n>decimal 10 type-right
  ls-resident@ 1000000 / n>decimal 11 type-right  14 spaces
  ks-steps# ls ls-steps ls-since
  step-check 1+ step-write do dup i ls-part. loop drop cr  stdout flush-file drop ;

\ ---- After each constant.
: ls-grown ( name -- )
  ls-resident@ ls ls-resident ls-since dup ls ls-jump @ >
  if ls ls-jump ! ls ls-jump-name ! else 2drop then ;
\ Why: the closure's reason, or the outcome with the kernel's diagnostic; and the constant
\ it is about, when that is another.
: ls-verdict. ( -- )
  cl-outcome outcome-text type  ks-code ?dup if ."  (" lf-diag-name type ." )" then ;
: ls-why. ( -- ) lib-why ?dup if string-text type else ls-verdict. then ;
: ls-over. ( name -- )
  cl-culprit ?dup 0= if drop exit then
  tuck name-eq if drop else ."  (it rests on " ls-name. ." )" then ;
: ls-refused. ( name -- )
  cl-outcome outcome>code cli-code!
  ." refused: " dup ls-name. ." : " ls-why. ls-over. cr ;
: ls-due ( -- )
  cl-done ls ls-next @ < if exit then ls-line.
  cl-done ls-every / 1+ ls-every * ls ls-next ! ;
: ls-enough? ( -- flag ) cli-constants dup 0<> swap cl-done > 0= and ;
: ls-each ( name flag -- )
  if ls-grown else ls-refused. then  ls-due  ls-enough? if lib-stop then ;

\ ---- The end.
: ls-unproved. ( d -- ) dup cli-name. cli-not-proved. cr ;
: ls-slot-axioms ( d -- )
  dup decl-outcome over decl-axioms 2dup not-proved? if 2 pick ls-unproved. then
  cli-tally-proved drop ;
: ls-slots-axioms ( -- )
  lf-input-count 0 ?do i ks-accepted? if i ls-slot-axioms then loop ;
\ (Slots that cannot be read are a fault: passed over, they would be told as proved.)
: ls-second-axioms ( name number d -- )
  {: n m d :}  d decl-outcome d decl-axioms  2dup not-proved? if
    n ls-name. ."  (its proof in " m mp-name@ ls-name. ." )" d cli-not-proved. cr then
  cli-tally-proved ;
: ls-axioms ( -- )
  ks-accepted# 0= if exit then
  lf-env-view ok? 0= if axioms-unread throw then
  ls-slots-axioms  ['] ls-second-axioms seconds-each  lf-env-clear ;
: ls-jump. ( -- )
  ls ls-jump-name @ ?dup if ." largest growth of memory at one constant: "
    ls ls-jump @ 1000000 / .decimal ."  MB, at " ls-name. cr then ;
\ A theorem met again with the first one's proof is that constant; another proof is
\ checked by itself.
: ls-twins. ( -- )
  mp-twins .decimal ."  theorems in two modules, " seconds-met# .decimal
  ."  with another proof there: " seconds-judged# seconds-refused# - .decimal
  ."  accepted, " seconds-refused# .decimal ."  refused" ;
: ls-totals. ( -- )
  ks-accepted# .decimal ."  constants of " mp-modules .decimal
  ."  modules accepted in one session, " lib-refused# .decimal ."  refused; "
  cli-not-proved @ .decimal ."  NOT PROVED (an axiom outside the allowlist); "
  ls-twins. cr  lib-left left. ;
\ What was not checked. (A run that was not stopped leaves one so only when it ended
\ early, with the reason and the code of that.)
: ls-cut. ( -- )
  lib-stopped? if ." stopped at --constants " cli-constants .decimal
  else ." ended early" then ;
: ls-unread. ( -- )
  lib-unread? if ." , and all that come after them, not read or not counted" then ;
: ls-seconds-left. ( -- )
  seconds-met# seconds-judged# - ?dup if ."  and " .decimal ."  second proofs" then ;
: ls-partial. ( -- )
  ." PARTIAL: " ls-cut. ." ; not checked: " lib-unchecked# .decimal
  ."  constants of the modules read" ls-seconds-left. ls-unread. cr ;
: ls-all? ( -- flag )
  lib-unchecked# 0= lib-unread? 0= and  seconds-met# seconds-judged# = and ;
: ls-unchecked ( -- ) ls-all? 0= if ls-partial. then ;
: ls-unbalanced. ( -- )
  exit-fault cli-code!  ." error: internal fault: the counts do not add up: "
  ks-accepted# .decimal ."  accepted, " lib-refused# .decimal ."  refused, "
  lib-left left# .decimal ."  left out, " lib-unchecked# .decimal ."  not checked, of "
  lib-met# .decimal ."  constants met" cr ;
: ls-counts. ( -- ) lib-balanced? if ls-totals. ls-unchecked else ls-unbalanced. then ;
: ls-broken. ( -- )
  exit-fault cli-code!  ." error: a check failed inside; the session ended" cr ;
: ls-ended ( outcome -- )
  ks-steps# ls ls-steps @ <> if ls-line. then  ls-jump. ls-axioms ls-counts.
  lib-broken? if drop ls-broken. exit then
  dup ok? if drop exit then
  outcome>code cli-code!  ." error: module files: " ls-why. cr ;
: ls-begun ( -- )
  ls /ls erase  ls-every ls ls-next !  ls-resident@ ls ls-resident !  steps-on ;
: ls-run ( -- code )
  ls-begun ls-heads.  cli-olean cli-lean-path ['] ls-each lib-run ls-ended  lib-free
  cli-worst @ ;
\ (No reading of a check believes a module file, ADR 0039: were one to, nothing counts.)
: ?all-walked ( code -- code' )
  regions-believed# 0= if exit then  drop
  ." error: internal fault: a module file was not looked at; nothing counts" cr
  exit-fault dup cli-code! ;
:noname ( -- code )
  cli-session? if ls-run else olean-command then  ?all-walked ; is cli-olean-run
bridge-close
base !
