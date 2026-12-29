\ bin/leanforth warm, the half that runs code (docs/user/WARM.md; ADR 0035): a copy of the
\ clean process that has made the imports of a Lean file and waits (lib/helper.fs), and a
\ copy of that for each attempt, which goes on from there. Untrusted: whatever is said
\ here, cli/warm.fs has the declarations checked in a process that ran none of this.
\
\ How it goes on. Lean's front end (runFrontend) gives its text to
\ Lean.Language.Lean.process, with what an earlier text of the same file came to, if there
\ is one: Lean's own way for editors. Here that function is replaced by process-hook. In
\ the waiting process it runs the start file's header alone, keeps what that came to, and
\ never comes back: it answers questions. In the copy for an attempt the whole first half
\ of a check (elab.fs's elab-first-goes-on) is run over the attempt's text, and the hook
\ gives Lean the kept header. So positions, messages and options are Lean's for the new
\ text. With another header Lean would import again, without a word: that is asked before.
\
\ Words (lf-bridge-private, for cli/warm.fs):
\   attempts-helper ( -- helper )  the waiting process
\   attempts-ready ( run -- outcome )  first of all, with the run's number
\   attempts-begun ( k -- outcome )  made for item k of elab-all.fs, the start file, and
\       asked for its first answer (attempt-heard), a text of no use: it waits
\   attempt-asked ( ms seconds MB file-addr file-u c-addr u -- outcome )  an attempt with
\       that text, told of by that file name; ms: the most for giving it over
\   attempt-heard ( ms -- c-addr u true | false )  what became of it, for
\   heard-parts ( c-addr u -- flag )  which takes it apart into the record ap: ap-status,
\       ap-spent, ap-own, ap-printed ( -- c-addr u ), ap-units ( -- c-addr u )
\   other-header ( -- c-addr u )  what ap-units is for an attempt with another header
\ State: two context records, wa and ap.

base @ decimal
require ../lib/helper.fs
require ./elab-all.fs
require ./text.fs

bridge-open
import: stx-equal? Lean.Syntax.eqWithInfo
import: untrailed Lean.Syntax.unsetTrailing
import: final-state Lean.Language.Lean.waitForFinalCmdState?
lf-bridge-private set-current
begin-structure /wa
  /helper +field wa-helper
  field: wa-asks            \ true: wa-helper was begun
  field: wa-serves          \ true: wa-copies was
  field: wa-process         \ Lean's function that the hook stands for
  field: wa-snap            \ what the header came to, or 0
  field: wa-start           \ the start file's header, a String
  /copies +field wa-copies  \ of the waiting process: the attempt's
  /slab +field wa-text      \ a question or an answer being made
  2 cells +field wa-file    \ of a question: the file's name,
  2 cells +field wa-body    \ the attempt's text
end-structure
/wa context-record: wa
: wa-free ( -- )
  wa wa-asks @ if wa wa-helper helper-free then
  wa wa-serves @ if wa wa-copies copies-free then
  wa wa-text slab-free  wa wa-start held-go  wa /wa erase ;
' wa-free context-teardown
: attempts-helper ( -- helper ) wa wa-helper ;

\ ---- A line of numbers, and the texts that follow it.
: text-anew ( -- ) 1 wa wa-text units-anew ;
: msgs+ ( c-addr u -- ) wa wa-text slab-append ?room ;
: text-n+ ( n -- ) u>decimal msgs+ s"  " msgs+ ;
: text-line+ ( c-addr u -- ) msgs+ s\" \n" msgs+ ;
: n-taken ( c-addr u -- c-addr' u' n )
  2dup bl after-char 2swap bl before-char field-number 0= if 0 then ;

\ ---- The header: the start file's text up to where Lean's parser says it ends. (Lean
\ reads commands from there on: what else that file holds is not run.)
: header-end ( s -- n )
  {: s :}  s counted file-name 1 s string-text nip box input-context
  io-mk-world header-read exit-fault io-value {: r :}
  r 1 ctor-get 0 ctor-get 0 ctor-get unbox  r dec ;
: header-of ( s -- s' ) dup string-text drop swap header-end msg-new ;
\ Whether Lean takes the header of a text for the same: the same words at the same places.
: trimmed ( s -- stx ) header-syntax counted untrailed ;
: same-header? ( s -- flag ) trimmed wa wa-start @ trimmed stx-equal? 0<> ;

\ ---- In the copy for one attempt.
: other-header ( -- c-addr u ) s" the header is not that of the start file" ;
\ (A header that Lean's parser refuses is the attempt's own fault: Lean reports it.)
: goes-on? ( -- flag )
  file-text {: s :}  s ['] same-header? catch if drop true then ;
: attempt ( item slab -- )
  nip {: slab :}
  wa wa-file 2@ el el-file 2!  wa wa-body 2@ lossy el el-text !
  goes-on? if slab elab-first-goes-on else other-header slab slab-append ?room then ;

\ ---- In the waiting process.
: question-read ( c-addr u -- )
  2dup 10 before-char n-taken >r n-taken >r 2drop r> r> {: megabytes seconds :}
  megabytes 20 lshift seconds dup wa wa-copies copies-limits!
  10 after-char  2dup 10 before-char wa wa-file 2!  10 after-char wa wa-body 2! ;
\ Its message; or why there is none, and one more than the status of that.
: became ( copy -- c-addr u n )
  dup copy-message if rot drop 0 exit then  loss 1+ swap string-text rot ;
: answer-made ( copy -- )
  {: c :}  text-anew  c became text-n+  c copy-spent text-n+  c copy-own text-n+
  c copy-printed dup text-n+ s" " text-line+ msgs+  msgs+  c copy-done ;
: no-copy-made ( -- )
  text-anew  exit-limit 1+ text-n+  s" 0 0 0" text-line+
  s" the system refused to make a copy of the process" msgs+ ;
: question-answered ( c-addr u -- )
  question-read
  0 ['] attempt wa wa-copies copy-start ok? if wa wa-copies copies-next answer-made
  else no-copy-made then
  wa wa-text slab-data attempts-helper helper-reply drop ;
\ Does not come back. The first answer, to a question of no bytes, is that it waits.
: served ( -- )
  attempts-helper helper-question 0= if 0 process-end then 2drop
  1 1 wa wa-copies copies-init ok? dup wa wa-serves ! 0= if exit-fault process-end then
  s" waiting" attempts-helper helper-reply drop
  begin attempts-helper helper-question while question-answered repeat  0 process-end ;
\ None when it could not be imported: Lean reports that. (The other tasks that Lean began
\ for the header are run too: no copy could.)
: header-came? ( snap -- flag )
  counted final-state dup scalar? 0= swap dec  tasks-done tasks-idle? and ;
: header-kept ( snap -- snap )
  dup header-came? 0= if exit then
  dup wa wa-snap !  ['] served catch drop exit-fault process-end ;
: process-hook ( setup old ctx w -- snap )
  {: setup old ctx w :}
  setup  wa wa-snap @ ?dup if counted option-some else old then
  ctx w  wa wa-process @ execute  wa wa-snap @ 0= if header-kept then ;
lf-il order+ lf-il-private order+
: hooked ( -- )
  s" Lean.Language.Lean.process" info-find dup 0= if
    drop s" the seeds lack Lean's front end" exit-malformed fail then
  ['] process-hook swap function-replaced wa wa-process ! ;
order- order-
: warm-hook ( -- ) el el-warm @ if hooked then ;
:noname ( -- flag ) wa wa-snap @ 0<> ; is imports-made?
lf-il-private order+
' load-bind defer@ constant bound-before
\ (Before the imports are bound, which compiles the front end.)
:noname ( -- ) warm-hook bound-before execute ; is load-bind
order-

\ ---- In the clean process.
: attempts-ready ( run -- outcome )
  attempts-helper helper-init dup ok? if
    true wa wa-asks !  ['] set-up attempts-helper helper-setup! then ;
\ (With a `module` header Lean gives the attempt other parts of its imports than a check
\ of one file has: not tried yet.)
: module-start ( -- c-addr u ) s" the start file has a `module` header" ;
: start-first ( k slab -- )   \ of the start file its header alone
  {: k slab :}  k item {: it :}  it it-file @ string-text el el-file 2!
  it it-text @ module-header? if module-start slab slab-append ?room exit then
  it it-text @ header-of dup counted wa wa-start !  it it-text !  k slab first-copy ;
1000 constant start-ask-ms
: attempts-begun ( k -- outcome )
  0 wa wa-snap !  ?at-rest  ['] start-first attempts-helper helper-start ?dup if exit then
  start-ask-ms s" " attempts-helper helper-ask ;
: attempt-asked ( ms seconds megabytes file-addr file-u c-addr u -- outcome )
  {: s mb f n a u :}  text-anew  s text-n+ mb text-n+ s" " text-line+
  f n text-line+  a u msgs+  wa wa-text slab-data attempts-helper helper-ask ;
: attempt-heard ( ms -- c-addr u true | false ) attempts-helper helper-answer ;
begin-structure /ap
  field: ap-status          \ 0: there are units; else 1 + the status, and why
  field: ap-spent  field: ap-own
  2 cells +field ap-printed-at
  2 cells +field ap-units-at
end-structure
/ap context-record: ap
: ap-printed ( -- c-addr u ) ap ap-printed-at 2@ ;
: ap-units ( -- c-addr u ) ap ap-units-at 2@ ;   \ or why there are none
: heard-parts ( c-addr u -- flag )
  2dup 10 after-char 2swap 10 before-char  n-taken ap ap-status !
  n-taken ap ap-spent !  n-taken ap ap-own !  n-taken nip nip {: a u n :}
  n u u> if false exit then
  a n ap ap-printed-at 2!  a u n /string ap ap-units-at 2!  true ;
bridge-close
base !
