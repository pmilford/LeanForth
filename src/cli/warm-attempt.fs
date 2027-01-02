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
\ An attempt that others can go on from (`keep`, `after`) is a waiting process too, begun
\ by the one that it goes on from (0 steps from the start file: that is the first). It
\ runs the text, keeps what it came to, has a copy of itself hand that over as its first
\ answer, and waits: the next text is given to Lean with what it kept. So the waiting
\ processes are a chain, each with one after it at most; a question names how many steps
\ down the chain it is for, and each passes it and its answer on. The chain ends with the
\ first (lib/helper.fs: a copy ends with the process that made it).
\ The first of them can run the same text alone beside the run that goes on, alone-beside:
\ in a copy of its own, as any attempt, which is stopped when Lean reports an error in the
\ other, and whose answer is had by the next question (alone-asked) or by none.
\ What such a process has beside Lean's own state is the kernel's session, where all that
\ any text of the chain added is found: what is the file's now, the final environment
\ says, and of examples cli/warm-marks.fs. A text of which something was refused, or
\ whose code asked for what LeanForth lacks, is gone on from by nobody (goable?): whether
\ that is the next text's too could not be told.
\
\ Words (lf-bridge-private, for cli/warm.fs):
\   attempts-ready ( run -- outcome )  first of all, with the run's number
\   attempts-begun ( k -- outcome )  made for item k of elab-all.fs, the start file, and
\       asked for its first answer (attempt-heard), a text of no use: it waits
\   attempt-asked ( ms -- outcome )  the attempt that the record wa has the question of:
\       wa-body, its text, told of by the file name wa-file, its limits wa-seconds and
\       wa-megabytes, goes on from the process wa-steps down the chain; wa-keep: another
\       can go on from it, and then what was further down is gone; wa-alone: with
\       alone-beside the text is run alone too, meanwhile, and alone-asked asks for what
\       became of that, by the same wa-number. ms: the most for giving it over
\   no-error-met? ( -- flag )  of what heard-parts took apart: Lean ran the text and
\       reported no error
\   attempt-heard ( ms -- c-addr u true | false )  what became of it, for
\   heard-parts ( c-addr u -- flag )  which takes it apart into the record ap: ap-status,
\       ap-spent, ap-own, ap-kept, ap-before and ap-printed ( -- c-addr u ), what was
\       printed until the text was run and after it, ap-units ( -- c-addr u )
\   other-header ( -- c-addr u )  what ap-units is for an attempt with another header
\   no-base ( -- c-addr u )  and for one whose process to go on from is gone
\   attempts-end ( -- )  the chain ended; attempts-ended ( ms -- copy | 0 )  the first of
\       it, when it ended by itself (helper-ended)
\   misled-text ( -- c-addr u )  and for one that what earlier attempts needed stood in
\       the way of: the chain has to be begun anew for it (attempts-end, attempts-begun)
\ The first of the waiting processes learns from each attempt that it made a copy for
\ (cli/warm-learn.fs).
\ State: two context records, wa and ap.

base @ decimal
require ../lib/blocks.fs
require ../lib/helper.fs
require ./elab-all.fs
require ./text.fs
require ./warm-learn.fs
require ./warm-marks.fs

bridge-open
import: stx-equal? Lean.Syntax.eqWithInfo
import: untrailed Lean.Syntax.unsetTrailing
import: final-state Lean.Language.Lean.waitForFinalCmdState?
lf-bridge-private set-current
begin-structure /wa
  field: wa-run             \ the run's number
  field: wa-next            \ the helper after this process, a /helper, or 0
  field: wa-asker           \ the helper that this process is, or 0
  field: wa-serves          \ true: wa-copies was begun
  field: wa-process         \ Lean's function that the hook stands for
  field: wa-keeps           \ true: the hook keeps what the text came to, and waits
  field: wa-same            \ true: what it kept is of this very text
  field: wa-snap            \ what the last text kept came to, or 0
  field: wa-learns          \ true: this process has run the start file's header alone
  field: wa-start           \ the start file's header, a String
  /copies +field wa-copies  \ of a waiting process: an attempt's
  /slab +field wa-text      \ a question or an answer being made
  field: wa-seconds  field: wa-megabytes      \ of a question,
  field: wa-steps  field: wa-keep  field: wa-alone
  field: wa-number          \ which attempt it is of, for the run alone beside
  2 cells +field wa-file    \ and its file's name,
  2 cells +field wa-body    \ and the attempt's text
  field: wa-since           \ when this process began its text, by steady-us
  field: wa-refusals        \ how many refusals there were then
  field: wa-lesser          \ and what had been asked for that LeanForth lacks
end-structure
/wa context-record: wa
: chain-next ( -- helper ) wa wa-next @ ;
: wa-free ( -- )
  chain-next ?dup if dup helper-free free throw then
  wa wa-serves @ if wa wa-copies copies-free then
  wa wa-text slab-free  wa wa-start held-go  wa /wa erase ;
' wa-free context-teardown
: chain-made ( -- outcome )
  chain-next if outcome-ok exit then
  /helper wa wa-next block-zeroed dup ok? 0= if exit then drop
  wa wa-run @ chain-next helper-init  ['] set-up chain-next helper-setup! ;

\ ---- A line of numbers, and the texts that follow it.
: text-anew ( -- ) 1 wa wa-text units-anew ;
: msgs+ ( c-addr u -- ) wa wa-text slab-append ?room ;
: text-n+ ( n -- ) u>decimal msgs+ s"  " msgs+ ;
: text-line+ ( c-addr u -- ) wa wa-text slab-line+ ?room ;
: line-off ( c-addr u -- c-addr' u' c-addr n )   \ the rest, and the first line
  2dup 10 after-char 2swap 10 before-char ;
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

\ ---- In the copy for one attempt. (Its process goes on from the one that made the
\ header, or ran an earlier text: Lean's functions that ran as Forth there are counted.)
: other-header ( -- c-addr u ) s" the header is not that of the start file" ;
: no-base ( -- c-addr u ) s" the attempt to go on from is gone" ;
\ (A header that Lean's parser refuses is the attempt's own fault: Lean reports it.)
: goes-on? ( -- flag )
  file-text {: s :}  s ['] same-header? catch if drop true then ;
\ (The one place where a waiting process, or a copy of it, gets another text.)
: text-given ( -- )
  text-forgotten  wa wa-file 2@ el el-file 2!  wa wa-body 2@ lossy el el-text ! ;
: text-run ( slab -- )
  {: slab :}  text-given
  goes-on? if slab elab-first-goes-on else other-header slab slab-append ?room then ;
: attempt ( item slab -- )
  nip  false wa wa-keeps !  learning-begun  dup text-run learned-told ;
\ ... and in a copy of the process that ran the text and keeps it: only what comes after.
: attempt-ended ( item slab -- )
  nip  false wa wa-keeps !  true wa wa-same !  dup elab-first-goes-on
  misled? if learned-told else drop then ;
\ In one that others can go on from: the hook does not come back, unless Lean could not
\ run the text at all.
: helper-now ( -- )   \ this process is what was the next one
  wa wa-next cell-take wa wa-asker ! ;
\ More with each new such thing: a bit for each (bridge/ask.fs, rt/io.fs), which stays.
: lesser ( -- n ) kernel-told@ + io-refused-mask@ + ;
: attempt-kept ( item slab -- )
  nip  helper-now  steady-us wa wa-since !  refusals wa wa-refusals !
  lesser wa wa-lesser !  false wa wa-learns !  text-run ;

\ ---- An answer, taken apart.
begin-structure /ap
  field: ap-status          \ 0: there are units; else 1 + the status, and why
  field: ap-spent  field: ap-own  field: ap-kept
  2 cells +field ap-before-at
  2 cells +field ap-printed-at
  2 cells +field ap-units-at
end-structure
/ap context-record: ap
: ap-printed ( -- c-addr u ) ap ap-printed-at 2@ ;
: ap-units ( -- c-addr u ) ap ap-units-at 2@ ;   \ or why there are none
\ So many bytes of a text, and the rest of it.
: bytes-off ( c-addr u n -- c-addr' u' c-addr n true | false )
  {: a u n :}  n u u> if false exit then  a n + u n - a n true ;
: numbers-taken ( c-addr u -- n )   \ how much was printed
  n-taken ap ap-status !  n-taken ap ap-spent !  n-taken ap ap-own !
  n-taken ap ap-kept !  n-taken nip nip ;
: heard-parts ( c-addr u -- flag )
  line-off n-taken nip nip
  bytes-off 0= if false exit then  ap ap-before-at 2!
  line-off numbers-taken
  bytes-off 0= if false exit then  ap ap-printed-at 2!  ap ap-units-at 2!  true ;
: ap-before ( -- c-addr u ) ap ap-before-at 2@ ;
: no-units? ( c-addr u -- flag )   \ that text came in place of them
  ap-units compare 0=  ap ap-status @ 0= and ;
: no-error-met? ( -- flag )
  ap ap-status @ 0=  ap-units units-failed? 0= and
  other-header no-units? 0= and  no-base no-units? 0= and ;

\ ---- In a waiting process.
\ A question: a line of its numbers, its file's name, the text.
: question+ ( steps -- )
  text-anew  wa wa-seconds @ text-n+  wa wa-megabytes @ text-n+  text-n+
  wa wa-keep @ 0<> 1 and text-n+  wa wa-alone @ text-n+
  wa wa-number @ text-n+  s" " text-line+
  wa wa-file 2@ text-line+  wa wa-body 2@ msgs+ ;
: chain-asked ( ms steps -- outcome )
  question+ wa wa-text slab-data chain-next helper-ask ;
: question-read ( c-addr u -- )
  line-off n-taken wa wa-seconds !  n-taken wa wa-megabytes !
  n-taken wa wa-steps !  n-taken wa wa-keep !  n-taken wa wa-alone !
  n-taken wa wa-number !  2drop
  line-off wa wa-file 2!  wa wa-body 2! ;

\ An answer: what was printed before (a line of how many bytes, and they), a line of
\ numbers, what the copy printed, its message. The numbers: 0, or one more than the
\ status, and then the message is why there is none; the processor time; the memory;
\ whether another can go on from this one; how many bytes were printed.
: asker-told ( c-addr u -- ) wa wa-asker @ helper-reply drop ;
: ahead+ ( c-addr u -- ) dup text-n+ s" " text-line+ msgs+ ;
: numbers+ ( n spent own goable? printed# -- )
  {: n s o k p :}
  n text-n+ s text-n+ o text-n+ k 1 and text-n+ p text-n+ s" " text-line+ ;
: became ( copy -- c-addr u n )
  dup copy-message if rot drop learned-cut 0 else loss 1+ >r string-text r> then ;
: copy-told ( spent goable? copy -- )   \ spent: by others for the same attempt
  {: s k c :}  c became {: a u n :}
  n  s c copy-spent +  c copy-own  k  c copy-printed nip  numbers+
  c copy-printed msgs+  a u msgs+ ;
: reply-told ( -- ) wa wa-text slab-data asker-told ;
: just-told ( spent goable? copy -- )   \ nothing was printed before it
  text-anew  s" " ahead+  copy-told  reply-told ;
: reason-told ( s status spent -- )   \ s taken
  {: s status spent :}  text-anew  s" " ahead+  status 1+ spent 0 false 0 numbers+
  s string-text msgs+  reply-told  s dec ;
: no-copy-made ( -- )
  s" the system refused to make a copy of the process" msg-new exit-limit 0 reason-told ;
\ One attempt in a copy; what it did not take of the time is another's.
: copy-limits ( seconds -- )
  {: s :}  wa wa-megabytes @ 20 lshift s s wa wa-copies copies-limits! ;
: copy-waited ( xt -- copy | 0 )
  {: xt :}  0 xt wa wa-copies copy-start ok? if wa wa-copies copies-next else 0 then ;
: attempt-made ( -- )
  wa wa-seconds @ copy-limits  ['] attempt copy-waited
  ?dup 0= if no-copy-made exit then
  {: c :}  0 false c just-told  c copy-done ;

\ The first answer of one that others can go on from.
: spent-here ( -- us ) cpu-clock d>s ;
: ms-left ( -- n )   \ of the attempt's time
  wa wa-seconds @ 1000 *  steady-us wa wa-since @ - 1000 /  - 0 max ;
: seconds-left ( -- n ) ms-left 999 + 1000 / ;
\ (Nor from a LeanForth text: its records are of all the commands that were read.)
: goable? ( -- flag )
  refusals wa wa-refusals @ =  ks-broken? 0= and  lesser wa wa-lesser @ = and
  text-known? and  lf-file? 0= and ;
: own-answer ( -- )
  ms-left 0= if over-limit exit-limit spent-here reason-told exit then
  seconds-left copy-limits  ['] attempt-ended copy-waited
  ?dup 0= if no-copy-made exit then
  {: c :}  spent-here goable? c just-told  c copy-done ;

\ The next process made, for the question's text; and its first answer, with what it had
\ printed before. (One that ends by itself has a message, as an attempt has.)
1000 constant start-ask-ms
1500 constant base-grace   2000 constant way-grace   \ milliseconds beside the limit
: question-ms ( -- n ) wa wa-seconds @ 1000 * ;
: chain-first ( c-addr u -- )
  10 after-char  text-anew  chain-next helper-printed ahead+  msgs+  reply-told ;
: chain-ended ( -- )
  base-grace chain-next helper-ended ?dup 0= if
    over-limit exit-limit chain-next helper-spent reason-told exit then
  {: c :}  0 false c just-told ;
: chain-begun ( -- flag )
  chain-made ?room  wa wa-megabytes @ 20 lshift chain-next helper-memory!
  0 ['] attempt-kept chain-next helper-start ok? ;
: told-kept? ( -- flag )
  wa wa-text slab-data heard-parts  ap ap-kept @ 0<> and ;
: base-made ( -- )
  chain-begun 0= if no-copy-made exit then
  start-ask-ms s" " chain-next helper-ask drop
  question-ms base-grace + chain-next helper-answer if chain-first else chain-ended then
  told-kept? 0= if chain-next helper-stop then ;
\ For one further down.
: way-ms ( -- n ) question-ms way-grace +  wa wa-steps @ base-grace * + ;
: no-base-told ( -- )
  text-anew  s" " ahead+  0 0 0 false 0 numbers+  no-base msgs+  reply-told ;
\ The same text alone, in a copy of this process, while the other one goes on. What it
\ prints is read meanwhile: with its pipe full it would stand still, and its time go on.
1 constant alone-beside   2 constant alone-asked   \ wa-alone; 0: neither
10 constant beside-look-ms
: beside-read ( -- ms ) wa wa-copies copies-heard  beside-look-ms ;
: alone-begun ( -- )
  ['] beside-read chain-next helper-while!  wa wa-seconds @ copy-limits
  wa wa-number @ ['] attempt wa wa-copies copy-start drop ;
: alone-stopped ( -- ) wa wa-copies copies-stop ;
: asked-of? ( copy -- flag ) copy-item wa wa-number @ = ;
: alone-told ( -- )   \ (one of another attempt is no answer)
  wa wa-copies copies-next ?dup 0= if no-base-told exit then
  {: c :}  c asked-of? if 0 false c just-told else no-base-told then  c copy-done ;
\ (One that is not there, or cannot be asked, gives no answer either.)
: way-answered ( -- flag )   \ the answer told on; whether Lean met no error in it
  way-ms chain-next helper-answer 0= if no-base-told false exit then
  2dup asker-told  heard-parts no-error-met? and ;
: handed-down ( -- )
  wa wa-alone cell-take {: beside :}
  chain-made ?room  way-ms wa wa-steps @ 1- chain-asked drop
  beside if alone-begun then  way-answered 0= if alone-stopped then ;
\ What the attempts need for the first time is made here for the next ones, when the
\ answer is told: in the first of the waiting processes alone, whose session has nothing
\ of a text.
: ?learn ( -- ) wa wa-learns @ if learn then ;
: question-run ( -- )
  alone-stopped  wa wa-steps @ if handed-down exit then
  wa wa-keep @ if base-made else attempt-made ?learn then ;
: question-answered ( c-addr u -- )
  question-read  learned-none
  wa wa-alone @ alone-asked = if alone-told ?learn else question-run then ;

\ Does not come back. The first question has no bytes; xt ( -- ) answers it.
: waits-told ( -- ) s" waiting" asker-told ;
: own-question ( -- c-addr u true | false ) wa wa-asker @ helper-question ;
: served ( xt -- )
  own-question 0= if 0 process-end then 2drop
  1 wa wa-run @ wa wa-copies copies-init ok? dup wa wa-serves !
  0= if exit-fault process-end then
  execute  begin own-question while question-answered repeat  0 process-end ;

\ ---- What takes the place of Lean's function for a text.
\ None when it could not be imported: Lean reports that. (The other tasks that Lean began
\ are run too: no copy could.)
: text-came? ( snap -- flag )
  counted final-state dup scalar? 0= swap dec  tasks-done tasks-idle? and ;
: text-kept ( snap -- snap )
  dup text-came? 0= if exit then
  wa wa-snap @ 0<> {: snap base? :}  snap wa wa-snap !
  base? if ['] own-answer else ['] waits-told then
  ['] served catch drop exit-fault process-end ;
: old-snap ( old -- old' ) wa wa-snap @ ?dup if nip counted option-some then ;
: process-hook ( setup old ctx w -- snap )
  wa wa-same @ if 2drop 2drop wa wa-snap @ counted exit then
  2>r old-snap 2r>  wa wa-process @ execute  dup text-commands!
  wa wa-keeps @ if text-kept then ;
lf-il order+ lf-il-private order+
: hooked ( -- )
  s" Lean.Language.Lean.process" lean-function
  ['] process-hook swap function-replaced wa wa-process !  commands-marked ;
order- order-
: warm-hook ( -- ) el el-warm @ if hooked then ;
:noname ( -- flag ) wa wa-snap @ 0<> ; is imports-made?
lf-il-private order+
' load-bind defer@ constant bound-before
\ (Before the imports are bound, which compiles the front end.)
:noname ( -- ) warm-hook bound-before execute ; is load-bind
order-

\ ---- In the clean process.
: attempts-ready ( run -- outcome ) wa wa-run !  chain-made ;
\ (With a `module` header Lean gives the attempt other parts of its imports than a check
\ of one file has: not tried yet.)
: module-start ( -- c-addr u ) s" the start file has a `module` header" ;
: module-text? ( s -- flag ) header-syntax module-syntax? ;
: first-process ( -- ) helper-now  true wa wa-keeps !  true wa wa-learns ! ;
: header-alone ( item -- )
  dup it-text @ header-of  dup counted wa wa-start !  swap it-text ! ;
: start-first ( k slab -- )   \ of the start file its header alone
  first-process  over item  dup it-file @ string-text el el-file 2!
  dup it-text @ module-text? if drop nip module-start rot slab-append ?room exit then
  header-alone first-copy ;
: attempts-begun ( k -- outcome )
  0 wa wa-snap !  ?at-rest  ['] start-first chain-next helper-start ?dup if exit then
  start-ask-ms s" " chain-next helper-ask ;
: attempt-asked ( ms -- outcome ) wa wa-steps @ chain-asked ;
: attempt-heard ( ms -- c-addr u true | false ) chain-next helper-answer ;
: attempts-ended ( ms -- copy | 0 ) chain-next helper-ended ;
: attempts-end ( -- ) chain-next helper-stop ;
bridge-close
base !
