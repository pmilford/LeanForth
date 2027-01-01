\ Work done by copies of the running process (process.fs), several at a time, each on one
\ item: what a copy finds comes back as one whole message (message.fs), what it prints
\ comes back apart, and a copy that dies, loops or takes all memory is only that item's
\ loss. A general tool with no Lean knowledge. On the trust boundary of a caller that
\ believes a copy's message: it was sent by the copy of that item and serial number, whole
\ and once.
\
\ Each copy is made with two new pipes of its own and holds nothing else that is open: no
\ other copy's pipe nor that of Gforth's events (process.fs), no file or stream that this
\ process has or was started with, known to it or not, but what the caller names
\ (copies-keep); its standard input is empty. It
\ is alone: it has one thread, no other process of the
\ user can read its memory or open its pipes (dumpable 0 from its first moment, asked
\ before its work), the system ends it when
\ its processor time, its time by the clock or its memory is over, and ends it before
\ this process when memory is short. This process keeps the time by the clock too, and
\ ends a copy that is over it, as one that was stopped (signal STOP) hears no alarm: a
\ copy not yet let go, whose number no other process can have.
\ What a copy leaves behind (a process of its own that holds a pipe open) is not waited
\ for.
\
\ Interface: /copies copies-init copies-free copies-limits! copies-setup! copies-keep
\ copies-room?
\ copies-running copies-own-shut copy-start copies-next copies-now copies-heard copy-item
\ copy-message
\ copy-printed copy-over? copy-status copy-spent copy-own
\ copies-stop copy-done.
\ Requires process.fs, message.fs, proc-status.fs, slab.fs, macro.fs, texts.fs
\ and module.fs.
\   copies-init ( jobs run copies -- outcome )  at most jobs at once; run, a number that
\       tells this run's messages from another's. Not made (unsupported) when
\       process-copies? is false or its memory cannot be closed to others, done here, and
\       for good; what looked into this process before that, still may. A process closed
\       before, as a copy is that makes copies of its own, is not opened again for
\       anything: its copies end as soon as it does when memory is short (a copy's score
\       is the highest there is)
\   copies-limits! ( memory cpu wall copies -- )  of each copy: the bytes it may take
\       beside what it has when it is made, and never more than this process may have
\       (its own limit, as of a copy that makes copies), seconds of processor time,
\       seconds by the clock (its work alone: not while its message is sent); 0: none
\   copies-setup! ( xt copies -- )  xt ( -- ) in each copy first, before its limits: what
\       the caller must close in its own way. (Descriptors are closed after it, whatever
\       they are; a record of the caller's that names one has to be told so here)
\   copies-keep ( fd copies -- )  this descriptor stays open in each copy made from now
\       on: a way of the caller's own between the two (helper.fs). Whoever names one
\       answers for what a copy can do with it
\   copies-own-shut ( copies -- )  in a copy's own copy, first (copies-setup!): the way
\       closed by which the copy it was made from, one of these, sends its message
\   copy-start ( item xt copies -- outcome )  a copy that does xt ( item slab -- ): its
\       message at the end of a slab of bytes. A THROW out of xt: no message. Not ok: no
\       copy
\   copies-now ( copies -- copy | 0 )  one that has ended; no wait; 0: none yet. For
\       a caller with work of its own, who asks often: a copy whose message is longer than
\       a pipe holds waits until it is read
\   copies-heard ( copies -- )  what has come is read, no wait, and no copy taken: for
\       such a caller where it cannot take one yet. A copy that prints more than a pipe
\       holds stands still until then, while its time by the clock goes on
\   copies-next ( copies -- copy | 0 )  waits until one has ended; 0: none runs. Then
\   copy-item ( copy -- item ), copy-message ( copy -- c-addr u true | false ),
\   copy-printed ( copy -- c-addr u ), copy-status ( copy -- status ) process.fs's,
\   copy-spent ( copy -- us )  the processor time it took, in microseconds,
\   copy-own ( copy -- bytes )  the memory it had to itself, at most: what it took or
\       changed, given back or not,
\   copy-over? ( copy -- flag )  ended by a limit, a message too long included,
\   until copy-done ( copy -- ), which makes room for another
\   copies-stop ( copies -- )  every one that runs ended now, its message not looked at
\   copies-free ( copies -- )  when none runs
\
\ Example (two squares, each in a copy):
\   create cs /copies allot   2 1 cs copies-init drop
\   : square ( n slab -- ) >r dup * u>decimal r> slab-append drop ;
\   : show ( copy -- ) dup copy-message if type space then copy-done ;
\   7 ' square cs copy-start drop   cs copies-next show
\   8 ' square cs copy-start drop   cs copies-next show   cs copies-free
\   \ prints: 49 64
\
\ State: a /copies record of the caller's. Helpers are private in lf-lib-private. Before
\ copy-start no other thread may run; what waits in standard output is written out by it.

base @ decimal
require ./portability.fs
require ./bounds.fs     \ cell-take
require ./outcome.fs
require ./slab.fs
require ./process.fs
require ./proc-status.fs
require ./message.fs
require ./module.fs

lf-lib-private module-open
begin-structure /copy
  field: copy-of            \ the /copies it is one of
  field: copy-number        \ and which
  field: copy-pid           \ 0: free; let-go: ended, its number the system's again
  field: copy-serial
  field: copy-item-cell
  field: copy-status-cell
  field: copy-spent-cell
  field: copy-pages-cell
  field: copy-since         \ when it was made, or something last came of it, by steady-us
  field: copy-late          \ true: ended from here, over its time by the clock
  field: copy-long          \ true: more came than there is room for
  2 cells +field copy-fds   \ what it is read from: the message's pipe, the printed text's
  /slab +field copy-text
  /slab +field copy-output
end-structure
65536 constant copy-piece   \ bytes read at once
lf-lib set-current
begin-structure /copies
lf-lib-private set-current
  field: cs-run  field: cs-serial  field: cs-setup
  field: cs-memory  field: cs-cpu  field: cs-wall
  field: cs-score           \ the open file that changes this process's oom-score, or 0
  field: cs-score-own       \ what it was
  field: cs-scored          \ true: a copy begins with the highest score
  field: cs-out             \ in a copy: 1 + the pipe that its message goes into, or 0
  /slab +field cs-kept      \ the descriptors that copies-keep named
  /slab +field cs-copies    \ /copy each
  /slab +field cs-polls     \ two cells of poll-fd! for each
  /slab +field cs-work      \ in a copy: what it finds,
  /slab +field cs-frame     \ and that in its frame
  copy-piece +field cs-piece   \ where a piece of what comes is read
end-structure
1 28 lshift constant copy-most    \ bytes of a message, and of a printed text
5000000 constant copy-grace-us    \ what a copy may take beyond its time by the clock
200 constant copy-look-ms         \ how often a copy that holds its pipes is looked for
1 constant copy-end-ms            \ and one that has closed them, which is about to end
1000 constant copy-oom-score
: jobs# ( copies -- n ) cs-copies slab-count ;
: cs-copy ( k copies -- copy ) cs-copies slab-at ;
: copies-each ( i*x xt copies -- j*x )   \ xt ( i*x copy -- j*x ) on each that runs
  {: xt cs :} cs jobs# 0 ?do
    i cs cs-copy dup copy-pid @ if xt execute else drop then loop ;
: fd-shut ( a-addr -- ) dup @ dup 0< if 2drop else fd-close -1 swap ! then ;
: copy-shut ( copy -- ) copy-fds dup fd-shut cell+ fd-shut ;
: copy-new ( copies -- )
  dup cs-copies slab-claim-one throw {: c :}  c /copy erase
  dup jobs# 1- c copy-number !  c copy-of !
  1 copy-most c copy-text slab-init throw  1 copy-most c copy-output slab-init throw
  -1 dup c copy-fds 2! ;
: copy-free ( copy -- ) dup copy-text slab-free copy-output slab-free ;
: score-shut ( copies -- ) cs-score cell-take ?dup if close-file drop then ;
lf-lib set-current
: copies-free ( copies -- )
  dup score-shut
  dup cs-kept slab-free
  ['] copy-free over cs-copies slab-free-each  dup cs-polls slab-free  /copies erase ;
lf-lib-private set-current
: copies-cleared ( run copies -- )
  dup /copies erase  tuck cs-run !  ['] noop swap cs-setup ! ;
: copies-made ( jobs copies -- )
  {: cs :}  0 ?do cs copy-new cs cs-polls slab-claim-one throw drop loop ;
: copies-tables ( copies -- )
  {: cs :}  /copy cs cs-copies slab-open throw  1 cells cs cs-kept slab-open throw
  2 cells cs cs-polls slab-open throw ;
\ The way to the score is opened, and then this process's memory closed to others, before
\ there is a pipe or a copy: a copy is closed from its first moment. A process that is
\ closed stays so: the way to its score opens only while it is not, and in that moment
\ another process could open its pipes.
: score-opened ( copies -- flag )
  {: cs :}  oom-score 0 max cs cs-score-own !  oom-score-open dup cs cs-score !
  0<> dup cs cs-scored ! ;
: copies-apart ( copies -- flag )
  process-closed? if drop true exit then  score-opened  false process-dumpable! and ;
lf-lib set-current
: copies-init ( jobs run copies -- outcome )
  {: jobs run cs :}  run cs copies-cleared
  cs copies-apart 0= if cs score-shut outcome-unsupported exit then
  cs copies-tables  jobs cs copies-made  outcome-ok ;
: copies-limits! ( memory cpu wall copies -- )
  tuck cs-wall ! tuck cs-cpu ! cs-memory ! ;
: copies-setup! ( xt copies -- ) cs-setup ! ;
: copies-keep ( fd copies -- ) cs-kept slab-push throw ;
: copies-running ( copies -- n ) 0 [: ( n copy -- n' ) drop 1+ ;] rot copies-each ;
: copies-room? ( copies -- flag ) dup copies-running swap jobs# < ;
: copy-item ( copy -- item ) copy-item-cell @ ;
: copy-status ( copy -- status ) copy-status-cell @ ;
: copy-spent ( copy -- us ) copy-spent-cell @ ;
: copy-own ( copy -- bytes ) copy-pages-cell @ 12 lshift ;
: copy-printed ( copy -- c-addr u ) copy-output slab-data ;
: copy-message ( copy -- c-addr u true | false )
  dup copy-long @ if drop false exit then
  dup copy-status status-code if 0<> if drop false exit then else drop false exit then
  {: c :} c copy-text slab-data
  c copy-of @ cs-run @ c copy-item c copy-serial @ message-from ;
lf-lib-private set-current
\ (By steady-us: the time of day jumps when somebody sets it, or a laptop wakes up.)
: clock-now! ( copy -- ) steady-us swap copy-since ! ;
: overdue? ( copy -- flag )
  dup copy-of @ cs-wall @ dup 0= if nip exit then  1000000 * copy-grace-us +
  swap copy-since @ +  steady-us < ;
\ (A copy that goes on past its processor time is ended by signal 9; but so is one that
\ the system ends for want of memory, or another program: that is no limit of its own.)
: time-used-up? ( copy -- flag )
  dup copy-of @ cs-cpu @ dup 0= if nip exit then  1000000 * swap copy-spent > 0= ;
: over-signal? ( copy signal -- flag )
  dup signal-cpu = over signal-alarm = or if 2drop true exit then
  signal-kill = if dup time-used-up? swap copy-late @ or else drop false then ;
lf-lib set-current
: copy-over? ( copy -- flag )
  dup copy-long @ if drop true exit then
  dup copy-status status-signal if over-signal? else drop false then ;
: copy-done ( copy -- )
  dup copy-text slab-clear dup copy-output slab-clear  0 swap copy-pid ! ;

\ ---- In the copy.
: copies-own-shut ( copies -- ) cs-out cell-take ?dup if 1- fd-close then ;
lf-lib-private set-current
: memory-limited ( bytes -- )   \ beside what the copy has
  s" VmSize:" proc-status-bytes ?set +
  limit-memory process-limit@ ?set nip umin  dup limit-memory process-limit! ?set ;
: limited ( copies -- )
  process-signals-plain  process-dies-with-parent ?set
  dup cs-memory @ ?dup if memory-limited then
  dup cs-cpu @ ?dup if dup 5 + limit-cpu process-limit! ?set then
  cs-wall @ ?dup if process-alarm! ?set then ;
\ What a copy keeps besides (fds-shut-but): the pipe that its message goes into, and what
\ the caller named.
: named-kept? ( fd copies -- flag )
  false -rot cs-kept [: ( flag fd a-addr -- flag' fd ) @ over = rot or swap ;] swap
  slab-each drop ;
: copy-keeps? ( copies fd -- flag )
  2dup 1+ swap cs-out @ = if 2drop true else swap named-kept? then ;
: others-shut ( copies -- ) ['] copy-keeps? fds-shut-but ;
\ (Both were so when the copy was made: asked, as the caller relies on them.)
: apart ( copies -- )
  process-closed? ?set  dup cs-scored @ if oom-score copy-oom-score = ?set then
  dup cs-setup @ execute  input-none ?set  dup others-shut  limited ;
: sent ( slab copy fd -- )
  {: text c fd :}  c copy-of @ cs-frame {: frame :}
  1 copy-most 256 + frame slab-init throw
  text slab-data c copy-of @ cs-run @ c copy-item c copy-serial @ frame message-into throw
  frame slab-data fd fd-write-all ?set ;
: worked ( xt copy fd -- )
  {: xt c fd :}  c copy-of @ {: cs :}
  1 copy-most cs cs-work slab-init throw
  cs apart  c copy-item cs cs-work xt execute
  0 process-alarm! drop  cs cs-work c fd sent ;
: flushed ( -- ) stdout flush-file drop stderr flush-file drop ;
\ Does not come back. (The copy's own record has no process number here, so copies-each
\ passes it over.)
: in-copy ( xt copy message-fd printed-fd -- )
  dup 1 fd-onto ?set  dup 2 fd-onto ?set  fd-close
  over copy-shut  over copy-of @ {: cs :}  dup 1+ cs cs-out !
  cs score-shut  ['] copy-shut cs copies-each
  ['] worked catch flushed if copy-failed-code else 0 then process-end ;

\ ---- In the process that makes them.
: free-copy ( copies -- copy | 0 )
  {: cs :} cs jobs# 0 ?do
    i cs cs-copy dup copy-pid @ 0= if unloop exit then drop loop 0 ;
: two-pipes ( -- r1 w1 r2 w2 true | false )
  pipe-open 0= if false exit then
  pipe-open if true exit then fd-close fd-close false ;
: threads-now ( -- n ) s" Threads:" proc-status 0= if 0 then ;   \ 0: not told
\ (The system counts a thread for a moment more when it has ended and was waited for.)
1000 constant thread-ends-ms
: one-thread? ( -- flag )
  thread-ends-ms begin threads-now 1 > over 0> and while 1- 1 sleep-ms repeat
  drop threads-now 1 = ;
\ The record of the copy to be made, for that item; r1 and r2 stay here, w1 and w2 are
\ its.
: copy-given ( r1 w1 r2 w2 item copies -- w1 w2 copy )
  {: r1 w1 r2 w2 item cs :}  cs free-copy {: c :}
  r1 c copy-fds !  r2 c copy-fds cell+ !  item c copy-item-cell !
  false c copy-long !  false c copy-late !
  1 cs cs-serial +!  cs cs-serial @ c copy-serial !  w1 w2 c ;
\ The copy begins with the score that this process has meanwhile: raised in the copy it
\ would have to open its memory for that.
: fork-scored ( copies -- pid )
  {: cs :}  cs cs-score @ 0= if process-fork exit then
  copy-oom-score cs cs-score @ oom-score-put 0= if -1 exit then
  process-fork dup if cs cs-score-own @ cs cs-score @ oom-score-put drop then ;
: copy-noted ( pid copy -- outcome )
  over 0< if nip copy-shut outcome-full else tuck copy-pid !  clock-now! outcome-ok then ;
\ (Ctrl-C waits until the number of the copy is noted: nobody could end it else.)
: copy-made ( w1 w2 xt copy -- outcome )
  flushed  interrupts-held >r  dup copy-of @ fork-scored
  ?dup 0= if r> interrupts-back  2swap in-copy exit then
  swap copy-noted nip  -rot fd-close fd-close  r> interrupts-back ;
lf-lib set-current
: copy-start ( item xt copies -- outcome )
  {: item xt cs :}
  one-thread? 0= cs free-copy 0= or if outcome-invalid exit then
  two-pipes 0= if outcome-full exit then
  item cs copy-given  xt swap copy-made ;
lf-lib-private set-current
\ A piece of what has come, if any: false at the end of the pipe.
: piece-read ( fd slab copy -- more? )
  {: slab c :} c copy-of @ cs-piece {: piece :}
  piece copy-piece rot fd-read dup 0> 0= if drop false exit then
  piece swap slab slab-append if true c copy-long ! then true ;
: fd-slab ( copy k -- a-addr slab )
  {: c k :} c copy-fds k cells +  c k if copy-output else copy-text then ;
: one-read ( copy k -- )
  over clock-now!  over >r fd-slab over @ swap r> piece-read if drop else fd-shut then ;
: poll-of ( copy k -- a-addr )
  {: c k :} c copy-number @ c copy-of @ cs-polls slab-at k cells + ;
: polled ( copy -- )
  2 0 do i cells over copy-fds + @ over i poll-of poll-fd! loop drop ;
: came ( copy -- )
  2 0 do dup copy-fds i cells + @ 0< 0= if
    dup i poll-of poll-ready? if dup i one-read then then loop drop ;
: looked ( ms copies -- )   \ waits until something comes, and reads it
  {: ms cs :}  cs jobs# 0 ?do -1 -1 i cs cs-polls slab-at 2! loop
  ['] polled cs copies-each
  0 cs cs-polls slab-at cs jobs# 2* ms polls-wait 0> if ['] came cs copies-each then ;
: more-to-read? ( copy k -- flag )
  {: c k :}  c copy-fds k cells + @ dup 0< if drop false exit then
  c k poll-of poll-fd!  c k poll-of 1 0 polls-wait 0> ;
\ One over its time that sends nothing is ended. (One that has done its work waits, when
\ its message is long, until that is read.)
: ?stopped ( copy -- )
  dup overdue? 0= if drop exit then  dup 0 more-to-read? if drop exit then
  true over copy-late !  copy-pid @ process-stop drop ;
\ No process has this number, and it stands for no group: the system would find nobody.
1 30 lshift constant let-go
\ What an ended copy had written before its end.
: drained ( copy -- )
  2 0 do begin dup i more-to-read? while dup i one-read repeat loop copy-shut ;
: copy-measured ( copy -- )
  process-spent over copy-spent-cell !  process-pages swap copy-pages-cell ! ;
: copy-over-now? ( copy -- flag )   \ what it left is taken over
  dup copy-pid @ process-ended-now 0= if drop false exit then
  over copy-status-cell !  let-go over copy-pid !  dup copy-measured  drained true ;
\ (Let go but not yet done: it is given again.)
: copy-ended? ( copy -- flag )
  dup copy-pid @ let-go = if drop true exit then
  dup copy-over-now? if drop true else ?stopped false then ;
: ended-one ( copies -- copy | 0 )
  {: cs :} cs jobs# 0 ?do
    i cs cs-copy dup copy-pid @ if dup copy-ended? if unloop exit then then drop loop 0 ;
\ How long to wait for something to come. A copy that ends closes its pipes first, and the
\ system tells of nothing more: it is asked for soon. One whose pipes a process that it
\ left holds open, or that is over its time, is met by the longer look.
: silent? ( flag copy -- flag' ) copy-fds 2@ and 0< or ;
: look-ms ( copies -- ms )
  false ['] silent? rot copies-each if copy-end-ms else copy-look-ms then ;
: next-look ( copies -- ) dup look-ms swap looked ;
lf-lib set-current
: copies-heard ( copies -- ) 0 swap looked ;
: copies-now ( copies -- copy | 0 ) dup copies-heard ended-one ;
: copies-next ( copies -- copy | 0 )
  begin dup copies-running while
    dup ended-one ?dup if nip exit then  dup next-look repeat drop 0 ;
: copies-stop ( copies -- )
  dup [: copy-pid @ dup let-go = if drop else process-stop drop then ;] swap copies-each
  begin dup copies-next ?dup while copy-done repeat drop ;
module-close
base !
