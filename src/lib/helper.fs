\ A copy of the running process that lives long and answers many questions, one after the
\ other, each from the state that it was made with or has made since. A general tool with
\ no Lean knowledge. On the trust boundary of a caller that believes an answer: it is the
\ helper's, whole, and to this very question.
\
\ It is a copy of copies.fs's: alone, closed to other processes of the user, ended with
\ the process that made it, and with nothing open but the two pipes made here, one for the
\ questions and one for the answers. Both ways go frames of message.fs with the number of
\ the question in them, a new one each time; an answer with another number, or anything
\ beside the answer, is none, and the helper is not asked again. So a helper that was
\ harmed can answer wrongly, but not twice, not later, and not in another's name.
\
\ Interface: /helper helper-init helper-start helper-ask helper-answer helper-live?
\ helper-while! helper-memory! helper-printed helper-spent helper-ended helper-stop
\ helper-free, and in the helper helper-question helper-reply.
\ Requires portability.fs, bounds.fs, outcome.fs, process.fs, message.fs,
\ copies.fs, slab.fs and module.fs.
\   helper-init ( run helper -- outcome )  copies-init's, with the run's number. From then
\       on this process is not ended by a write that nobody reads (pipe-ends-told)
\   helper-setup! ( xt helper -- )  copies-setup!'s
\   helper-while! ( xt helper -- )  xt ( -- ms ) is done again and again while an
\       answer is waited for, after at most so many milliseconds each time: what this
\       process has to do meanwhile, as to read what a copy of its own prints. Until the
\       next helper-init; at first nothing is done. A THROW in it leaves helper-answer,
\       and that question has no answer any more
\   helper-memory! ( bytes helper -- )  the most that one begun from now on may take
\       beside what it has when it is made; 0: no limit, as at first
\   helper-start ( item xt helper -- outcome )  one that runs is stopped. The
\       helper does xt ( item slab -- ), and in it asks for questions until there are no
\       more. No limit of time
\   helper-ask ( ms c-addr u helper -- outcome )  a question (as message-into's text), at
\       most so many milliseconds to give it over. Full: the helper did not take it whole,
\       or there is none; it is asked no more
\   helper-answer ( ms helper -- c-addr u true | false )  waits for the answer to the last
\       question; the text lies in the record until the next one. False: the time passed,
\       the helper ended, or what came is no answer; then it is asked no more, and stopped
\       if it did not end the way by itself (helper-ended). False, too, when no question
\       waits for one
\   helper-live? ( helper -- flag )  it was started and not stopped, as far as is known
\   helper-ended ( ms helper -- copy | 0 )  waits at most so long until it has ended by
\       itself, and gives the copy (copies.fs: copy-message is what xt left in its slab),
\       until helper-stop
\   helper-printed ( helper -- c-addr u )  what it has printed until now, from its start;
\       until it is asked or stopped
\   helper-spent ( helper -- us )  the processor time of the last one that ended
\   helper-stop ( helper -- )  ended now, its pipes closed; another one can be started
\   helper-free ( helper -- )
\ In the helper:
\   helper-question ( helper -- c-addr u true | false )  waits for the next question; it
\       lies in the record until the one after. False: whoever asks has ended or stopped
\   helper-reply ( c-addr u helper -- flag )  the answer to it; false: nobody reads it
\
\ Example (a helper that adds up what it is told):
\   create hp /helper allot   variable sum   1 hp helper-init drop
\   : digits ( n -- c-addr u ) u>decimal pad swap 2dup 2>r move 2r> ;
\   : adds ( item slab -- ) 2drop begin hp helper-question while
\       digits>u drop sum +!  sum @ digits hp helper-reply drop repeat ;
\   : asked ( c-addr u -- ) 5000 -rot hp helper-ask drop
\       5000 hp helper-answer if type space then ;
\   0 ' adds hp helper-start drop   s" 40" asked s" 2" asked  sum @ .   hp helper-stop
\   hp helper-free
\   \ prints: 40 42 0
\
\ State: a /helper record of the caller's. Helpers are private in lf-lib-private.

base @ decimal
require ./portability.fs
require ./bounds.fs     \ cell-take
require ./outcome.fs
require ./slab.fs
require ./process.fs
require ./message.fs
require ./copies.fs
require ./module.fs

lf-lib-private module-open
65536 constant helper-piece   \ bytes read at once
lf-lib set-current
begin-structure /helper
lf-lib-private set-current
  /copies +field hp-copies    \ of one
  field: hp-run
  field: hp-serial            \ of the last question
  field: hp-live              \ true: started and not stopped
  field: hp-due               \ true: a question has no answer yet
  field: hp-while             \ xt ( -- ms ), while an answer is waited for
  2 cells +field hp-fds       \ here: where questions go and answers come from; in the
                              \ helper: where questions come from and answers go
  /slab +field hp-came        \ what was read
  /slab +field hp-frame       \ what is sent
  1 cells +field hp-poll
  helper-piece +field hp-piece
end-structure
200 constant helper-look-ms   \ how often what the helper prints is read
: look-later ( -- ms ) helper-look-ms ;
: hp-to ( helper -- a-addr ) hp-fds ;
: hp-from ( helper -- a-addr ) hp-fds cell+ ;
: hp-shut ( helper -- ) dup hp-to fd-shut hp-from fd-shut ;

\ ---- One text each way.
: hp-framed ( c-addr u helper -- c-addr' u' )
  {: hp :}  hp hp-frame slab-clear
  hp hp-run @ 0 hp hp-serial @ hp hp-frame message-into throw  hp hp-frame slab-data ;
: hp-room? ( us helper -- flag )   \ until then: room for a piece, or nobody reads
  {: hp :}  hp hp-to @ hp hp-poll poll-room!
  steady-us - 1000 / 0 max hp hp-poll 1 rot polls-wait 0> ;
: hp-piece-put ( c-addr u helper -- c-addr' u' flag )
  {: hp :}  2dup pipe-piece umin hp hp-to @ fd-write-all >r
  dup pipe-piece umin /string r> ;
: hp-sent ( us c-addr u helper -- flag )
  {: end a u hp :}  a u hp hp-framed begin dup while
    end hp hp-room? 0= if 2drop false exit then
    hp hp-piece-put 0= if 2drop false exit then repeat  2drop true ;
\ A piece more; false: the way is closed, or there is no room.
: hp-read ( helper -- more? )
  {: hp :}  hp hp-piece helper-piece hp hp-from @ fd-read
  dup 0> 0= if drop false exit then
  hp hp-piece swap hp hp-came slab-append 0= ;
\ The frame that came, and nothing beside it.
: hp-heard ( n helper -- c-addr u true | false )
  {: n hp :}  hp hp-came slab-count n <> if false exit then
  hp hp-came slab-data hp hp-run @ 0 hp hp-serial @ message-from ;
: hp-whole? ( helper -- n true | false ) hp-came slab-data message-size ;
: hp-anew ( helper -- ) 1 over hp-serial +!  hp-came slab-clear ;

\ ---- In the helper.
lf-lib set-current
: helper-question ( helper -- c-addr u true | false )
  {: hp :}  hp hp-anew  begin hp hp-whole? 0= while
    hp hp-read 0= if false exit then repeat
  hp hp-heard ;
: helper-reply ( c-addr u helper -- flag )
  dup >r hp-framed r> hp-to @ fd-write-all ;

\ ---- In the process that asks.
: helper-init ( run helper -- outcome )
  {: run hp :}  pipe-ends-told  hp /helper erase  run hp hp-run !  -1 dup hp hp-fds 2!
  ['] look-later hp hp-while !
  1 copy-most 256 + 2dup hp hp-came slab-init throw  hp hp-frame slab-init throw
  1 run hp hp-copies copies-init ;
: helper-setup! ( xt helper -- ) hp-copies copies-setup! ;
: helper-while! ( xt helper -- ) hp-while ! ;
: helper-memory! ( bytes helper -- ) >r 0 0 r> hp-copies copies-limits! ;
: helper-live? ( helper -- flag ) hp-live @ ;
: helper-stop ( helper -- )
  dup hp-shut  dup hp-copies copies-stop  false swap hp-live ! ;
: helper-free ( helper -- )
  dup helper-stop  dup hp-came slab-free  dup hp-frame slab-free  hp-copies copies-free ;
lf-lib-private set-current
\ (The numbers are the same in the copy: the record is as it is to have them, and then has
\ this process's two ends.)
: hp-turned ( q-r a-w helper -- ) tuck hp-to ! hp-from ! ;
: hp-named ( q-r a-w helper -- )
  {: q-r a-w hp :}  hp hp-copies cs-kept slab-clear
  q-r hp hp-copies copies-keep  a-w hp hp-copies copies-keep ;
: hp-begun ( item xt q-r q-w a-r a-w helper -- outcome )
  {: item xt q-r q-w a-r a-w hp :}
  q-r a-w hp hp-named  q-r a-w hp hp-turned  item xt hp hp-copies copy-start
  q-w hp hp-to !  a-r hp hp-from !  q-r fd-close a-w fd-close
  dup ok? dup hp hp-live ! 0= if hp hp-shut then ;
lf-lib set-current
: helper-start ( item xt helper -- outcome )
  {: hp :}  hp helper-stop  0 hp hp-serial !
  two-pipes 0= if 2drop outcome-full exit then  hp hp-begun ;
lf-lib-private set-current
\ This process asks no more; what the helper said as it ended can still be read.
: hp-left ( helper -- ) dup hp-shut false swap hp-live ! ;
lf-lib set-current
: helper-ask ( ms c-addr u helper -- outcome )
  {: ms a u hp :}  hp helper-live? 0= if outcome-full exit then
  hp hp-anew  true hp hp-due !
  ms 1000 * steady-us +  a u hp hp-sent if outcome-ok else hp hp-left outcome-full then ;
lf-lib-private set-current
\ Something came, or the way was closed, within so many milliseconds. What the helper
\ prints is read meanwhile: it would wait for that when its pipe is full.
: hp-comes? ( ms helper -- flag )
  {: hp :}  hp hp-from @ hp hp-poll poll-fd!  hp hp-poll 1 rot polls-wait 0> ;
: hp-looked ( us helper -- us' flag )   \ us: until then
  {: hp :}  hp hp-copies copies-now drop  hp hp-while @ execute 0 max helper-look-ms min
  over steady-us - 1000 / 0 max min  hp hp-comes? ;
: hp-answer ( us helper -- c-addr u true | false )
  {: end hp :}  begin hp hp-whole? 0= while
    end hp hp-looked nip if hp hp-read 0= if hp hp-left false exit then
    else end steady-us < if hp helper-stop false exit then then repeat
  hp hp-heard dup 0= if hp helper-stop then ;
lf-lib set-current
: helper-answer ( ms helper -- c-addr u true | false )
  {: hp :}  hp hp-due cell-take hp helper-live? and 0= if drop false exit then
  1000 * steady-us + hp hp-answer ;
: helper-printed ( helper -- c-addr u )
  hp-copies dup copies-heard  0 swap cs-copy copy-printed ;
: helper-spent ( helper -- us ) hp-copies 0 swap cs-copy copy-spent ;
: helper-ended ( ms helper -- copy | 0 )
  hp-copies {: cs :}  1000 * steady-us + begin
    cs copies-now ?dup if nip exit then
    dup steady-us > cs copies-running 0<> and while copy-look-ms sleep-ms repeat drop 0 ;
module-close
base !
