\ Unit tests of src/lib/helper.fs: a copy of this process that answers one question after
\ the other: from its own state, long texts, after a wrong, a late, a double or a cut
\ answer, when it dies, and what it has open. Every helper is stopped here.
include ../support/tester.fs
include ../support/scratch.fs
require ../../src/lib/helper.fs
include ../support/copy-coverage.fs
include ../support/open-files.fs
lf-lib order+ lf-lib-private order+
decimal

create hp /helper allot
process-copies? [if]
open# constant fds-before
T{ 7 hp helper-init  hp helper-live?  5000 s" x" hp helper-ask  10 hp helper-answer
   -> outcome-ok false outcome-full false }T
: begun ( xt -- ) 5 swap hp helper-start throw ;
: say ( c-addr u -- ) 5000 -rot hp helper-ask throw ;
: heard? ( c-addr u -- flag )   \ that is the next answer
  5000 hp helper-answer if compare 0= else 2drop false then ;
\ From its own state, which this process does not have; it has this one's.
variable sum   100 sum !
: digits ( n -- c-addr u ) u>decimal pad swap 2dup 2>r move 2r> ;
: adds ( item slab -- )
  drop sum +!  begin hp helper-question while
    digits>u drop sum +!  sum @ digits hp helper-reply drop repeat ;
' adds begun
T{ s" 40" say s" 145" heard?  s" 2" say s" 147" heard?  sum @ hp helper-live?
   -> true true 100 true }T
\ An answer comes once.
T{ 50 hp helper-answer  hp helper-live?  s" 1" say s" 148" heard? -> false true true }T
\ Another one, begun anew.
hp helper-stop  T{ 5000 s" 1" hp helper-ask -> outcome-full }T
' adds begun  T{ s" 1" say s" 106" heard? -> true }T
\ It ends by itself when its questions end, and what it leaves is a message of copies.fs.
: counts ( item slab -- ) >r drop 0 begin hp helper-question while
    2drop 1+ s" " hp helper-reply drop repeat u>decimal r> slab-append throw ;
hp helper-stop  ' counts begun
T{ s" a" say s" " heard? s\" line\n" say s" " heard? -> true true }T
: ended$ ( -- c-addr u ) hp hp-to fd-shut 5000 hp helper-ended copy-message drop ;
T{ ended$ s" 2" compare -> 0 }T
hp helper-stop
\ What this process does while it waits for an answer: fifty times, as often as it asks
\ for (a look each 200 ms would take ten seconds), until the helper sees its file.
s" helper-while" scratch-file 2constant seen$
variable looks   looks off
: looked-50 ( -- ms )
  1 looks +!  looks @ 50 = if seen$ w/o create-file throw close-file throw then  10 ;
: seen? ( -- flag )   \ within six seconds
  600 0 do seen$ file-status nip 0= if unloop true exit then 10 ms loop false ;
: waits-for-it ( item slab -- ) 2drop  hp helper-question drop 2drop
  seen? if s" yes" else s" no" then hp helper-reply drop ;
seen$ delete-file drop   ' waits-for-it begun   ' looked-50 hp helper-while!
: heard-late? ( c-addr u -- flag ) 9000 hp helper-answer if compare 0= else 2drop false then ;
T{ s" q" say  s" yes" heard-late?  looks @ 49 > -> true true }T
hp helper-stop   seen$ delete-file drop
\ A time below 0 is none at all, not one without an end: what comes later is no answer.
: late-yes ( item slab -- ) 2drop  hp helper-question drop 2drop
  700 ms  s" yes" hp helper-reply drop ;
' late-yes begun   :noname ( -- ms ) -1 ; hp helper-while!
T{ s" q" say  100 hp helper-answer -> false }T
hp helper-stop
\ (More than fifty, by a look at the end, does no harm. helper-init sets it back.)
hp helper-free   7 hp helper-init throw
\ Long texts both ways, longer than a pipe holds; line feeds and zero bytes.
: echoes ( item slab -- ) 2drop begin hp helper-question while hp helper-reply drop repeat ;
create big 300000 allot  big 300000 10 fill  0 big 77 + c!  1 big 299999 + c!
' echoes begun
T{ big 300000 say big 300000 heard?  s" " say s" " heard? -> true true }T
\ The room for a long text is taken once, in this process and in the helper.
: rooms ( -- frame came ) hp hp-frame slab-base  hp hp-came slab-base ;
: long-asked ( -- ) big 300000 say big 300000 heard? 0= abort" no answer" ;
T{ rooms long-asked long-asked rooms d= -> true }T
hp helper-stop
: rooms-told ( item slab -- ) 2drop begin hp helper-question while
    2drop rooms xor digits hp helper-reply drop repeat ;
: rooms-heard ( -- n ) big 300000 say 5000 hp helper-answer drop digits>u drop ;
' rooms-told begun
T{ rooms-heard drop rooms-heard rooms-heard = -> true }T
hp helper-stop
\ No answer: another number, two at once, a text without its frame, a cut one, an end.
: answers-by ( xt -- ) hp helper-question drop 2drop execute 20000 ms ;
: late ( -- ) -1 hp hp-serial +! s" a" hp helper-reply drop ;
: both ( -- )   \ in one piece
  hp hp-frame slab-clear
  2 0 do s" a" 7 0 hp hp-serial @ hp hp-frame message-into throw loop
  hp hp-frame slab-data hp hp-to @ fd-write-all drop ;
: bare ( -- ) s\" accepted\n" hp hp-to @ fd-write-all drop ;
: cut ( -- ) s\" message 1 7 0 1 9\nacc" hp hp-to @ fd-write-all drop 0 process-end ;
: gone ( -- ) 3 process-end ;
: refused? ( xt ms -- flag )   \ no answer, and the helper stopped
  swap begun s" q" say  hp helper-answer 0=  hp helper-live? 0= and ;
T{ :noname 2drop ['] late answers-by ; 1000 refused? -> true }T
T{ :noname 2drop ['] both answers-by ; 5000 refused? -> true }T
T{ :noname 2drop ['] bare answers-by ; 1000 refused? -> true }T
T{ :noname 2drop ['] cut answers-by ; 5000 refused? -> true }T
T{ :noname 2drop ['] gone answers-by ; 5000 refused? -> true }T
\ The second of two answers, which came after the first, is not that to the next question.
:noname ( item slab -- ) 2drop hp helper-question drop 2drop
  s" a" hp helper-reply drop 200 ms s" a" hp helper-reply drop
  hp helper-question drop 2drop 500 ms s" b" hp helper-reply drop 20000 ms ; begun
T{ s" q" say s" a" heard?  400 ms 5000 s" r" hp helper-ask  s" a" heard? -> true outcome-ok false }T
hp helper-stop
\ A question to one that died finds nobody; this process goes on.
:noname 2drop 0 process-end ; begun
T{ 5000 hp helper-ended copy-status status-code  5000 s" q" hp helper-ask  hp helper-live?
   -> 0 true outcome-full false }T
\ What it said as it ended is still there after a question that found nobody.
:noname ( item slab -- ) nip s" why" rot slab-append throw ; begun
T{ 300 ms 5000 s" q" hp helper-ask  hp helper-live?  5000 hp helper-ended copy-message drop s" why" compare
   -> outcome-full false 0 }T
hp helper-stop
\ One that says nothing in time is stopped, and one that goes on is seen to.
T{ :noname 2drop 20000 ms ; 300 refused? -> true }T
:noname 2drop 20000 ms ; begun
T{ 50 hp helper-ended  hp helper-live? -> 0 true }T
\ One that ends 40 ms later is given within 150 ms, at the best of ten tries (with a fixed
\ sleep of 200 ms never).
: ends-late ( item slab -- ) 2drop 40 sleep-ms ;
: best-end-us ( -- us )
  -1 10 0 do 7 ['] ends-late hp helper-start throw  steady-us 5000 hp helper-ended drop
    steady-us swap - umin loop ;
T{ best-end-us 40000 150000 within -> true }T
hp helper-stop
\ One that does not read: the question waits for as long as is said, no longer.
: long-ask ( ms -- outcome ) big 300000 hp helper-ask ;
:noname 2drop 20000 ms ; begun
T{ steady-us 300 long-ask swap steady-us - negate 250000 5000000 within  hp helper-live?
   -> outcome-full true false }T
hp helper-stop
\ One that reads late has it all the same.
:noname 300 ms echoes ; begun
T{ 5000 long-ask big 300000 heard? -> outcome-ok true }T
hp helper-stop
\ What is done in it first.
variable set-up'   set-up' off
:noname ( -- ) set-up' on ; hp helper-setup!
:noname ( item slab -- ) 2drop hp helper-question drop 2drop set-up' @ negate digits hp helper-reply drop
  20000 ms ; begun
T{ s" q" say s" 1" heard?  set-up' @ -> true false }T
hp helper-stop
' noop hp helper-setup!
\ What it prints does not hold it up, however much.
:noname ( item slab -- ) 2drop hp helper-question drop 2drop
  200000 0 do ." x" loop s" done" hp helper-reply drop ; begun
T{ s" q" say s" done" heard? -> true }T
hp helper-stop
\ What it has printed until now; the memory that it may take; and its time, once it ended.
:noname ( item slab -- ) 2drop ." begun" stdout flush-file drop  hp helper-question drop 2drop
  s" there" hp helper-reply drop  20000 ms ; begun
T{ s" q" say s" there" heard?  hp helper-printed s" begun" compare -> true 0 }T
hp helper-stop
: room? ( -- c-addr u ) 200000000 allocate if drop s" none" else free drop s" room" then ;
: asks-room ( item slab -- )
  2drop hp helper-question drop 2drop room? hp helper-reply drop  0 3000000 0 do i + loop drop ;
100000000 hp helper-memory!  ' asks-room begun
T{ s" q" say s" none" heard?  5000 hp helper-ended 0<>  hp helper-spent 1000 20000000 within -> true true true }T
0 hp helper-memory!  ' asks-room begun
T{ s" q" say s" room" heard? -> true }T
hp helper-stop
\ What the helper has open: its own two ways, the message's, and Gforth's events; a copy
\ that it makes has none of the two.
create of-helper /copies allot
: tells-open ( item slab -- ) nip >r open# u>decimal r> slab-append throw ;
: inner-open ( -- c-addr u )
  1 8 of-helper copies-init throw  0 ['] tells-open of-helper copy-start throw
  of-helper copies-next copy-message drop ;
:noname ( item slab -- ) 2drop
  hp helper-question drop 2drop open# digits hp helper-reply drop
  hp helper-question drop 2drop inner-open hp helper-reply drop ; begun
: number-heard ( -- n ) 5000 hp helper-answer drop digits>u drop ;
T{ s" q" say number-heard  s" q" say number-heard - -> 2 }T
\ One made again has none of the ways that this process opened since, whatever number they
\ have: those of the helper before it.
: open-there? ( fd -- flag ) 0 0 rot fd-read 0< 0= ;   \ (of no bytes)
: tells-of ( fd slab -- )
  drop hp helper-question drop 2drop
  open-there? 1 and digits hp helper-reply drop ;
\ (The first pipe's reading end is the helper's, one before the end that is written to here.)
hp hp-to @ 1- constant its-way   hp helper-stop
pipe-open drop constant way-w constant way-r
T{ way-r its-way =  way-r open-there? -> true true }T
way-r ' tells-of hp helper-start throw
T{ s" q" say number-heard -> 0 }T
way-w fd-close way-r fd-close
hp helper-free
T{ open# -> fds-before }T
T{ hp hp-frame slab-live?  hp hp-came slab-live? -> false false }T
\ No copy, or no pipe: said, and nothing is left open.
[defined] replace-word [if]
7 hp helper-init throw   open# constant fds-now
: no-fork ( -- pid ) -1 ;   ' no-fork ' process-fork replace-word
T{ 5 ' echoes hp helper-start ok?  hp helper-live?  open# -> false false fds-now }T
: no-pipe ( -- false ) false ;   ' no-pipe ' pipe-open replace-word
T{ 5 ' echoes hp helper-start  hp helper-live?  open# -> outcome-full false fds-now }T
hp helper-free
[then]
[then]
cr .( src/lib/helper.fs: all tests passed) cr bye
