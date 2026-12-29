\ Unit tests of src/lib/helper.fs: a copy of this process that answers one question after
\ the other: from its own state, long texts, after a wrong, a late, a double or a cut
\ answer, when it dies, and what it has open. Every helper is stopped here.
include ../support/tester.fs
require ../../src/lib/helper.fs
include ../support/copy-coverage.fs
include ../support/open-files.fs
lf-lib order+ lf-lib-private order+
decimal

create hp /helper allot
process-copies? [if]
open# constant fds-before
T{ 7 hp helper-init  hp helper-live?  s" x" hp helper-ask  10 hp helper-answer
   -> outcome-ok false outcome-full false }T
: begun ( xt -- ) 5 swap hp helper-start throw ;
: say ( c-addr u -- ) hp helper-ask throw ;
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
hp helper-stop  T{ s" 1" hp helper-ask -> outcome-full }T
' adds begun  T{ s" 1" say s" 106" heard? -> true }T
\ It ends by itself when its questions end, and what it leaves is a message of copies.fs.
: counts ( item slab -- ) >r drop 0 begin hp helper-question while
    2drop 1+ s" " hp helper-reply drop repeat u>decimal r> slab-append throw ;
hp helper-stop  ' counts begun
T{ s" a" say s" " heard? s\" line\n" say s" " heard? -> true true }T
: ended$ ( -- c-addr u ) hp hp-to fd-shut 5000 hp helper-ended copy-message drop ;
T{ ended$ s" 2" compare -> 0 }T
hp helper-stop
\ Long texts both ways, longer than a pipe holds; line feeds and zero bytes.
: echoes ( item slab -- ) 2drop begin hp helper-question while hp helper-reply drop repeat ;
create big 300000 allot  big 300000 10 fill  0 big 77 + c!  1 big 299999 + c!
' echoes begun
T{ big 300000 say big 300000 heard?  s" " say s" " heard? -> true true }T
hp helper-stop
\ No answer: another number, two at once, a text without its frame, a cut one, an end.
: answers-by ( xt -- ) hp helper-question drop 2drop execute 20000 ms ;
: late ( -- ) -1 hp hp-serial +! s" a" hp helper-reply drop ;
: both ( -- )   \ in one piece
  1 1000 hp hp-frame slab-init throw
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
T{ s" q" say s" a" heard?  400 ms s" r" hp helper-ask  s" a" heard? -> true outcome-ok false }T
hp helper-stop
\ A question to one that died finds nobody; this process goes on.
:noname 2drop 0 process-end ; begun
T{ 5000 hp helper-ended copy-status status-code  s" q" hp helper-ask  hp helper-live?
   -> 0 true outcome-full false }T
\ What it said as it ended is still there after a question that found nobody.
:noname ( item slab -- ) nip s" why" rot slab-append throw ; begun
T{ 300 ms s" q" hp helper-ask  hp helper-live?  5000 hp helper-ended copy-message drop s" why" compare
   -> outcome-full false 0 }T
hp helper-stop
\ One that says nothing in time is stopped, and one that goes on is seen to.
T{ :noname 2drop 20000 ms ; 300 refused? -> true }T
:noname 2drop 20000 ms ; begun
T{ 50 hp helper-ended  hp helper-live? -> 0 true }T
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
hp helper-free
T{ open# -> fds-before }T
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
