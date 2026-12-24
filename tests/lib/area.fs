\ Unit tests of src/lib/area.fs, stacks of their own for a word, outside the checker,
\ in the classes of docs/development/TEST_COVERAGE_REVIEW.md. Interfaces: the public
\ words and hidden helpers, the header's example. Results: the four stacks, the THROW
\ frame and the return addresses kept over a switch, areas that go to each other, the
\ running area gone to. Refusals: no memory for an area; each stack's overflow and
\ underflow as the THROW it is on the main stacks, the area usable afterwards. State:
\ the user variables an area starts with, those that are lent to it, all of them kept
\ over switches that are not nested, the text of <# #> and the input its own.
\ Resources: 5,000 areas and a million switches. A word that returns or lets a THROW
\ out ends the process: tests/lib/test_area.py. A host without areas refuses. Loaded
\ under HEX: the module must not depend on BASE. T{ }T checks results and depth.
include ../support/tester.fs
include ../support/checks.fs
hex require ../../src/lib/area.fs base @ decimal constant base-after-load

T{ base-after-load -> 16 }T
\ ---- The interface (ADR 0010).
T{ [defined] areas? [defined] area-new [defined] area-go [defined] area-lend
   [defined] area-self -> true true true true true }T
T{ [defined] area-set [defined] area-start [defined] user-copied [defined] lent
   -> false false false false }T
T{ area-refused area-ended -> -4102 -4103 }T

areas? [if]
area-self constant home
65536 constant room
: made ( xt -- area ) room room room room area-new throw ;

\ ---- The header's example: two words that take turns.
variable n
: counts ( -- ) begin 1 n +! home area-go again ;
' counts made constant counter
T{ counter area-go counter area-go n @ -> 2 }T

\ ---- The stacks. A new area's are empty; what lies on either side stays there.
variable seen
: depths ( -- ) begin depth fdepth + seen ! home area-go again ;
' depths made constant shallow
T{ 7 8 shallow area-go seen @ -> 7 8 0 }T
: summed ( a b -- c ) {: a b | c :} a b + to c  home area-go  a b * c + ;
: sums ( -- ) begin 3 4 1.5e summed f>s + seen ! home area-go again ;
' sums made constant summer
: main-sums ( a b -- c ) {: a b :} 0.25e summer area-go a b * f>s + ;
T{ 0 seen ! 5 6 main-sums seen @ -> 30 0 }T
T{ 5 6 main-sums seen @ -> 30 20 }T
\ An area may stop deep in calls: each call goes on after the switch.
: deep ( n -- n' ) dup if 1- recurse 1+ else home area-go then ;
: deeps ( -- ) begin 500 deep seen ! home area-go again ;
' deeps made constant diver
T{ 0 seen ! diver area-go seen @ diver area-go seen @ -> 0 500 }T
\ An area goes to another one; the last comes home.
variable trail
: step ( n -- ) trail @ 10 * + trail ! ;
: seconds ( -- ) begin 2 step home area-go again ;
' seconds made constant second
: firsts ( -- ) begin 1 step second area-go 3 step home area-go again ;
' firsts made constant first
T{ 0 trail ! first area-go trail @ first area-go trail @ -> 12 123 }T
\ The running area gone to goes on at once.
T{ 9 home area-go area-self home = -> 9 true }T

\ ---- THROW. The frame is each area's own: a CATCH left open here does not catch there.
defer risky
variable code
: guards ( -- ) begin ['] risky catch code ! home area-go again ;
: tried ( xt area -- n ) swap is risky area-go code @ ;
' guards made constant guarded
: fails ( -- ) -13 throw ;
: stops ( -- ) home area-go fails ;
T{ ' fails guarded tried -> -13 }T
T{ 0 code ! ' stops guarded tried guarded area-go code @ -> 0 -13 }T
: both ( -- ) guarded area-go -77 throw ;
T{ 0 code ! ' stops is risky ' both catch code @ guarded area-go code @ -> -77 0 -13 }T

\ ---- Overflows and underflows of each stack, and the area after each of them.
: data-over ( -- ) 0 begin dup again ;
: data-under ( -- ) begin drop again ;
: return-over ( -- ) recurse 1 drop ;
: float-over ( -- ) 1e begin fdup again ;
: locals-over ( n -- ) dup 2dup {: a b c d :} a recurse b c d 2drop drop ;
: one-local ( -- ) 1 locals-over ;
T{ ' data-over guarded tried -> -3 }T
T{ ' data-under guarded tried -> -4 }T
T{ ' return-over guarded tried -> -5 }T
T{ ' float-over guarded tried -> -44 }T
T{ ' one-local guarded tried -> -2058 }T
T{ ' noop guarded tried -> 0 }T
\ Each stack has the size asked for: a return stack larger than the others.
: digs ( n -- ) dup if 1- recurse else drop then 1 drop ;
: far ( -- ) 50000 digs ;
' guards room dup 16 * room room area-new throw constant far-return
' guards room room dup 16 * room area-new throw constant far-float
T{ ' far guarded tried ' far far-return tried ' far far-float tried -> -5 0 -5 }T
: floats ( -- ) 20000 0 ?do 1e loop 20000 0 ?do fdrop loop ;
T{ ' floats guarded tried ' floats far-float tried -> -44 0 }T

\ ---- The user variables: an area's own, as they were when it was made, until lent.
1 cells context-record: marked
variable based  variable mark  variable owned
: looks ( -- )
  begin base @ based ! marked @ mark ! lf-owner @ owned ! home area-go again ;
11 marked !
' looks made constant looker
context-new throw constant other
lf-context @ constant main-context
other context-use 22 marked !  5 lf-owner !
T{ hex looker area-go decimal based @ mark @ owned @ -> 10 11 0 }T
T{ hex looker area-lend looker area-go decimal based @ mark @ owned @ -> 16 22 5 }T
0 lf-owner !  main-context context-use
T{ looker area-lend looker area-go based @ mark @ owned @ base @ -> 10 11 0 10 }T
\ Switches that are not nested: each word goes on with what it stopped with.
: hexes ( -- )
  begin base @ hex home area-go base @ based ! base ! home area-go again ;
' hexes made constant hexer
T{ hexer area-go base @ 8 base ! hexer area-go base @ decimal based @ -> 10 8 16 }T
: moves ( -- ) begin other context-use home area-go marked @ mark ! home area-go again ;
' moves made constant mover
T{ mover area-go marked @ mover area-go marked @ mark @ -> 11 11 22 }T
\ Output: an area stops inside a string that it collects, home prints to its own.
create heard 16 allot  variable heard#
: heard! ( c-addr u -- ) dup heard# ! heard swap move ;
: collects ( -- )
  begin [: ." one" home area-go ." two" ;] $tmp heard! home area-go again ;
' collects made constant collector
: between ( -- ) collector area-go ." mid" collector area-go ;
T{ ' between $tmp s" mid" compare heard heard# @ s" onetwo" compare -> 0 0 }T
\ The same with the file that output goes to.
s" /dev/null" w/o open-file throw constant nowhere
variable seen-file
: files ( -- )
  begin [: home area-go outfile-id seen-file ! ;] nowhere outfile-execute
  home area-go again ;
' files made constant filer
: at-home? ( -- flag ) outfile-id stdout = ;
T{ filer area-go at-home? filer area-go at-home? seen-file @ nowhere =
   -> true true true }T
\ Output lent: new work prints where the running area does.
: speaks ( -- ) begin ." there" outfile-id seen ! home area-go again ;
' speaks made constant speaker
: both-speak ( -- ) ." here " speaker area-lend speaker area-go ;
T{ ' both-speak >string-execute s" here there" compare -> 0 }T
T{ ' both-speak $tmp s" here there" compare -> 0 }T
T{ ' both-speak nowhere outfile-execute seen @ nowhere = -> true }T
speaker area-lend
\ The text of <# #> is each area's own.
create text 8 allot
: digits ( -- ) begin 98 0 <# # # home area-go #> text swap move home area-go again ;
' digits made constant digiter
T{ digiter area-go 1234 0 <# # # # # #> nip digiter area-go text 2 s" 98" compare
   -> 4 0 }T
\ So are the strings of a THROW: two areas that hold one would both free it.
: strings ( -- ) begin stored-backtrace @ error-stack @ or seen ! home area-go again ;
T{ ' fails catch ' strings made area-go seen @ -> -13 0 }T
\ EVALUATE in an area reads its own text and leaves the caller's input alone.
: evals ( -- ) begin s" 6 7 * seen !" evaluate home area-go again ;
' evals made constant evaluator
T{ 0 seen ! evaluator area-go seen @ -> 42 }T
\ Its own input is empty, not the text that is read while it is made, freed later.
: sources ( -- ) begin source nip seen ! home area-go again ;
' sources made constant sourcer
T{ sourcer area-go seen @ -> 0 }T

\ ---- Resources: no memory for so large an area; many areas and switches.
T{ ' noop 1 60 lshift dup dup dup area-new -> 0 area-refused }T
\ A size of no page, a negative one, and four whose sum overflows; one stack at a time.
: refused? ( u-data u-return u-float u-locals -- flag )
  {: d r f l :} ['] noop d r f l area-new area-refused = swap 0= and ;
T{ 0 room room room refused? room 1 room room refused? room room -1 room refused?
   room room room -4096 refused? -> true true true true }T
T{ 1 62 lshift dup dup dup refused? -> true }T
\ An area lacks a guard page (Linux refused it, test_area.py): each stack's is asked for.
lf-lib-private >order
' noop made constant lacking
: lacks? ( user-addr -- flag )   \ the page at that stack's upper end taken for a readable one
  lacking 's dup @ >r  pad over !  lacking if-guarded 0=  swap r> swap ! ;
T{ lacking guarded? sp0 lacks? rp0 lacks? fp0 lacks? lp0 lacks? lacking guarded?
   -> true true true true true true }T
T{ pad guard? lp0 lacking end-guard? -> false true }T
T{ 0 if-guarded lacking if-guarded -> 0 lacking }T
\ The one below the data stack: a copy of the area's page of user variables has none after it.
pagesize 3 * allocate throw pagesize naligned constant copied  lacking copied pagesize move
T{ copied if-guarded -> 0 }T
\ Sizes that are no whole pages (on gforth-fast some bytes at a stack's top are the engine's).
T{ ' noop room 1+ room 1+ room 1+ room 1+ area-new nip -> 0 }T
\ Reading them is no THROW to tell: no backtrace is stored of it, and of the next one it is.
action-of store-backtrace constant storing   variable stores
: counted-store ( -- ) 1 stores +! storing execute ;
: guards-read ( -- flag ) 0 stores ! lacking guarded? stores @ 0= and ;
: next-told ( -- n ) 0 stores ! ['] fails catch drop stores @ ;
' counted-store is store-backtrace
T{ guards-read next-told -> true 1 }T
storing is store-backtrace
previous
: grid ( n -- ) 0 ?do ['] counts made area-go loop ;
T{ 0 n ! 5000 grid n @ -> 5000 }T
: turns ( n -- ) 0 ?do counter area-go loop ;
T{ 0 n ! 1000000 turns n @ -> 1000000 }T
\ What an area says before it ends the process (which test_area.py lets it do): here a line on
\ standard error, and the program goes on.
lf-lib-private >order ' error-said previous constant says
T{ -13 says execute -> }T
[else]
\ ---- A host without areas: refusals, nothing left on the stack.
T{ area-self ' noop 1 2 3 4 area-new -> 0 0 area-refused }T
T{ 0 ' area-go catch nip -> area-refused }T
T{ 0 area-lend -> }T
[then]

cr .( src/lib/area.fs: all tests passed) cr
bye
