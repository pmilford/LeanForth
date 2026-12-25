\ Unit tests of waiting on stacks of its own (src/rt/tasks.fs, "suspend"; plan 9.4.9a, slice
\ S1), in the classes of docs/development/TEST_COVERAGE_REVIEW.md, beside tests/rt/tasks.fs,
\ which has the rules that hold on every host. Results: waits that end in another order than
\ they began, which one stack cannot do; 300 promises in a chain, 900 waits one in the other,
\ the bound at each place in five; a thunk waited for; the order of tasks and waiters, and
\ both ways in which a task could be kept waiting for ever. State: what is a waiter's own
\ given back (its task, heartbeats and streams, BASE, the context), the loops'
\ areas used again, no waiter left by the shutdown. Refusals: a THROW that goes to the newest
\ waiter, a deadlock, one waiter too many, a wait while the kernel is at work though an
\ older waiter could go on, or while Forth compiles, a waiter left before the second check.
\ No memory for an area, Ctrl-C and the line on standard error: tests/rt/test_waits.py.
\ A host without areas (Gforth 0.7.3) has one stack: nothing to test here.
include ../support/tester.fs
include ../support/checks.fs
: lf-rt-check ( -- ) ;
require ../../src/rt/sync.fs
lf-rt order+ lf-rt-private order+
areas? 0= [if] cr .( tests/rt/waits.fs: no areas on this host, nothing tested) cr bye [then]

: refused ( i*x xt -- code ) catch >r depth 0 ?do drop loop r> ;
\ xt run with as many waits as there may be.
: at-most ( xt -- code ) waiters @ >r waiters-most waiters ! refused r> waiters ! ;
: spawn ( xt -- t ) 1 0 alloc-closure 0 box task-spawn ;
create log 64 cells allot   variable log#
: log-clear ( -- ) 0 log# ! ;
: logged ( n -- ) log# @ cells log + ! 1 log# +! ;
: log@ ( -- n1 .. nk ) log# @ 0 ?do i cells log + @ loop ;
: resolve ( p -- ) 0 box swap io-promise-resolve drop ;
: await ( p -- ) promise-m-result @ wait-for ;
: length ( list -- n ) 0 swap begin @ ?dup while swap 1+ swap repeat ;
0 value p1  0 value p2  0 value p3  0 value ta  0 value tb
: promises ( -- ) io-promise-new to p1 io-promise-new to p2 io-promise-new to p3 ;
init-task-manager

\ ---- Two tasks that wait for each other by turns: neither wait is inside the other.
: first-of-two ( w -- v ) drop 1 logged p1 await 3 logged p2 resolve 5 box ;
: second-of-two ( w -- v ) drop 2 logged p1 resolve p2 await 4 logged 6 box ;
: two ( -- v1 v2 ) promises log-clear
  ['] first-of-two spawn to ta ['] second-of-two spawn to tb
  ta task-get tb task-get ;
T{ two log@ waiters @ -> 5 box 6 box 1 2 3 4 0 }T
\ The areas stopped are used again.
T{ idle-loops length two 2drop idle-loops length = -> true }T

\ ---- 300 tasks, each waiting for the next one's promise; the last is resolved by none of
\ them, so all wait at once.
300 constant many
create chain many 1+ cells allot
: link ( n -- p ) cells chain + @ ;
variable deepest
: linked ( n w -- v ) drop unbox  waiters @ deepest @ max deepest !
  dup 1+ link await  link resolve  0 box ;
: links ( -- ) many 1+ 0 do io-promise-new chain i cells + ! loop
  many 0 do i box ['] linked 2 fixed-1 0 box task-spawn drop loop ;
: last-link ( w -- v ) drop many link resolve 0 box ;
T{ 0 deepest !  links ' last-link spawn drop  0 link await  deepest @ waiters @ -> many 0 }T

\ ---- A task that spawns the next one and waits for it, 900 deep: each such wait passes over
\ the queue's first twice, so the bound comes in the middle, where a wait is over and has to
\ let the queue go first. And 5 deep, with the bound at each place in it.
: nested ( n w -- v ) recursive drop unbox ?dup if
  1- box ['] nested 2 fixed-1 0 box task-spawn task-get-own drop then 0 box ;
: nest ( n -- ) box 0 box nested drop ;
T{ 0 passed ! 900 nest waiters @ -> 0 }T
: nests ( -- ) passed-most 5 + passed-most 24 - do i passed ! 5 nest loop ;
T{ nests waiters @ -> 0 }T

\ ---- What is a waiter's own comes back, whatever ran meanwhile.
variable own-task  variable own-beats  variable own-base  variable own-stream  variable main-beats
: owner ( w -- v ) drop  55 heartbeats!  7 box streams !  hex  p1 await
  current-task @ own-task !  heartbeats@ own-beats !  base @ own-base !
  streams @ own-stream !  decimal  0 streams !  0 box ;
: meddler ( w -- v ) drop  99 heartbeats!  9 box streams !  p1 resolve  p2 await
  0 streams !  0 box ;
: ends ( w -- v ) drop p2 resolve 0 box ;
: owned ( -- ) promises ['] owner spawn to ta ['] meddler spawn to tb ['] ends spawn drop
  33 heartbeats!  ta wait-for  heartbeats@ main-beats !  tb task-get drop ;
T{ 3 box streams !  owned
   own-task @ ta = own-beats @ own-base @ own-stream @ -> true 55 16 7 box }T
T{ streams @ main-beats @ current-task @ base @ -> 3 box 33 0 10 }T
0 streams !
\ A task begins with the BASE and the context of the waiter, also in an area used before.
1 cells context-record: mine
variable seen-base  variable seen-mine
: reads ( w -- v ) drop base @ seen-base ! mine @ seen-mine ! 0 box ;
: read-hex ( -- ) hex ['] reads spawn task-get drop decimal ;
T{ 5 mine ! read-hex seen-base @ seen-mine @ -> 16 5 }T
\ A task that begins ends the count of waits ended without one; the end of this wait is the first.
: begins ( w -- v ) drop 0 box ;
T{ 5 handovers ! ' begins spawn task-get drop handovers @ -> 1 }T
\ After handovers-most such ends in a row a line on standard error, seen here on the screen
\ (its text: tests/rt/test_waits.py).
: stuck ( w -- v ) drop handovers-most 1- handovers ! p1 resolve 0 box ;
T{ promises ' stuck spawn drop p1 await handovers @ handovers-most = -> true }T
\ And with streams of its own: none yet.
: no-stream ( w -- v ) drop streams @ own-stream ! 0 box ;
T{ 3 box streams ! ' no-stream spawn task-get drop own-stream @ streams @ -> 0 3 box }T
0 streams !

\ ---- A THROW out of a task goes to the newest waiter, though an older one waits too; that
\ one goes on when its own wait is over.
: thrower ( w -- v ) drop 77 throw ;
: catcher ( w -- v ) drop
  ['] thrower spawn ['] task-get catch nip logged  p1 resolve 0 box ;
T{ promises log-clear ' catcher spawn drop p1 await log@ waiters @ wait-ior @ -> 77 0 0 }T
\ None takes it: it comes to the main program through the task between.
: passes-on ( w -- v ) drop ['] thrower spawn task-get ;
T{ ' passes-on spawn ' task-get refused waiters @ current-task @ -> 77 0 0 }T

\ ---- The order. While one waits as before: the queue's first. The newest waiter whose wait
\ is over goes on before an older one, and before a task is begun.
: waits-1 ( w -- v ) drop p1 await 1 logged 0 box ;
: waits-2 ( w -- v ) drop p1 await 2 logged 0 box ;
: frees ( w -- v ) drop p1 resolve 0 box ;
: logs-4 ( w -- v ) drop 4 logged p2 resolve 0 box ;
T{ promises log-clear ' waits-1 spawn drop ' waits-2 spawn drop ' frees spawn drop
   ' logs-4 spawn drop  p2 await drain log@ -> 2 1 4 }T
\ Outside a task the queue goes first in, first out, a woken one in its place.
: logs-2 ( w -- v ) drop 2 logged 0 box ;
: logs-3 ( x w -- v ) 2drop 3 logged 0 box ;
T{ promises log-clear ' logs-2 spawn drop
   ' logs-3 2 0 alloc-closure 0 box task-pure 0 box 0 io-map-task drop ' logs-4 spawn drop
   p2 await log@ -> 2 3 4 }T
\ That is asked of the waiter, not of current-task, which in a loop used again is the task of
\ a waiter gone on before: here opens's, when the main program is the only waiter left.
: opens ( w -- v ) drop p2 await p3 resolve 0 box ;
: ends-3 ( x w -- v ) 2drop 3 logged p1 resolve 0 box ;
: queues ( w -- v ) drop p3 await  ['] logs-2 spawn drop
  ['] ends-3 2 0 alloc-closure 0 box task-pure 0 box 0 io-map-task drop 0 box ;
T{ promises log-clear ' opens spawn drop ' queues spawn drop ' logs-4 spawn drop
   p1 await drain log@ -> 4 2 3 }T
\ Two tasks that hand promises to and fro, 5,000 times: a queued third one has its turn after
\ passed-most choices, and so has the one that waits longest.
5000 constant rounds
create as rounds cells allot   create bs rounds cells allot   variable round  variable third
: a-of ( n -- addr ) cells as + ;   : b-of ( n -- addr ) cells bs + ;
: balls ( -- ) rounds 0 do io-promise-new i a-of ! io-promise-new i b-of ! loop ;
: hands ( w -- v ) drop
  rounds 0 do i round ! i a-of @ resolve i b-of @ await loop 0 box ;
: gives-back ( w -- v ) drop rounds 0 do i a-of @ await i b-of @ resolve loop 0 box ;
: third-one ( w -- v ) drop round @ third ! p1 resolve 0 box ;
: to-and-fro ( -- round ) promises balls 0 passed !
  ['] hands spawn drop ['] gives-back spawn drop ['] third-one spawn drop
  p1 await third @ ;
T{ to-and-fro 0 passed-most within -> true }T
\ (The main program's wait was over then, the oldest: it went on before the two had ended.)
T{ round @ 0 2 passed-most * within waiters @ -> true 2 }T
T{ drain round @ waiters @ -> rounds 1- 0 }T
\ Chains in which each task, woken at once, starts the next and waits for what only a queued
\ one can do: that one has its turn long before there are too many waiters, also when it is
\ the last of twenty, queued behind the other chains.
create ps 600 cells allot   create stopped 20 cells allot
: p-of ( k -- p ) cells ps + @ ;   : stopped-of ( k -- addr ) cells stopped + ;
defer polls ( k x w -- v )
: polled ( k -- ) box ['] polls 3 fixed-1 0 box task-pure 0 box 0 io-map-task drop ;
:noname ( k x w -- v ) 2drop unbox  waiters @ deepest @ max deepest !
  dup stopped-of @ if drop else dup polled p-of await then 0 box ; is polls
: stops-it ( k w -- v ) drop unbox  true over stopped-of !  p-of resolve  0 box ;
: begins-chain ( k w -- v ) drop unbox  dup polled
  dup box ['] stops-it 2 fixed-1 0 box task-spawn drop  p-of await  0 box ;
: chains ( n -- deepest ) 0 passed !  0 deepest !  dup 0 ?do
    io-promise-new i cells ps + !  false i stopped-of !
    i box ['] begins-chain 2 fixed-1 0 box task-spawn drop
  loop drop  drain  deepest @ ;
\ (Raise passed-most only with waiters-most: a turn must come while there is room.)
T{ passed-most 3 * waiters-most < -> true }T
T{ 1 chains 0 passed-most 2* within  20 chains 0 waiters-most within  waiters @
   -> true true 0 }T
\ 510 nested waits, and then 600 tasks that each wait for what a woken one gives: Lean ends it.
: gives ( k x w -- v ) 2drop unbox p-of resolve 0 box ;
: asks ( k w -- v ) drop unbox
  dup box ['] gives 3 fixed-1 0 box task-pure 0 box 0 io-map-task drop  p-of await 0 box ;
create asked 600 cells allot
: ask-all ( -- ) 600 0 do io-promise-new i cells ps + !
    i box ['] asks 2 fixed-1 0 box task-spawn i cells asked + ! loop
  600 0 do i cells asked + @ task-get drop loop ;
: sinks ( n w -- v ) recursive drop unbox ?dup
  if 1- box ['] sinks 2 fixed-1 0 box task-spawn task-get drop else ask-all then 0 box ;
T{ 0 passed ! 510 box 0 box sinks unbox drain waiters @ -> 0 0 }T
\ Two tasks that wake each other, one looking now and then at a task that never ends: the main
\ program, which waits longest, goes on all the same.
variable every   variable look-round   variable enough   io-promise-new constant never
create as 2000 cells allot   create bs 2000 cells allot
: pairs ( -- ) 2000 0 do io-promise-new as i cells + !  io-promise-new bs i cells + ! loop ;
: looks ( i -- ) every @ mod 0= if
  17 0 do never promise-m-result @ io-get-task-state drop loop then ;
: throws-ball ( w -- v ) drop 2000 0 do i look-round !  i 100 = if p1 resolve then
    enough @ if as i cells + @ resolve leave then
    i looks  as i cells + @ resolve  bs i cells + @ await loop 0 box ;
: returns-ball ( w -- v ) drop 2000 0 do as i cells + @ await
    bs i cells + @ resolve  enough @ if leave then loop 0 box ;
: goes-on-at ( every -- round ) every !  promises pairs  false enough !  0 passed !
  ['] throws-ball spawn drop  ['] returns-ball spawn drop
  p1 await  true enough !  look-round @  drain ;
T{ 50 goes-on-at 100 100 passed-most 2* + within -> true }T
\ A task that starts another and waits for it, again and again.
: nothing ( w -- v ) drop 0 box ;
: starts ( w -- v ) drop
  rounds 0 do i round ! ['] nothing spawn task-get-own drop loop 0 box ;
T{ promises 0 passed ! ' starts spawn drop ' third-one spawn drop p1 await
   third @ 0 passed-most within  round @ 0 2 passed-most * within -> true true }T
drain

\ ---- A thunk that a waiting task computes: a second task waits for it, and it runs once. One
\ that forces itself can never be computed.
0 value lazy   variable lazy-runs
: computes ( w -- v ) drop 1 lazy-runs +! p1 await 3 box ;
: forces ( w -- v ) drop lazy thunk-get unbox logged 0 box ;
: thunk-of ( xt -- ) 1 0 alloc-closure mk-thunk to lazy ;
T{ promises log-clear 0 lazy-runs ! ' computes thunk-of ' forces spawn drop ' forces spawn drop
   ' frees spawn drop drain log@ lazy-runs @ waiters @ -> 3 3 1 0 }T
: selfish ( w -- v ) drop lazy thunk-get ;
T{ ' selfish thunk-of lazy ' thunk-get refused waiters @ -> rt-deadlock 0 }T
\ A computation that ends with a THROW, while another task waits for the thunk: the THROW
\ goes out as it is. When the computing task catches it, the thunk never has a value.
: fails ( w -- v ) drop p1 await 77 throw ;
: catches ( w -- v ) drop lazy ['] thunk-get catch nip logged 0 box ;
: thunk-fails ( xt -- ) >r promises log-clear ['] fails thunk-of
  r> spawn drop ['] forces spawn drop ['] frees spawn drop ;
T{ ' forces thunk-fails ' drain refused log@ waiters @ wait-ior @ -> 77 0 0 }T
T{ ' catches thunk-fails ' drain refused log@ waiters @ wait-ior @ -> rt-deadlock 77 0 0 }T

\ ---- A reference that a waiting task has taken: get, take and swap wait until it is back.
0 value ref
: ref-held ( w -- v ) drop ref st-ref-take unbox  p1 await  1+ box ref swap st-ref-put ;
: ref-got ( w -- v ) drop ref st-ref-get unbox logged 0 box ;
: ref-modified ( w -- v ) drop ref dup st-ref-take unbox 10 * box st-ref-put ;
: ref-swapped ( w -- v ) drop ref 7 box st-ref-swap unbox logged 0 box ;
: held-first ( xt -- ) promises log-clear spawn drop ;
: then-freed ( -- n ) ['] frees spawn drop drain waiters @ ;
T{ 5 box st-mk-ref to ref  ' ref-held held-first ' ref-got spawn drop then-freed log@ -> 0 6 }T
T{ ' ref-held held-first ' ref-modified spawn drop then-freed ref st-ref-get unbox -> 0 70 }T
T{ ' ref-held held-first ' ref-swapped spawn drop then-freed log@ ref st-ref-get unbox
   -> 0 71 7 }T
\ One that takes what it has taken itself: nobody can put it back.
T{ ref st-ref-take drop ref ' st-ref-get refused waiters @ ref 5 box st-ref-put -> rt-deadlock 0 0 box }T

\ ---- Locks that a waiting task has. Each log is in the order in which they are had.
0 value m   0 value cv
: got ( n -- 0box ) logged 0 box ;
: unlocks ( -- ) m io-basemutex-unlock drop ;
: lock-held ( w -- v ) drop m io-basemutex-lock drop  p1 await  1 got unlocks ;
: lock-wanted ( w -- v ) drop m io-basemutex-lock drop  2 got unlocks ;
T{ io-basemutex-new to m  ' lock-held held-first ' lock-wanted spawn drop ' lock-wanted spawn drop
   then-freed log@ m state @ -> 0 1 2 2 0 }T
\ A recursive one: had twice by its task, not by another; the try of another gets nothing.
: rec-unlocks ( -- ) m io-baserecmutex-unlock drop ;
: rec-held ( w -- v ) drop m io-baserecmutex-lock drop m io-baserecmutex-lock drop
  p1 await  rec-unlocks  m io-baserecmutex-try-lock got  rec-unlocks rec-unlocks ;
: rec-tried ( w -- v ) drop m io-baserecmutex-try-lock 10 + got ;
: rec-wanted ( w -- v ) drop m io-baserecmutex-lock drop  2 got rec-unlocks ;
T{ io-baserecmutex-new to m  ' rec-held held-first ' rec-tried spawn drop ' rec-wanted spawn drop
   then-freed log@ m state @ -> 0 10 1 2 0 }T
T{ m io-baserecmutex-try-lock m io-baserecmutex-try-lock m state @ rec-unlocks rec-unlocks -> 1 1 2 }T
\ A sync task runs on the stack of the one that ends its wait, so it has the lock too, in the
\ main program and in a task; a task on other stacks has not.
: rec-again ( x w -- v ) 2drop m io-baserecmutex-lock drop  m state @ got  rec-unlocks ;
: sync-of ( xt p -- ) >r 2 0 alloc-closure r> io-promise-result-opt 0 box 1 io-map-task drop ;
: rec-under ( -- ) m io-baserecmutex-lock drop  p2 resolve  1 logged rec-unlocks ;
: rec-under-task ( w -- v ) drop rec-under 0 box ;
T{ promises log-clear ' rec-again p2 sync-of rec-under log@ m state @ -> 2 1 0 }T
T{ ' rec-under-task held-first ' rec-again p2 sync-of drain log@ m state @ waiters @ -> 2 1 0 0 }T
\ A shared one: a second reader has it at once, a writer after both, a reader after him.
: read-held ( w -- v ) drop m io-basesharedmutex-read drop  p1 await
  1 got  m io-basesharedmutex-unlock-read drop ;
: read-wanted ( w -- v ) drop m io-basesharedmutex-read drop
  2 got  m io-basesharedmutex-unlock-read drop ;
: write-wanted ( w -- v ) drop m io-basesharedmutex-write drop  p2 await
  3 got  m io-basesharedmutex-unlock-write drop ;
: frees-2 ( w -- v ) drop p2 resolve 0 box ;
T{ io-basesharedmutex-new to m  ' read-held held-first ' read-wanted spawn drop
   ' write-wanted spawn drop ' frees spawn drop ' read-wanted spawn drop ' frees-2 spawn drop
   drain waiters @ log@ m state @ -> 0 2 1 3 2 0 }T
\ A second writer waits for the first; a reader who has waited is counted, so a writer after
\ him waits until he lets go.
: writes ( w -- v ) drop m io-basesharedmutex-write drop  p1 await
  1 got  m io-basesharedmutex-unlock-write drop ;
T{ ' writes held-first ' write-wanted spawn drop ' frees-2 spawn drop ' frees spawn drop
   drain waiters @ log@ m state @ -> 0 1 3 0 }T
: read-kept ( w -- v ) drop m io-basesharedmutex-read drop  m state @ logged  p2 await
  2 got  m io-basesharedmutex-unlock-read drop ;
: writes-3 ( w -- v ) drop m io-basesharedmutex-write drop
  3 got  m io-basesharedmutex-unlock-write drop ;
T{ ' writes held-first ' read-kept spawn drop ' frees spawn drop p1 await
   ' writes-3 spawn drop ' frees-2 spawn drop drain waiters @ log@ m state @ -> 0 1 1 2 3 0 }T

\ Written, while a reader, a writer and a reader wait in that order: after the first reader
\ the second reads too, and the writer, though older than he, comes after both.
: reads-kept ( w -- v ) drop m io-basesharedmutex-read drop  p2 await
  m state @ got  m io-basesharedmutex-unlock-read drop ;
: writes-9 ( w -- v ) drop m io-basesharedmutex-write drop
  m state @ 10 + got  m io-basesharedmutex-unlock-write drop ;
T{ io-basesharedmutex-new to m  ' writes held-first ' reads-kept spawn drop ' writes-9 spawn drop
   ' reads-kept spawn drop ' frees spawn drop p1 await ' frees-2 spawn drop
   drain waiters @ log@ m state @ -> 0 1 2 1 9 0 }T

\ ---- Who gives back what another waits for, and wants it again at once, lets him have it: a
\ lock of each kind and a reference. Before each time he ends the wait of a partner, whose
\ turn is not the other's; and what he waits for comes from the queue, so passed-most does
\ not end it. turns-most: the wanter never had it.
1000 constant turns-most
defer grab ( -- )   defer lets-go ( -- )   variable got-it   variable turns   0 value news
: opens-it ( p w -- v ) drop resolve 0 box ;
: works-a-while ( -- ) io-promise-new dup inc  dup ['] opens-it 2 fixed-1 0 box task-spawn drop
  await ;
: tells ( -- ) news io-promise-new to news resolve ;
: enough? ( -- flag ) got-it @ turns @ turns-most >= or ;
: turn ( -- ) works-a-while tells lets-go ;
: takes-turns ( w -- v ) drop grab p1 await  turn
  begin enough? 0= while 1 turns +! grab turn repeat tells 0 box ;
: partner ( w -- v ) drop begin news await enough? until 0 box ;
: wanter ( w -- v ) drop grab true got-it ! lets-go 0 box ;
: fair-with ( grab-xt lets-go-xt -- turns waiters ) is lets-go is grab
  io-promise-new to news  false got-it !  0 turns !  ['] takes-turns held-first
  ['] wanter spawn drop ['] partner spawn drop then-freed turns @ swap ;
: base-locks ( -- ) m io-basemutex-lock drop ;
: rec-locks ( -- ) m io-baserecmutex-lock drop ;
: write-locks ( -- ) m io-basesharedmutex-write drop ;
: write-unlocks ( -- ) m io-basesharedmutex-unlock-write drop ;
: ref-takes ( -- ) ref st-ref-take drop ;
: ref-puts ( -- ) ref 5 box st-ref-put drop ;
T{ io-basemutex-new to m ' base-locks ' unlocks fair-with -> 0 0 }T
T{ io-baserecmutex-new to m ' rec-locks ' rec-unlocks fair-with -> 0 0 }T
T{ io-basesharedmutex-new to m ' write-locks ' write-unlocks fair-with -> 0 0 }T
T{ ' ref-takes ' ref-puts fair-with -> 0 0 }T
\ He who has it now asks for it again and again until the giver, who goes on after unlock,
\ has told him to end: the giver has his turn, though the lock is free each time.
: spins ( w -- v ) drop
  begin grab lets-go enough? 0= while 1 turns +! repeat 0 box ;
: gives-then-tells ( w -- v ) drop grab p1 await lets-go true got-it ! 0 box ;
: spin-with ( grab-xt lets-go-xt -- turns waiters ) is lets-go is grab
  false got-it !  0 turns !  ['] gives-then-tells held-first  ['] spins spawn drop
  then-freed turns @ swap ;
T{ io-basemutex-new to m ' base-locks ' unlocks spin-with -> 0 0 }T
T{ io-baserecmutex-new to m ' rec-locks ' rec-unlocks spin-with -> 0 0 }T
T{ io-basesharedmutex-new to m ' write-locks ' write-unlocks spin-with -> 0 0 }T
T{ ' ref-takes ' ref-puts spin-with -> 0 0 }T
\ Two that take it by turns, and a third who waited before either came back for it.
\ (The second turn is of the one who had begun to wait.)
: takes-again ( w -- v ) drop
  begin enough? 0= while grab 1 turns +! works-a-while lets-go repeat 0 box ;
: third-waits ( -- turns waiters ) false got-it !  0 turns !
  ['] takes-again held-first ['] wanter spawn drop ['] takes-again spawn drop
  then-freed turns @ swap ;
T{ io-basemutex-new to m ' base-locks is grab ' unlocks is lets-go third-waits -> 2 0 }T
\ He goes on without a switch while unswitched runs, while Forth compiles, and with no room
\ for one more wait.
: lock-waited ( -- ) io-basemutex-new to m  promises log-clear  base-locks
  ['] lock-wanted spawn drop ['] frees spawn drop  p1 await ;
: no-switch ( xt -- code same broken ) switches @ >r execute switches @ r> = pin-broken? ;
: lets-go-pinned ( -- code ) ['] unlocks ['] unswitched refused ;
: lets-go-compiling ( -- code ) ] ['] unlocks refused postpone [ ;
: lets-go-full ( -- code ) ['] unlocks at-most ;
T{ lock-waited ' lets-go-pinned no-switch drain log@ -> 0 true false 2 }T
T{ lock-waited ' lets-go-compiling no-switch drain log@ -> 0 true false 2 }T
T{ lock-waited ' lets-go-full no-switch drain log@ -> 0 true false 2 }T
\ Else at once: the other has had the lock before unlock comes back, and has stepped aside
\ in his turn.
T{ lock-waited unlocks log@ m state @ waiters @ drain waiters @ -> 2 0 1 0 }T
\ A THROW of the one who has it comes to him who gave it.
: takes-and-throws ( w -- v ) drop base-locks 77 throw ;
T{ io-basemutex-new to m promises base-locks ' takes-and-throws spawn drop ' frees spawn drop
   p1 await ' unlocks refused m state @ waiters @ -> 77 1 0 }T

\ ---- A condition variable: a wait lets the lock go and has it again after a notification.
variable made-n
: consumes ( w -- v ) drop m io-basemutex-lock drop
  begin made-n @ 2 < while cv m io-condvar-wait drop repeat
  -2 made-n +!  m state @ got unlocks ;
: produces ( w -- v ) drop m io-basemutex-lock drop
  1 made-n +!  cv io-condvar-notify-one drop  unlocks 0 box ;
: producers ( n -- ) 0 ?do ['] produces spawn drop loop ;
T{ io-basemutex-new to m  io-condvar-new to cv  0 made-n !
   ' consumes held-first ' consumes spawn drop  4 producers
   drain waiters @ log@ made-n @ m state @ -> 0 1 1 0 0 }T
\ None notifies: a deadlock, the lock free.
T{ promises m io-basemutex-lock drop cv m ' io-condvar-wait refused waiters @ m state @
   -> rt-deadlock 0 0 }T

\ ---- Looks: the looker is put aside, so a task that its looks began can wait for what it
\ makes after them.
: look-at ( t n -- ) 0 ?do dup io-get-task-state drop loop drop ;
: asks-looker ( w -- v ) drop 1 logged p1 await 2 got ;
T{ promises log-clear ' asks-looker spawn dup to ta 40 look-at 5 logged p1 resolve ta task-get drop
   log@ waiters @ -> 1 5 2 0 }T
\ Two that look at each other until each has said that it goes on.
variable a-on   variable b-on
: looks-until ( flag-addr -- ) begin dup @ 0= while never promise-m-result @ io-get-task-state drop
  repeat drop ;
: looks-a ( w -- v ) drop p1 await  b-on looks-until  true a-on ! 1 got ;
: looks-b ( w -- v ) drop p1 await  true b-on !  a-on looks-until 2 got ;
T{ promises log-clear false a-on ! false b-on ! ' looks-a spawn drop ' looks-b spawn drop
   then-freed log@ -> 0 1 2 }T
\ With nothing else there, or while Forth compiles, a look only reads.
T{ switches @ never promise-m-result @ 100 look-at switches @ = -> true }T
: compiled-looks ( -- ) ] ta 40 look-at postpone [ ;
T{ promises log-clear ' asks-looker spawn to ta compiled-looks log# @ pin-broken?
   p1 resolve drain log@ -> 0 false 1 2 }T
\ Nor does one stop the run where there is no room for one more wait.
: looks-full ( -- code ) looks-restart [: never promise-m-result @ 40 look-at ;] at-most ;
T{ lock-waited ' looks-full no-switch unlocks drain log@ -> 0 true false 2 }T

\ ---- A sleep outside unswitched is a place where other tasks run (IO.sleep).
: rested ( w -- v ) drop 0 box ;
: nap ( ms -- ) ['] rested 1 0 alloc-closure dbg-sleep drop ;
: us-of ( xt -- us ) utime 2>r execute utime 2r> d- drop ;
\ A loop of the file's own that sleeps until its task has written something: P1 of the done
\ check of 2026-12-24. (100 rounds are the test's bound, for a loop that would not end.)
variable written
: writes ( w -- v ) drop true written ! 0 box ;
: until-written ( -- rounds ) 0 begin written @ 0= over 100 < and while 1 nap 1+ repeat ;
T{ false written !  ' writes spawn  until-written 100 <  swap task-get drop  waiters @ -> true 0 }T
\ A dropped task that sleeps until it is canceled, by the shutdown at the latest, for it holds
\ itself as Lean's does: others go on meanwhile (K2 there).
variable naps
: until-canceled ( w -- v ) drop
  begin io-check-canceled 0= naps @ 1000 < and while 1 naps +! 1 nap repeat  8 logged 0 box ;
: one-more ( w -- v ) drop 1 nap 7 logged 0 box ;
T{ log-clear 0 naps !  ' until-canceled spawn drop  ' one-more spawn task-get drop  log@
   finalize-task-manager log@ naps @ 1000 < waiters @ -> 7 7 8 true 0 }T
init-task-manager
\ Of two sleepers the one that is due first goes on first, though it began last: both sleep at
\ the same time, and each has its time.
: long-nap ( w -- v ) drop 400 nap 2 logged 0 box ;
: short-nap ( w -- v ) drop 20 nap 1 logged 0 box ;
: both-nap ( -- ) ['] long-nap spawn ['] short-nap spawn task-get drop task-get drop ;
T{ log-clear ' both-nap us-of 400000 < log@ waiters @ -> false 1 2 0 }T
\ With another task to run, the sleeper has its whole time all the same.
T{ log-clear ' logs-4 spawn drop  [: 30 nap ;] us-of 30000 < log@ -> false 4 }T
\ Neither way executes what stands in Gforth's event pipe (tests/rt/io.fs).
[defined] epiper process-copies? and [if]
variable from-pipe   : planted ( -- ) 1 from-pipe +! ;   create token ' planted ,
: with-token ( xt -- n ) token 1 cells epipew @ fileno fd-write-all drop
  execute from-pipe @  1 ms ;
T{ 0 from-pipe !  [: 5 nap ;] with-token  ' both-nap with-token  from-pipe @ -> 0 1 2 }T
[then]
\ Alone, while unswitched runs, or with no room for one more wait, it only sleeps.
: only-slept ( xt -- slept? switched? ) switches @ >r us-of 9000 < 0= switches @ r> <> ;
T{ [: 10 nap ;] only-slept -> true false }T
T{ log-clear ' logs-4 spawn drop  [: [: 10 nap ;] unswitched ;] only-slept log@ pin-broken?
   -> true false false }T
T{ [: [: 10 nap ;] at-most drop ;] only-slept log@ drain log@ -> true false 4 }T

\ ---- The shutdown: tasks that wait go on to their end; one that never can is a deadlock.
T{ promises log-clear ' first-of-two spawn drop ' second-of-two spawn drop
   finalize-task-manager log@ waiters @ -> 1 2 3 4 0 }T
init-task-manager
T{ promises ' waits-1 spawn drop ' finalize-task-manager refused waiters @ -> rt-deadlock 0 }T
init-task-manager

\ ---- One waiter too many: refused before anything has changed.
variable before
: loops ( -- n ) idle-loops length ;
variable loops-before
T{ loops loops-before ! promises switches @ before ! ' frees spawn drop p1 promise-m-result @ ' wait-for
   at-most loops loops-before @ = waiting @ switches @ before @ = -> rt-many-waits true 0 true }T
T{ p1 await waiters @ -> 0 }T

\ ---- The locks. An older waiter could go on (its wait is over), no task is queued: no switch
\ is made while unswitched runs, and the alarm is set.
: pinned-wait ( -- ) p2 await ;
: checks ( w -- v ) drop  p1 resolve  switches @ before !  loops
  ['] pinned-wait ['] unswitched catch nip logged
  loops = logged  switches @ before @ = logged  pin-broken? logged  0 box ;
T{ promises log-clear ' checks spawn drop p1 await drain log@
   -> rt-internal-panic true true true }T
false pin-broken !
\ The count sees a switch, too, that is made past the first lock.
: past-it ( -- ) false pinned ! p1 await ;
: frees-now ( w -- v ) drop 0 task-runs ! p1 resolve 0 box ;
T{ promises 0 task-runs !  ' frees-now spawn drop ' past-it ' unswitched refused pin-broken?
   -> rt-internal-panic true }T
false pin-broken !
\ While Forth compiles.
: compiling ( -- ) ] ['] pinned-wait catch postpone [ throw ;
T{ promises ' compiling refused pin-broken? waiters @ -> rt-internal-panic true 0 }T
false pin-broken !
\ Before the second check none may wait.
T{ ?none-waits pin-broken? -> false }T
T{ 1 waiters ! ' ?none-waits refused pin-broken? -> rt-internal-panic true }T
0 waiters !  false pin-broken !

cr .( tests/rt/waits.fs: all tests passed) cr
bye
