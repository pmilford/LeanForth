\ Unit tests of src/lib/copies.fs: items done by copies, several at once: the messages and
\ the printed texts of those that end well, throw, die, loop, sleep, take memory or say too
\ much; that a copy holds no pipe of another's; what each process sees of the others. Every
\ copy ends within seconds, by its limits or with this process.
include ../support/tester.fs
require ../../src/lib/copies.fs
include ../support/copy-coverage.fs
include ../support/open-files.fs
lf-lib order+ lf-lib-private order+
decimal

create cs /copies allot
process-copies? [if]
T{ 2 9 cs copies-init  process-dumpable?  cs copies-room?  cs copies-running  cs copies-next
   -> outcome-ok false true 0 0 }T
: start ( item xt -- ) cs copy-start throw ;
\ What is told of the next copy that ends: its item, its message's length or -1, whether a
\ limit ended it.
create kept 1000 allot   variable kept#
: next-is ( -- item u over? )
  cs copies-next {: c :} c copy-item
  c copy-message if dup kept# ! 2dup kept swap 1000 min move nip else -1 then
  c copy-over? c copy-done ;
: kept$ ( -- c-addr u ) kept kept# @ ;
: square ( n slab -- ) >r dup * u>decimal r> slab-append throw ;
T{ 7 ' square start next-is kept$ s" 49" compare -> 7 2 false 0 }T
\ A copy hears Ctrl-C, which is held while it is made: what it holds then is 0.
: tells-held ( n slab -- )
  nip >r  interrupts-held dup interrupts-back  interrupts and u>decimal r> slab-append throw ;
T{ 1 ' tells-held start next-is kept$ s" 0" compare -> 1 1 false 0 }T
\ Two at once, no third; each ends in its own time.
: slow-square ( n slab -- ) 300 ms square ;
T{ 11 ' slow-square start 5 ' square start cs copies-room? cs copies-running
   next-is next-is cs copies-next -> false 2 5 2 false 11 3 false 0 }T
\ What is printed comes apart, on both channels, also from one that dies.
: prints ( n slab -- ) s" x" rot slab-append throw  ." said " . stdout flush-file throw s" , and" stderr write-file throw ;
: printed-is ( c-addr u -- flag ) cs copies-next dup >r copy-printed 2swap compare 0= r> copy-done ;
T{ 3 ' prints start  s" said 3 , and" printed-is -> true }T
: dies-saying ( n slab -- ) 2drop ." so far" -1 throw ;
T{ 3 ' dies-saying start  s" so far" printed-is -> true }T
\ No message: a THROW, a signal, an end of its own with 0, each also after it had one.
: throws ( n slab -- ) square 5 throw ;
T{ 4 ' throws start next-is -> 4 -1 false }T
: crashes ( n slab -- )   \ this copy's own number, and a signal to itself
  square 0 39 call-1 11 62 call-2 drop 1000 ms ;
T{ 4 ' crashes start next-is -> 4 -1 false }T
: leaves ( n slab -- ) square 0 process-end ;
T{ 4 ' leaves start next-is -> 4 -1 false }T
\ A long message, whole, while another's is read; one longer than there is room for.
: long ( n slab -- ) nip >r here 300000 7 fill here 300000 r> slab-append throw ;
: both-long ( -- flag n ) next-is 2>r next-is 2r> d= -rot + ;
T{ 1 ' long start 2 ' long start both-long -> true 3 }T
T{ kept# @ -> 300000 }T
T{ kept 999 + c@ -> 7 }T
\ What a copy prints is read before anybody waits for the copy (copies-heard): one that
\ prints more than a pipe holds goes on, and is not taken.
: says-much ( n slab -- ) 2drop 100000 0 do ." x" loop stdout flush-file drop 20000 ms ;
: printed-0 ( -- n ) 0 cs cs-copy copy-printed nip ;
: read-up-to ( n -- flag )   \ so many bytes, within some ten seconds
  500 0 do cs copies-heard  printed-0 over = if drop true unloop exit then  20 ms loop drop false ;
T{ 1 ' says-much start  100000 read-up-to  cs copies-running  cs copies-stop -> true 1 }T
\ More text or more message than there is room for: no message, by a limit, also when the
\ message itself came whole.
: room! ( n slab -- ) dup slab-free 1 -rot slab-init throw ;
: rooms! ( printed message -- )
  2 0 do 2dup i cs cs-copy copy-text room! i cs cs-copy copy-output room! loop 2drop ;
: talks ( n slab -- ) square 100000 0 do ." x" loop ;
50000 copy-most rooms!  T{ 4 ' talks start next-is -> 4 -1 true }T
copy-most 50000 rooms!  T{ 4 ' long start next-is -> 4 -1 true }T
copy-most copy-most rooms!  T{ 4 ' talks start next-is -> 4 2 false }T
\ The limits: processor time, time by the clock, memory; none of them this process's.
: spins ( n slab -- ) 2drop begin again ;
: sleeps ( n slab -- ) 2drop 20000 ms ;
: grows ( n slab -- ) 2drop 200000000 allocate throw drop 1 process-end ;
: fits ( n slab -- ) 1000000 allocate throw drop square ;
\ (No upper limit by a clock below 10 s here: on a busy machine a copy can wait for seconds,
\ and its processor time can jump. That the limit of 1 s ended it, and not the harder one
\ some seconds after it, is told by the signal.)
50000000 1 0 cs copies-limits!
T{ 1 ' spins start next-is -> 1 -1 true }T
create spent-by 3 cells allot
: spent-next ( -- signal )
  cs copies-next {: c :}  c copy-spent  c copy-item cells spent-by + !
  c copy-status status-signal 0= if 0 then  c copy-done ;
: spins-told ( -- flag )   \ ended by the limit of 1 s, the time of each told as its own
  spent-by 3 cells erase  1 ['] spins start 2 ['] square start
  spent-next spent-next max signal-cpu =
  spent-by cell+ @ 900000 >= and  spent-by 2 cells + @ spent-by cell+ @ < and ;
\ (Three tries: with 47 processes for 10 processors it failed once, 2026-12-30, and then
\ not in 100; a processor time that jumps past both limits ends the copy by signal 9.)
: one-of-three? ( xt -- flag )
  3 0 do dup execute if drop true unloop exit then loop drop false ;
T{ ' spins-told one-of-three? -> true }T
T{ 1 ' grows start cs copies-next dup copy-status status-code rot copy-done -> 99 true }T
T{ 1 ' fits start next-is -> 1 1 false }T
\ A copy that is limited makes copies too: one that may take more than its maker may is
\ begun all the same, with what the maker has left.
create inner /copies allot
: maker ( n slab -- )
  2drop 2 5 inner copies-init throw  2000000000 0 0 inner copies-limits!
  2 ['] fits inner copy-start throw  3 ['] grows inner copy-start throw
  true 2 0 do inner copies-next {: c :}
    c copy-status status-code drop  c copy-item 3 = 99 and =  and  c copy-done loop
  7 and process-end ;
100000000 0 0 cs copies-limits!
T{ 1 ' maker start  cs copies-next dup copy-status status-code rot copy-done -> 7 true }T
50000000 1 0 cs copies-limits!
\ Signal 9 that this process did not send is no limit of the copy's own, unless its
\ processor time was used up (the system's last word on that is signal 9 too).
: killed ( n slab -- ) 2drop 0 39 call-1 signal-kill 62 call-2 drop ;
: killed-after ( us -- over? )   \ told to have worked so long
  1 ['] killed start cs copies-next {: c :}  c copy-spent-cell !  c copy-over?  c copy-done ;
T{ 1 ' killed start next-is -> 1 -1 false }T
T{ 999999 killed-after 1000000 killed-after -> false true }T
0 0 0 cs copies-limits!
T{ 1000000 killed-after -> false }T
\ What a copy took for itself is told, and not what it has from this process.
: takes ( n slab -- ) 2drop 40000000 allocate throw 40000000 1 fill ;
60000000 allocate throw constant of-ours  of-ours 60000000 1 fill
T{ 1 ' takes start cs copies-next dup copy-own swap copy-done 40000000 55000000 within -> true }T
of-ours free throw
0 0 3 cs copies-limits!
T{ 1 ' sleeps start 2 ' square start next-is next-is -> 2 1 false 1 -1 true }T
0 0 5 cs copies-limits!
\ A copy is closed to the others and holds none of their pipes: its own two, the three every
\ process has, and no more; it is the first that the system ends when memory is short.
: next-fd ( -- fd ) pipe-open drop dup fd-close over fd-close drop ;
: tells ( n slab -- )
  nip >r process-dumpable? 1 and u>decimal r@ slab-append throw
  open# [char] a + here c! here 1 r> slab-append throw ;
: told ( -- c-addr u ) next-is 2drop drop kept$ ;
T{ 1 ' tells start told here place  2 ' sleeps start 3 ' tells start told here count compare -> 0 }T
T{ kept c@ -> char 0 }T
T{ next-is cs copies-next -> 2 -1 true 0 }T
\ Exactly the three standard ones, Gforth's two and the pipe of its message, whatever this
\ process has open: not the way to its score, by which a copy could make the system end this
\ process first, nor a pipe that nobody told the copies of.
: own-fds ( n slab -- ) nip >r fds-open dup >r 0 ?do drop loop r> 1- r> square ;
: beside-events ( n -- n' ) [ [defined] epiper ] [if] 2 + [then] ;
pipe-open drop constant way-in constant way-out
T{ 1 ' own-fds start told  4 beside-events dup * u>decimal compare -> 0 }T
\ It cannot write there by the number either: nothing comes to this process.
: writes-there ( n slab -- ) s" forged" way-in fd-write-all drop square ;
create asked 1 cells allot
: came? ( -- flag ) way-out asked poll-fd! asked 1 0 polls-wait 0> ;
T{ 1 ' writes-there start next-is came? -> 1 1 false false }T
\ Its standard input is empty, and what stands in this process's is still there, also when
\ a copy opens that by its number.
: input-of ( n slab -- ) nip >r pad 9 0 fd-read pad swap 0 max r> slab-append throw ;
: through-0 ( n slab -- )
  2drop s" /proc/self/fd/0" w/o open-file throw s" forged" rot write-file drop ;
: input-is ( fd -- ) 0 fd-onto drop ;
: with-input ( i*x xt -- j*x )   \ this process's standard input is that pipe
  way-in s" real" rot fd-write-all drop
  0 32 call-1 {: xt old :}  way-out input-is
  xt catch  old input-is  old fd-close throw ;
: input-told ( -- c-addr u ) 1 ['] input-of start told ;
: none-told ( -- u flag ) input-told nip came? ;
T{ ' none-told with-input -> 0 true }T
: through-told ( -- item u over? ) 1 ['] through-0 start next-is ;
T{ ' through-told with-input  pad 9 way-out fd-read pad swap s" realreal" compare
   -> 1 0 false 0 }T
way-in fd-close way-out fd-close
\ Gforth's own pipe of events, from which it executes what it reads, is not shared: what a
\ copy puts into its own does not come to this process nor to a later copy, and what waits in
\ this process's does not come to a copy. Each copy's works for itself.
[defined] epiper [if]
create events 1 cells allot   variable loud#   variable token
: loud ( -- ) 1 loud# +! ;   ' loud token !
: event-waits ( -- n ) epiper @ fileno events poll-fd! events 1 0 polls-wait ;
: event+ ( -- ) token 1 cells epipew @ fileno fd-write-all drop ;
: event-off ( -- ) event-waits if pad 1 cells epiper @ fileno fd-read drop then ;
: sends ( n slab -- )   \ the events it finds, then those after one of its own
  nip event-waits 10 * event+ event-waits + swap square ;
: sent-is ( -- waits u flag ) event-waits 1 ['] sends start next-is 2drop drop kept$ s" 1" compare 0= ;
T{ sent-is event-waits  1 ms loud# @ -> 0 true 0 0 }T
T{ event+ sent-is event-waits event-off event-waits -> 1 true 1 0 }T
[then]
\ The set-up: done in the copy, whose memory is closed by then, and there alone. The score
\ of this process is what it was.
variable set-up  0 set-up !
:noname ( -- ) process-dumpable? 0= oom-score 1000 = and if 6 set-up ! then ; cs copies-setup!
: tells-it ( n slab -- ) 2drop set-up @ cs cs-work square ;
oom-score constant own-score
T{ 1 ' tells-it start next-is kept$ s" 36" compare set-up @ -> 1 2 false 0 0 }T
T{ oom-score own-score = process-dumpable? own-score 1000 < -> true false true }T
\ A process whose score cannot be changed makes no copy: that would end after this one.
: score-to ( fid -- fid' ) cs cs-score @ swap cs cs-score ! ;
T{ s" /dev/full" w/o open-file throw score-to  1 ' square cs copy-start
   swap score-to close-file -> outcome-full 0 }T
\ A copy that leaves a process of its own, which holds its pipes open: not waited for. (Its
\ message is that process's number, by which the test ends it.)
: child-holds ( n slab -- )
  nip process-fork ?dup 0= if 60000 ms 0 process-end then  u>decimal rot slab-append throw ;
0 0 20 cs copies-limits!  ' noop cs copies-setup!
: seconds-of ( xt -- u ) utime 2>r execute utime 2r> d- 1000000 um/mod nip ;
: held ( -- over? ) 1 ['] child-holds start next-is nip nip ;
T{ ' held seconds-of 30 < -> false true }T
T{ 0 0 kept$ >number nip nip 0= swap signal-kill 62 call-2 -> true 0 }T
\ How often a copy is looked for: seldom while it holds a pipe, soon when it has closed
\ both. One that closes them 40 ms before its end is given within 150 ms, at the best of
\ ten tries (with one fixed look of 200 ms never).
: shuts-early ( n slab -- ) 2drop 3 next-fd max 1 do i fd-close loop 40 sleep-ms 0 process-end ;
: until-shut ( k -- )   \ that pipe of the first copy, at most some 5 s
  1000 0 do dup cells 0 cs cs-copy copy-fds + @ 0< ?leave  5 cs looked loop drop ;
T{ cs look-ms  1 ' shuts-early start cs look-ms  0 until-shut 1 until-shut cs look-ms  next-is
   -> copy-look-ms copy-look-ms copy-end-ms 1 -1 false }T
T{ copy-end-ms 0> -> true }T
: stays ( n slab -- ) 2drop 20000 sleep-ms ;   \ one that has closed its pipes decides
T{ 1 ' shuts-early start 2 ' stays start  0 until-shut 1 until-shut cs look-ms  cs copies-stop
   -> copy-end-ms }T
: shuts-one ( n slab -- ) 2drop 1 fd-close 2 fd-close 20000 sleep-ms ;
T{ 1 ' shuts-one start  1 until-shut  0 cs cs-copy copy-fds 2@ 0< swap 0<  cs look-ms   \ (the message's
   cs copies-stop -> false true copy-look-ms }T                                      \ pipe is still open)
: best-end-us ( -- us )
  -1 10 0 do 1 ['] shuts-early start  steady-us next-is 2drop drop steady-us swap - umin loop ;
T{ best-end-us 40000 150000 within -> true }T
T{ cs copies-running cs copies-free -> 0 }T
\ No copy: no room for one, nothing the system gives. Nothing is left open.
: limits-of ( limit -- soft hard ) 0 swap 0 scratch-new nr-prlimit call-4 drop scratch cell-pair@ ;
: with-limit ( i*x xt soft limit -- j*x )
  {: xt soft limit :}  limit limits-of {: old hard :}  soft hard limit process-limit! drop
  xt catch  old hard limit process-limit! drop throw ;
6 constant limit-processes
2 9 cs copies-init drop
: tried ( -- outcome ) 1 ['] square cs copy-start ;
: with-files ( n -- outcome ) ['] tried next-fd rot + limit-files with-limit ;
next-fd constant fd-then
T{ 0 with-files 1 with-files 2 with-files ' tried 0 limit-processes with-limit next-fd fd-then =
   -> outcome-invalid outcome-full outcome-full outcome-full true }T
T{ tried tried tried next-is next-is next-fd -> outcome-ok outcome-ok outcome-invalid 1 1 false 1 1 false next-fd }T
\ No descriptor for an empty input: said, and the input stays as it is.
: no-input ( -- flag ) ['] input-none next-fd limit-files with-limit ;
T{ no-input  next-fd fd-then = -> false true }T
\ One that can have no event pipe of its own ends before its work: here two pipes are what
\ this process may still have. Without Gforth's pipe there is none to make.
: message? ( copy -- flag ) copy-message dup if nip nip then ;
[defined] epiper [if]
T{ 4 with-files  cs copies-next dup message? swap dup copy-status status-code rot copy-done
   -> outcome-ok false 99 true }T
T{ 6 with-files next-is -> outcome-ok 1 1 false }T
: without-pipe ( -- flag n )   \ n: how many descriptors it took
  epiper @ epiper off  next-fd events-anew next-fd rot - rot epiper ! ;
T{ without-pipe -> true 0 }T
: without-events ( fd -- flag ) epiper @ epiper off  swap events-fd?  swap epiper ! ;
epiper @ fileno constant event-fd
T{ event-fd events-fd?  event-fd without-events  0 events-fd? -> true false false }T
[then]
\ A limit that the system does not let a copy set: no message.
:noname ( -- ) 1 1 limit-cpu process-limit! drop ; cs copies-setup!  0 5 0 cs copies-limits!
T{ tried next-is -> outcome-ok 1 -1 false }T
cs copies-free
\ Many, each of its own item; no descriptor is left.
3 9 cs copies-init drop
next-fd constant fd-before
: all-squares ( -- sum )   \ of the messages' lengths, of 1 to 20
  0 20 0 do
    begin cs copies-room? 0= while next-is drop nip + repeat  i 1+ ['] square start loop
  begin cs copies-running while next-is drop nip + repeat ;
T{ all-squares next-fd fd-before = -> 48 true }T
\ For a caller with work of its own: none has ended, and no wait; then the one that has.
: now-is ( -- item | 0 ) cs copies-now dup if dup copy-item swap copy-done then ;
: soon-is ( -- item )   \ asked every 20 ms, at most 30 s
  1500 0 do now-is ?dup if unloop exit then 20 ms loop 0 ;
T{ now-is  11 ' slow-square start now-is  soon-is now-is cs copies-running -> 0 0 11 0 0 }T
\ The clock of a copy stops when its work is done: a message that is read late is whole.
0 0 3 cs copies-limits!
T{ 1 ' long start 4500 ms next-is -> 1 300000 false }T
0 0 0 cs copies-limits!
cs copies-free
: init-and-free ( -- outcome ) 1 9 cs copies-init cs copies-free ;
T{ next-fd init-and-free init-and-free rot next-fd = -> 0 0 true }T
\ Threads: none may run beside when a copy is made; the workers of a pool that was stopped
\ are gone, also those that the system counts for a moment more (one of 200 pools, seen).
require ../../src/lib/task.fs
task-host task-threads = [if]
create beside /copies allot
: tenth ( n slab -- ) 2drop ;
: copy-tried ( -- outcome )
  1 ['] tenth beside copy-start dup ok? if beside copies-next copy-done then ;
: pools-over ( n -- n' )   \ how often no copy was made after one
  0 swap 0 ?do pool-start throw pool-stop copy-tried ok? 0= if 1+ then loop ;
T{ 1 9 beside copies-init  pool-start throw copy-tried  pool-stop  1000 pools-over
   beside copies-free -> outcome-ok outcome-invalid 0 }T
\ SIGTERM ends a process at once also when it comes while a copy is made: Gforth's handler
\ calls the C library's exit, which waited for ever for the locks of its fork, taken once
\ there has been a second thread (7 of 25 such processes hung).
: copies-made-on ( -- )
  pool-start throw pool-stop
  begin process-fork dup 0= if 0 process-end then process-ended drop again ;
: pid-of-maker ( -- pid ) process-fork dup 0= if process-dies-with-parent drop copies-made-on then ;
: ends-in ( ms pid -- flag )
  {: pid :}  begin pid process-ended-now 0= while
    1- dup 0= if drop pid process-stop pid process-ended 2drop false exit then  1 sleep-ms
  repeat 2drop true ;
: told-to-end ( ms -- flag )
  pid-of-maker {: pid :}  sleep-ms  pid 15 nr-kill call-2 drop  5000 pid ends-in ;
\ (An end by C's exit moves the place in this very file, which the copy shares.)
: never-ended ( n -- n' )
  source-id file-position throw 2>r  0 swap 0 ?do 20 i + told-to-end 0= if 1+ then loop
  2r> source-id reposition-file throw ;
T{ 30 never-ended -> 0 }T
\ Ctrl-C while a copy is made: heard when its number is noted, so that it can be ended.
variable strikes?
: struck-fork ( copies -- pid )
  drop process-fork  dup 0>  strikes? @ and if getpid 2 nr-kill call-2 drop then ;
' struck-fork ' fork-scored replace-word
: lasts ( item -- ) drop 60000 sleep-ms ;
: struck-start ( -- ior ) 7 ['] lasts cs ['] copy-start catch dup if nip nip nip then ;
T{ 1 9 cs copies-init  strikes? on struck-start strikes? off  cs copies-running
   cs copies-stop cs copies-running  cs copies-free -> outcome-ok -28 1 0 }T
[then]
\ Counted for longer than the first look: asked again.
variable looks
: gone-late ( -- n ) 1 looks +!  looks @ 3 > if 1 else 2 then ;
' gone-late ' threads-now replace-word
T{ 0 looks !  1 9 cs copies-init  7 ' square start next-is 2drop drop  looks @  cs copies-free
   -> outcome-ok 5 }T
\ Where the system does not tell the number no copy is made, and nobody waits for it.
: untold ( -- 0 ) 1 looks +! 0 ;
' untold ' threads-now replace-word
T{ 0 looks !  1 9 cs copies-init  7 ' square cs copy-start  looks @  cs copies-free
   -> outcome-ok outcome-invalid 2 }T
: alone ( -- 1 ) 1 ;
' alone ' threads-now replace-word
\ A process closed before is not opened for a moment, also not by a copy that makes copies:
\ what opens a process counts how often it did.
variable opened#   0 opened# !
: dumpable-noted! ( flag -- flag' ) dup if 1 opened# +! then
  1 and pr-set-dumpable swap nr-prctl call-2 0= ;
' dumpable-noted! ' process-dumpable! replace-word
T{ next-fd 1 9 cs copies-init  opened# @ process-dumpable? -> next-fd outcome-ok 0 false }T
T{ 7 ' square start next-is kept$ s" 49" compare -> 7 2 false 0 }T
cs copies-free
\ A copy's own copy: the same message; it can close the way of its maker's.
create inner /copies allot
: own-shut ( -- ) cs copies-own-shut ;
: counts ( n slab -- ) nip >r open# opened# @ 100 * + u>decimal r> slab-append throw ;
: in-inner ( xt -- c-addr u )
  1 9 inner copies-init throw  ['] own-shut inner copies-setup!
  1 swap inner copy-start throw  inner copies-next copy-message 0= throw ;
: through ( n slab -- ) nip ['] counts in-inner rot slab-append throw ;
1 9 cs copies-init drop
\ (Both have the pipe their message goes into and no other: as many, and none opened.)
T{ 1 ' counts start next-is 2drop drop kept$ here place
   1 ' through start next-is kept$ here count compare -> 1 here c@ false 0 }T
\ One that was stopped hears no alarm; its maker ends it, by the clock, and says so.
: stops ( n slab -- ) 2drop 0 39 call-1 19 nr-kill call-2 drop 60000 ms ;
0 0 1 cs copies-limits!
T{ 1 ' stops start next-is cs copies-next -> 1 -1 true 0 }T
0 0 0 cs copies-limits!  cs copies-free
2 9 cs copies-init drop
\ One over its time whose message has come, but is not read yet, is waited for.
variable late   0 0 1 cs copies-limits!
: long-ago ( copy -- ) 0 over copy-since !  dup ?stopped copy-late @ late ! ;
T{ 6 ' square start  300 ms  ' long-ago cs copies-each  late @  next-is
   -> false 6 2 false }T
0 0 0 cs copies-limits!
\ The time of day set forward while one works: none is late by that.
[defined] replace-word [if]
variable set-forward
: day-time ( -- d ) utime set-forward @ s>d d+ ;
' day-time ' wall-clock replace-word
: asked-late ( copy -- ) dup ?stopped copy-late @ late ! ;
0 0 1 cs copies-limits!
T{ 11 ' slow-square start  660000000 set-forward !  ' asked-late cs copies-each  late @
   next-is  0 set-forward ! -> false 11 3 false }T
0 0 0 cs copies-limits!
[then]
\ All of them ended at once, whatever they do: long before they would end.
: sleeps ( n slab -- ) 2drop 20000 ms ;
: seconds-to-stop ( -- n ) steady-us cs copies-stop steady-us swap - 1000000 / ;
T{ 1 ' sleeps start 2 ' stops start  seconds-to-stop 10 <  cs copies-running -> true 0 }T
T{ 7 ' square start next-is -> 7 2 false }T   \ and there is room again
\ One that has ended and is not done yet: the system can have given its number to another
\ program, so nobody is ended by it. Until it is done it is given again, with its message.
T{ 7 ' square start  cs copies-next dup copy-pid @  cs copies-next 2 pick =  cs copies-running
   -> cs copies-next let-go true 1 }T
[defined] replace-word [if]
variable signalled
: counted-stop ( pid -- flag ) drop 1 signalled +! true ;
' counted-stop ' process-stop replace-word
[then]
T{ cs copies-stop  cs copies-running  cs copies-room? -> 0 true }T
[defined] replace-word [if]  T{ signalled @ -> 0 }T  [then]
cs copies-free
\ A system that gives no way to the score makes no copies: it could stop this process first.
: opens-again ( flag -- flag ) 1 and pr-set-dumpable swap nr-prctl call-2 0= ;
true opens-again drop
\ (Here the way to the score is opened, which a process closed before does not do: it is shut.)
T{ next-fd init-and-free next-fd rot = -> 0 true }T   true opens-again drop
: no-score ( -- 0 ) 0 ;
' no-score ' oom-score-open replace-word
T{ next-fd 2 9 cs copies-init swap next-fd = -> outcome-unsupported true }T
\ Nor does one that does not say whether this process is closed: that is no yes.
: unsaid ( a nr -- r ) 2drop -1 ;
' unsaid ' call-1 replace-word
T{ 2 9 cs copies-init  process-closed? -> outcome-unsupported false }T
[else]
T{ 2 9 cs copies-init  process-closed? -> outcome-unsupported false }T
[then]
cr .( src/lib/copies.fs: all tests passed) cr bye
