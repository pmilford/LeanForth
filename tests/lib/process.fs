\ Unit tests of src/lib/process.fs: a copy and how it ends, pipes, the wait for several, the
\ limits, the settings of a process. Every copy made here ends by itself within seconds: each
\ ends when this process does. On a host without them: that every word refuses.
include ../support/scratch.fs
include ../support/tester.fs
require ../../src/lib/proc-status.fs
require ../../src/lib/process.fs
include ../support/copy-coverage.fs
include ../support/open-files.fs
include ../support/scratch.fs
lf-lib order+ lf-lib-private order+
decimal

\ The numbers that process-stop ends something for. (Only this question is tested: the word
\ itself is never called with another number, as 0 and -1 stand for many processes.)
T{ -4194304 process-number?  -1 process-number?  0 process-number?  1 process-number?
   4194304 process-number?  1 32 lshift 5 + process-number? -> false false false false false false }T
T{ 2 process-number?  4194303 process-number? -> true true }T

process-copies? [if]
variable to-us  variable from-it
: channel ( -- ) pipe-open drop to-us ! from-it ! ;
\ xt ( -- n ) run in a copy, which ends with exit code n; its number.
: copy ( xt -- pid )
  process-fork ?dup if nip exit then
  process-dies-with-parent drop catch ?dup if drop 99 then process-end ;
: copied ( xt -- status ) copy process-ended ;
create got 64 allot
: heard ( -- c-addr u ) got 64 from-it @ fd-read got swap ;
variable other   \ a copy's number
: all-done ( -- ) from-it @ fd-close to-us @ fd-close ;

\ How a copy ends: by itself with a code, by a signal, not yet.
T{ :noname 7 ; copied status-code -> 7 true }T
T{ :noname 0 ; copied dup status-code rot status-signal -> 0 true false }T
T{ :noname 255 ; copied status-code -> 255 true }T
T{ :noname -1 throw ; copied status-code -> 99 true }T
: killed ( -- n ) process-signals-plain 1 process-alarm! drop 20000 ms 5 ;
T{ ' killed copied dup status-signal rot status-code -> signal-alarm true false }T
T{ ' killed copy dup process-ended-now swap process-ended status-signal -> false signal-alarm true }T
: over-now ( pid -- status ) begin dup process-ended-now 0= while 10 ms repeat nip ;
T{ :noname 3 ; copy over-now status-code -> 3 true }T
\ The processor time that a copy took, with that of a copy of its own, and not the time it
\ slept; asked of the last one let go.
: burns ( ms -- 0 ) 1000 * cputime d+ d>s + begin cputime d+ d>s over < while repeat drop 0 ;
: spent-ms ( xt -- ms ) copied drop process-spent 1000 / ;
T{ :noname 300 burns ; spent-ms 290 >=  :noname 300 ms 0 ; spent-ms 290 < -> true true }T
: burnt ( -- 0 ) 300 burns ;
: burnt-below ( -- 0 ) ['] burnt copied drop 0 ;
T{ ' burnt-below spent-ms 290 >= -> true }T
\ No such copy: a negative status, which is neither.
T{ 1 process-ended dup 0< swap dup status-code swap status-signal -> true false false }T
T{ 1 process-ended-now swap 0< -> true true }T
\ sleep-ms and file-stat, by the system.
: took ( u -- ms ) utime 2>r sleep-ms utime 2r> d- drop 1000 / ;
T{ 30 took 30 10000 within 0 took 10000 < -> true true }T
\ Its clock never goes back, and a time that is over is not waited for.
T{ steady-us 2* utime drop u< -> true }T   \ (it began with the machine, not in 1970)
T{ steady-us steady-us u> 0 sleep-until  steady-us 5000 + dup sleep-until steady-us u> -> false false }T
\ Signals that cut the system's wait short do not begin it again: a copy sends one every 20 ms,
\ for 4 s at the most, while this process sleeps 100 ms (Gforth handles SIGWINCH, 28).
getpid constant me
: signals ( -- n ) 200 0 do 20 sleep-ms  me 28 62 call-2 drop loop 0 ;
T{ ' signals copy 100 took swap signal-kill 62 call-2 drop
   dup 100 < 0= swap 3000 < -> true true }T
create st /stat allot
T{ s" tests/lib/process.fs" file-opens? s" tests/lib/none" file-opens? -> true false }T
T{ open#  s" tests/lib/process.fs" file-opens? drop  open# = -> true }T   \ (and closed again)
T{ s\" tests/lib\z" drop st true file-stat st stat-mode stat-folder? st stat-mode stat-plain?
   -> 0 true false }T
T{ s\" tests/lib/process.fs\z" drop st false file-stat st stat-mode stat-plain? st stat-size 1000 >
   st stat-links 0> -> 0 true true true }T
T{ s\" /proc/self/exe\z" drop st false file-stat st stat-mode stat-link? -> 0 true }T
T{ s\" /proc/self/exe\z" drop st true file-stat st stat-mode stat-link? -> 0 false }T
T{ s\" /nonexistent\z" drop st true file-stat -> 2 }T
\ A file's bytes at an address without a copy: what is written there is not in the file;
\ what lies there already stays; let go, the address is free. (Bytes 2 to 7 of the file.)
1 44 lshift constant far-off
: self-at ( addr -- flag )
  s" tests/lib/process.fs" r/o open-file throw {: addr fid :}
  addr 8192 fid file-mapped  fid close-file throw ;
: self-start ( -- c-addr u ) far-off 2 + 4 ;
T{ far-off self-at self-start s" Unit" compare -> true 0 }T
T{ s" gone" drop self-start move  self-start s" gone" compare  far-off self-at
   self-start s" gone" compare -> 0 false 0 }T
T{ far-off 8192 file-unmapped  far-off ' c@ catch nip 0<> -> true }T
T{ far-off self-at self-start s" Unit" compare far-off 8192 file-unmapped -> true 0 }T
\ Pages of 0 from the system, to be written to and given back. More than there can be: none.
: zero-ends ( addr u -- x1 x2 ) over @ -rot + 1 cells - @ ;
1048576 zero-pages constant empty-at
T{ empty-at 0<> empty-at 1048576 zero-ends  5 empty-at 8192 + ! empty-at 8192 + @ -> true 0 0 5 }T
T{ empty-at 1048576 file-unmapped  empty-at ' c@ catch nip 0<> -> true }T
T{ 1 62 lshift zero-pages 0 zero-pages -> 0 0 }T
\ The kind of file system (proc's number is $9fa0).
: of-file ( c-addr u xt -- x )
  {: xt :} r/o open-file throw dup xt execute swap close-file throw ;
T{ s" /proc/self/status" ' fid-system of-file  s" tests/lib/process.fs" ' fid-system of-file 0=
   -> $9fa0 false }T
\ An older Linux takes the address for a hint only: a file that lands elsewhere is let go.
lf-lib order+ lf-lib-private order+
T{ far-off self-at  far-off 65536 + 8192 far-off landed?  far-off ' c@ catch nip 0<> -> true false true }T
T{ far-off 8192 -17 landed? -> false }T
previous previous
T{ far-off 1+ self-at -> false }T   \ (no multiple of 4,096)
\ The same file is one whose place, size and both times are the same: the time of the last
\ change too, which no program can set.
create st2 /stat allot
s\" tests/lib/process.fs\z" drop st true file-stat throw
: with-other ( field-xt -- flag )   \ st2 is st but for that cell
  st st2 /stat move  st2 swap execute 1 swap +!  st st2 stat-unchanged? ;
T{ st st2 /stat move  st st2 stat-unchanged? -> true }T
T{ ' stat-which with-other ' stat-bytes with-other ' stat-written-at with-other ' stat-changed-at with-other
   -> false false false false }T
T{ ' stat-link-count with-other ' stat-read-at with-other -> true true }T
T{ st stat-owner process-user =  st stat-mode stat-plain? -> true true }T
\ The rights that new files do not get, and those of before given back.
T{ 63 file-rights! 18 file-rights! swap file-rights! -> 63 18 }T
: same? ( z-addr z-addr2 -- flag )   \ one file, through links and dots
  st2 true file-stat drop  st true file-stat drop  st st2 stat-same? ;
T{ s\" tests/lib\z" drop s\" ./src/../tests/lib/.\z" drop same?  s\" tests/lib\z" drop s\" src/lib\z" drop same?
   s\" /proc/self/cwd/tests/lib/process.fs\z" drop s\" tests/lib/process.fs\z" drop same? -> true false true }T
\ The same of two names: by the text also when no such file is there; one that is there
\ and one that is not are two.
T{ s" tests/lib" s" ./src/../tests/lib/." same-file?  s" tests/lib" s" src/lib" same-file?
   s" /proc/self/cwd/tests/lib/process.fs" s" tests/lib/process.fs" same-file? -> true false true }T
T{ s" tests/lib/process.fs" plain-file?  s" tests/lib" plain-file?  s" /dev/null" plain-file?
   s" none" plain-file? -> true false false false }T
T{ s" none" s" none" same-file?  s" none" s" ./none" same-file?  s" tests" s" none" same-file?
   s" none" s" tests" same-file? -> true false false false }T
T{ s" /dev/null" st2 true name-stat st2 stat-mode stat-stream? st2 stat-mode stat-plain?  8 12 lshift stat-stream?
   1 12 lshift stat-stream?  4 12 lshift stat-stream?  6 12 lshift stat-stream?
   -> 0 true false false true false false }T
T{ errno-there errno>ior  errno-invalid errno>ior -> -529 -534 }T
T{ s" tests/lib" st true name-stat st stat-mode stat-folder?  s" /proc/self/exe" st false name-stat
   st stat-mode stat-link?  s" none" st true name-stat -> 0 true 0 true 2 }T
\ The kind of what has a name, a link itself or what it leads to; of nothing, none.
T{ s" tests/lib" true name-mode stat-folder?  s" /proc/self/exe" false name-mode stat-link?
   s" /proc/self/exe" true name-mode stat-plain?  s" none" true name-mode -> true true true 0 }T
\ The bytes of a plain file; not of a folder, a device, or nothing.
: slurped ( -- ior n flag )   \ this file: freed, its first bytes compared, whether it came
  s" tests/lib/process.fs" file-slurped >r  over 2 s" \ " compare >r  drop free r> r> ;
T{ slurped -> 0 0 true }T
T{ s" tests/lib" file-slurped  s" /dev/null" file-slurped  s" none" file-slurped -> false false false }T
s" closed" scratch-file 2constant closed-file
s" printf x > '" closed-file s+ s" ' && chmod 0 '" s+ closed-file s+ s" '" s+ system
T{ closed-file plain-file?  closed-file file-slurped -> true false }T   \ (one that may not be read)
closed-file delete-file throw
\ Of an open file: the one that was opened, whatever its name is by then.
: opened-stat ( c-addr u -- errno ) r/o open-file throw dup st2 fid-stat swap close-file throw ;
T{ s" tests/lib/process.fs" 2dup st true name-stat -rot opened-stat st st2 stat-same?  st2 stat-mode stat-plain?
   s" /dev/null" opened-stat st2 stat-mode stat-stream? -> 0 0 true true 0 true }T
\ What a link holds, all of it or its beginning; no link; nothing there; no memory.
create link 100 allot
T{ s" /proc/self" link 100 link-text link swap 0 0 2swap >number nip nip nip
   s" /proc/self/cwd" link 3 link-text  s" tests/lib" link 100 link-text  s" none" link 100 link-text
   s" x" drop 1 62 lshift link 100 link-text -> 0 3 -22 -2 -12 }T
\ (A name for which there is no memory: none is that long.)
T{ s" x" drop 1 62 lshift st true name-stat -> 12 }T
T{ st stat-modified nip st stat-accessed nip 1000000000 u< swap 1000000000 u< -> true true }T

\ A copy has the memory of the moment; what either writes the other never sees.
variable shared 1 shared !
T{ :noname 5 shared +! shared @ ; copied status-code shared @ -> 6 true 1 }T

\ A pipe: what is written is read, then the end once every writing end is closed.
channel
T{ s" abc" to-us @ fd-write-all heard s" abc" compare -> true 0 }T
to-us @ fd-close
T{ heard nip -> 0 }T
from-it @ fd-close
T{ got 1 from-it @ fd-read 0< s" x" to-us @ fd-write-all -> true false }T
T{ got 0 to-us @ fd-write-all -> true }T
\ More than a pipe holds, whole, from a copy; and its end though the copy died.
200000 constant much
: says-much ( -- n ) from-it @ fd-close here much 7 fill here much to-us @ fd-write-all if 0 else 1 then ;
: all-heard ( -- n ) 0 begin got 64 from-it @ fd-read dup 0> while + repeat drop ;
channel ' says-much copy other !  to-us @ fd-close
T{ all-heard other @ process-ended status-code -> much 0 true }T  from-it @ fd-close
: says-dies ( -- n ) s" half" to-us @ fd-write-all drop killed ;
channel ' says-dies copy other !  to-us @ fd-close
T{ heard s" half" compare heard nip other @ process-ended status-signal -> 0 0 signal-alarm true }T
from-it @ fd-close
\ fd-onto: a copy's standard output into the pipe.
: says ( -- n ) to-us @ 1 fd-onto if ." said" stdout flush-file drop 0 else 1 then ;
channel ' says copied drop
T{ heard s" said" compare -> 0 }T  all-done
T{ -1 1 fd-onto -> false }T

\ The wait: which of several has something; one passed over; the end counts; none in time.
create polls 3 cells allot
: ready ( -- n f f f ) polls 3 0 polls-wait 3 0 do polls i cells + poll-ready? loop ;
channel  -1 polls poll-fd!  from-it @ polls cell+ poll-fd!  -1 polls 2 cells + poll-fd!
T{ ready -> 0 false false false }T
s" x" to-us @ fd-write-all drop
T{ ready -> 1 false true false }T
heard 2drop to-us @ fd-close  from-it @ polls cell+ poll-fd!
T{ ready -> 1 false true false }T
from-it @ fd-close
T{ polls 0 20 polls-wait -> 0 }T

\ The settings, each in a copy, which says 1 for true.
: said ( flag -- n ) if 1 else 0 then ;
T{ :noname false process-dumpable! process-dumpable? 0= and process-closed? and
   true process-dumpable! process-dumpable? and process-closed? 0= and and said ; copied
   status-code -> 1 true }T
\ (A copy begins with the setting of the moment.)
: inner ( -- n ) process-dumpable? said ;
T{ :noname false process-dumpable! drop ['] inner copied status-code drop ; copied
   status-code -> 0 true }T
\ The score: up, and down again to what it was; no other number than the system's; and once
\ nobody may look in only by the file opened before.
: scored ( n fid -- n' ) over swap oom-score-put  swap oom-score = and said ;
T{ :noname 300 oom-score-open scored ; copied status-code -> 1 true }T
T{ :noname 5000 oom-score-open scored ; copied status-code -> 0 true }T
: up-and-down ( -- n )
  oom-score oom-score-open {: own fid :}  false process-dumpable! drop
  300 fid scored  own fid scored + oom-score-open 0= 4 and + ;
T{ ' up-and-down copied status-code -> 6 true }T
\ A copy begins with it, and does not change its own by that file.
: heir ( -- n )
  oom-score-open {: fid :}  300 fid oom-score-put drop
  [: oom-score 300 = 1 and ;] copied status-code drop ;
T{ ' heir copied status-code -> 1 true }T
T{ :noname 5 9 limit-cpu process-limit! said ; copied status-code -> 1 true }T
T{ :noname 9 5 limit-cpu process-limit! said ; copied status-code -> 0 true }T
T{ :noname 5 5 -1 process-limit! said ; copied status-code -> 0 true }T
T{ 5 5 -1 limit-is? -> false }T
\ Asked for alone: what was set; of no such limit nothing.
: limit-told ( -- n )
  5 9 limit-cpu process-limit! drop  limit-cpu process-limit@ if 9 = swap 5 = and else false then
  1 and  -1 process-limit@ if 2drop else 2 + then ;
T{ ' limit-told copied status-code -> 3 true }T
: no-room ( -- n )
  s" VmSize:" proc-status-bytes 0= if 9 exit then 10000000 + dup limit-memory process-limit!
  1 and 100000000 allocate nip if 2 + then 1000000 allocate nip 0= if 4 + then ;
T{ ' no-room copied status-code -> 7 true }T
: spins ( -- n ) process-signals-plain 1 5 limit-cpu process-limit! drop begin again ;
T{ ' spins copied status-signal -> signal-cpu true }T
\ A copy whose parent ends is ended too, so its end of the pipe closes.
: orphan ( -- n ) from-it @ fd-close 30000 ms 0 ;
: leaves ( -- n ) ['] orphan copy drop 200 ms 0 ;
channel ' leaves copied drop to-us @ fd-close
T{ heard nip -> 0 }T  from-it @ fd-close
\ What the system refuses: no file may be opened (this process's own limit, put back).
: limits-of ( limit -- soft hard ) 0 swap 0 scratch-new nr-prlimit call-4 drop scratch cell-pair@ swap ;
: with-limit ( i*x xt soft limit -- j*x )
  {: xt soft limit :}  limit limits-of {: old hard :}  soft hard limit process-limit! drop
  xt catch  old hard limit process-limit! drop throw ;
: no-files ( i*x xt -- j*x ) 0 limit-files with-limit ;
T{ ' pipe-open no-files  ' linux? no-files  ' oom-score no-files  ' oom-score-open no-files
   -> false false -1 0 }T
T{ s" VmRSS:" ' proc-status no-files -> false }T
[defined] epiper [if]  T{ ' events-anew no-files -> false }T  [then]
T{ ' linux? execute -> true }T
s" /dev/null" w/o open-file throw constant no-read
T{ no-read score-in no-read close-file -> -1 0 }T
\ A call that a signal cuts short is made again: signal 28, which Gforth handles, sent by a
\ copy to this process while it waits. (Its handler lets a read go on by itself, not a wait
\ for several; with the handler's flag SA_RESTART taken away, no call.)
28 constant to-disturb   268435456 constant sa-restart
: disturbs ( -- n )   \ its parent, by the number the system gives
  50 ms  0 110 call-1 to-disturb 62 call-2 drop  50 ms  s" x" to-us @ fd-write-all drop 3 ;
: action ( new old -- ) to-disturb -rot 8 nr-sigaction call-4 drop ;
: no-restart ( -- )
  0 scratch-new action  scratch cell+ dup @ sa-restart invert and swap !  scratch 0 action ;
channel ' disturbs copy other !  from-it @ polls poll-fd!
T{ polls 1 5000 polls-wait polls @ 32 rshift 0<> heard nip other @ process-ended status-code
   -> 1 true 1 3 true }T
no-restart
: disturbed ( -- n flag ) ['] disturbs copy process-ended status-code ;
T{ disturbed heard nip -> 3 true 1 }T  all-done
\ No descriptor and no copy is left behind, nor one of the event pipe's in a copy.
: next-fd ( -- fd ) pipe-open drop dup fd-close over fd-close drop ;
: taken ( -- n ) next-fd events-anew drop next-fd swap - ;
T{ ' taken copied status-code -> 0 true }T
\ All closed but the one named, the three standard ones and Gforth's: in a copy, as this
\ process has files of the test open.
: open-now? ( fd -- flag )
  {: fd | seen :}  false to seen  fds-open 0 ?do fd = if true to seen then loop  seen ;
: one-left ( -- n )   \ 0: so it is
  pipe-open drop {: r w :}  w ['] = fds-shut-but
  w open-now? 0= 1 and  r open-now? 2 and or  2 open-now? 0= 4 and or
  epiper @ ?dup if fileno open-now? 0= 8 and or then ;
T{ ' one-left copied status-code -> 0 true }T
\ Neither the list nor the empty input leaves a descriptor of its own; the list has those
\ of two digits.
: after ( xt -- n ) next-fd >r execute next-fd r> - abs ;
: input-left ( -- n ) [: input-none drop ;] after ;
: list-left ( -- n ) [: fds-open 0 ?do drop loop ;] after ;
: sixty ( -- n ) 1 60 fd-onto drop  60 open-now? 61 open-now? 0= and 0= 1 and ;
\ A write that nobody reads ends a process, or fails when that is asked for.
: unread ( -- flag ) pipe-open drop swap fd-close s" x" rot fd-write-all ;
: by-signal ( -- n ) unread 1 and ;
: by-word ( -- n ) pipe-ends-told unread 2 and 3 + ;
: cut-off? ( status -- flag )   \ (Gforth 1.0 makes a THROW of the signal, which copy catches)
  status-code if 1 u> else true then ;
T{ ' by-signal copied cut-off?  ' by-word copied status-code -> true 3 true }T
T{ ' input-left copied status-code  ' list-left copied status-code  ' sixty copied status-code
   -> 0 true 0 true 0 true }T
T{ next-fd channel all-done :noname 0 ; copied drop next-fd = -> true }T

\ ---- A file locked: by one process at a time, until it ends or closes it.
s" lock" scratch-own-file 2constant lock$
s" lock-2" scratch-own-file 2constant lock2$
variable lock-fd
: locks ( -- n ) lock$ file-locked ?dup if exit then fd-close 0 ;
: locked-here ( -- errno ) lock$ file-locked dup 0= if swap lock-fd ! then ;
: errno-of ( c-addr u -- errno ) file-locked dup 0= if swap fd-close then ;
T{ locked-here  ' locks copied status-code  lock$ lock-fd @ lock-stands? -> 0 errno-busy true true }T
\ (The same process asks as any other does; a copy that closes what it has takes nothing away.)
T{ locks  :noname lock-fd @ fd-close 0 ; copied drop ' locks copied status-code -> errno-busy errno-busy true }T
\ A program started now has no part in it, so it cannot keep it either.
T{ s" sleep 3 &" system  lock-fd @ fd-close  ' locks copied status-code -> 0 true }T
\ It ends with a process that is killed.
: holds-it ( -- n ) lock$ file-locked drop  s" x" to-us @ fd-write-all drop  20000 sleep-ms 0 ;
T{ channel ' holds-it copy heard nip locks rot dup process-stop swap process-ended drop locks all-done
   -> 1 errno-busy true 0 }T
\ Another file under the name, a link, or none: then it does not stand.
: moved ( -- ) lock$ lock2$ rename-file throw ;
T{ locked-here moved lock$ lock-fd @ lock-stands?  lock2$ lock-fd @ lock-stands? -> 0 false true }T
T{ s" ln -s '" lock2$ s+ s" ' '" s+ lock$ s+ s" '" s+ system  lock$ lock-fd @ lock-stands?
   lock$ errno-of -> false 40 }T   \ (ELOOP: a link is not followed)
T{ lock-fd @ fd-close  lock$ lock-fd @ lock-stands?  s" none/x" errno-of  s" tests" errno-of -> false 2 21 }T
T{ s" x" drop 1 62 lshift errno-of -> 12 }T   \ (no memory for a copy of the name)
lock$ delete-file throw  lock2$ delete-file throw
\ ---- The rights of a file, and an empty folder removed: a full one stays, as does a file.
s" folder" scratch-own-file 2constant folder$
: in-folder$ ( -- c-addr u ) folder$ s" /x" s+ ;
T{ folder$ 511 =mkdir  in-folder$ w/o create-file throw close-file
   in-folder$ 256 name-mode!  in-folder$ false name-mode 511 and -> 0 0 0 256 }T
T{ folder$ folder-gone  in-folder$ folder-gone  in-folder$ file-status nip -> 39 20 0 }T
T{ in-folder$ delete-file folder$ folder-gone folder$ file-status nip 0<>  folder$ folder-gone
   folder$ 256 name-mode! -> 0 0 true errno-none errno-none }T
[else]
T{ s" tests" 511 name-mode!  s" none/x" folder-gone -> errno-no-call errno-no-call }T
T{ process-fork 0< pipe-open 0 process-ended 0< -> true false true }T
T{ s" none/x" file-locked  s" tests" 5 lock-stands? -> errno-no-call false }T
T{ false process-dumpable! 1 2 limit-cpu process-limit! 1 process-alarm! -> false false false }T
[then]
cr .( src/lib/process.fs: all tests passed) cr bye
