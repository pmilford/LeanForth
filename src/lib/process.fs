\ Copies of the running process (Unix fork), the pipes between them and the limits a copy
\ sets itself, on 64-bit Linux with an x86-64 processor and Gforth 1.0. A general tool
\ with no Lean knowledge. On the trust boundary of a caller that takes a copy's word: the
\ system keeps the memory of two processes apart, and these words only ask it to.
\
\ Gforth has no word for most of this, and no C compiler may be needed: one machine-code
\ word makes a system call. Its numbers and the layouts below are that processor's; on any
\ other host process-copies? is false and every word that would ask the system refuses.
\
\ Interface: process-copies? process-fork process-ended process-ended-now process-spent
\ process-pages
\ status-code status-signal process-end pipe-open fd-close fd-onto fd-read fd-write-all
\ fds-open fds-shut-but events-fd? input-none
\ poll-fd! poll-room! poll-ready? polls-wait steady-us sleep-until sleep-ms /stat
\ file-stat stat-links stat-mode stat-owner stat-size stat-accessed stat-modified
\ stat-folder? stat-plain? stat-link? stat-stream? stat-same? stat-unchanged?
\ name-stat name-mode same-file? plain-file? file-slurped
\ fid-stat fd-stat fid-system ext4-system nobody-writes? name-claimed name-placed
\ name-mode! folder-gone
\ file-locked lock-stands? file-mapped file-unmapped zero-pages
\ errno-none errno-busy errno-there errno-invalid errno-denied errno-no-call errno>ior
\ file-opens? process-user file-rights! process-dumpable! process-dumpable?
\ process-closed? process-limit! process-limit@ limit-memory
\ limit-cpu limit-files process-alarm! process-stop process-number? link-text
\ oom-score oom-score-open oom-score-put
\ process-dies-with-parent process-signals-plain pipe-ends-told
\ signal-kill signal-alarm signal-cpu.
\ Requires portability.fs, bounds.fs, outcome.fs, decimal.fs, macro.fs, texts.fs,
\ module.fs and Gforth's unix/libc.fs.
\   process-copies? ( -- flag )  this host can make them
\   process-fork ( -- pid )  a copy of the process: 0 in the copy, its number in this one,
\       negative when the system refused. Only the calling thread goes on in the copy. The
\       copy has its own event pipe of Gforth's (or ends at once with exit code 99)
\   process-ended ( pid -- status )  waits until that copy has ended and lets it go;
\       process-ended-now ( pid -- status true | false ) does not wait. A negative status:
\       there is no such copy
\   process-spent ( -- us )  the microseconds of processor time that the copy which one of
\       these two has just let go took, with those of its own copies that it let go; to be
\       asked before any other word of this file
\   process-pages ( -- n )  the same of the pages of memory, 4,096 bytes each, that it had
\       to itself: those it took or changed, one counted again when it came back
\   status-code ( status -- n true | false )  the exit code, if it ended by itself;
\   status-signal ( status -- n true | false )  the signal that ended it, if one did
\   process-end ( n -- )  ends this process at once with exit code n: nothing is flushed,
\       and nothing registered to run at the end runs
\   pipe-open ( -- r-fd w-fd true | false )  a pipe; both ends are closed in a program
\       that this process starts
\   fd-close ( fd -- )    fd-onto ( fd fd2 -- flag )  fd2 becomes another number of fd's
\   fd-read ( c-addr u fd -- n )  what is there, at least one byte: 0 at the end, negative
\       for an error;  fd-write-all ( c-addr u fd -- flag )  all of it, or false
\   fds-open ( -- fd1 .. fdn n )  every descriptor that this process has open, and one
\       more, closed by then (by it the list was read). Throws when there is no list
\   fds-shut-but ( x xt -- )  closes them all but those of which xt ( x fd -- flag ) is
\       true, 0 to 2 and those of Gforth's events
\   events-fd? ( fd -- flag )  one of the two of Gforth's event pipe
\   input-none ( -- flag )  standard input is empty from now on (/dev/null)
\   poll-fd! ( fd a-addr -- )  one cell of a list of descriptors to be read from (-1 is
\       passed over);  poll-room! ( same )  to be written to: a pipe that has room for
\       pipe-piece bytes at least, or that nobody reads any more
\   polls-wait ( a-addr n ms -- n' )  waits until one of the n has
\       something or its end (or for that long; -1, for ever), and gives how many;
\       poll-ready? ( a-addr -- flag )  that one has
\   steady-us ( -- us )  a clock that nobody sets back or forward, from an unknown start;
\       on a host without the calls the wall clock
\   sleep-until ( us -- )  waits until steady-us is there; sleep-ms ( u -- ) that many
\       milliseconds, under 2^53. By the system: Gforth's ms executes what stands in
\       Gforth's event pipe; on a host without the calls it is ms
\   file-stat ( z-addr a-addr follow? -- errno | 0 )  what the system says of the file
\       named by the characters at z-addr up to a 0, without opening it: a /stat record (a
\       link itself unless follow?) with stat-size, stat-links, stat-mode, stat-accessed,
\       stat-modified and stat-changed ( a-addr -- .. ), the last three as seconds and
\       nanoseconds (changed: its bytes, name, mode or times; no program can set it, but
\       on ext4 blocks can be exchanged without it, ADR 0038);
\       of the mode stat-folder?, stat-plain?, stat-link? and stat-stream? (a device of
\       characters or a pipe: what is written there is kept by nobody) ( mode -- flag )
\       say what the file is; stat-same? ( a-addr1 a-addr2 -- flag )  two records are of
\       one file, whatever the paths and links that led there; stat-unchanged? ( same )
\       and it was not changed in between
\   fid-stat ( fid a-addr -- errno | 0 )  the same of a file that is open, as a name can
\       lead elsewhere by then
\   fid-system ( fid -- n )  the kind of file system that the open file is on, by the
\       system's own number for it (fstatfs, f_type; ext4-system: ext2, ext3 and ext4); 0:
\       not told
\   nobody-writes? ( fid -- flag )  at this moment no process has the file, which is open
\       here to be read, open for writing or mapped so: no write to it is under way, and
\       none can come but by opening it anew. False also when the system does not tell, as
\       of another user's file
\   file-mapped ( addr u fid -- flag )  the first u bytes of the open file are at addr, a
\       multiple of 4,096, without a copy: a page written to is this process's own from
\       then on, any other follows the file. False: something is there already (it stays),
\       or the system does not do it. file-unmapped ( addr u -- )  ends that
\   zero-pages ( u -- addr | 0 )  u bytes of 0 from the system, which take no memory until
\       they are written to; file-unmapped gives them back. 0: there are none
\   errno>ior ( errno -- ior )  the system's number of an error as Gforth's File words
\       give it; errno-none ... errno-invalid: some of those numbers
\   file-opens? ( c-addr u -- flag )  it can be opened to be read, tried so on any host
\       (a pipe would be waited for)
\   name-stat ( c-addr u a-addr follow? -- errno | 0 )  file-stat of a name anywhere
\   link-text ( c-addr u b-addr n -- n' )  the name that a symbolic link holds, at most n
\       bytes of it, at b-addr; a negative n': that is no link
\   name-claimed ( c-addr u -- errno | 0 )  an empty file of that name made, new and this
\       process's own; errno-there when anything has the name already, also a link,
\       which is not followed. The rights are the system's default (umask)
\   name-placed ( c-addr u c-addr2 u2 -- errno | 0 )  the file c-addr u renamed to the
\       second name, never over anything: errno-there when anything has that name. (22:
\       this disk's kind of file system cannot do it so.) errno-none: there is no such
\       file; errno-no-call: this host lets Forth make no system call (Gforth 0.7.3)
\   name-mode! ( c-addr u mode -- errno | 0 )  the rights of that file (through a link:
\       of what it leads to), the lowest bits as 444 in octal
\   folder-gone ( c-addr u -- errno | 0 )  that folder removed when nothing is in it
\   file-locked ( c-addr u -- fd 0 | errno )  that file open, made when it is not there
\       (never through a link), and locked by the system for this process: errno-busy when
\       another one has it. It ends with the process, however that ends, or by fd-close; a
\       copy that closed its fd has no part in it, and no program started later has
\   lock-stands? ( c-addr u fd -- flag )  the name still leads to the file locked
\   name-mode ( c-addr u follow? -- mode | 0 )  what has that name, for stat-plain?,
\       stat-folder?, stat-link? and stat-stream?, which all say no of the 0 of a name
\       that nothing has (or that cannot be asked about)
\   file-slurped ( c-addr u -- c-addr2 u2 true | false )  the bytes of a plain file, in a
\       block of the heap that the caller frees; false: it is none, or cannot be read
\   plain-file? ( c-addr u -- flag )  a file of bytes, or a link to one: no folder, and no
\       device or pipe, whose reading may never end; false where the system does not say
\   same-file? ( c-addr u c-addr2 u2 -- flag )  the two names are of one file: the same
\       text, or the system says so, through any path and link (also a second name that a
\       file has, a hard link). False when one is not there: whoever is about to make a
\       file asks when it is made. On a host without the calls only the text counts
\   process-dumpable! ( flag -- flag' )  whether other processes of the same user may read
\       this one through /proc; true when the system says it is so now.
\       process-dumpable? ( -- flag )  the system's word
\       process-closed? ( -- flag )  the system says that it is not; false also where
\       the system does not say
\   process-limit! ( soft hard limit -- flag )  limit-memory (bytes of address space),
\       limit-cpu (seconds: a signal at the soft one, the end at the hard one) or
\       limit-files (descriptors); true when the system says it is so now
\   process-limit@ ( limit -- soft hard true | false )  what it is now; -1: none
\   process-alarm! ( seconds -- flag )  ended by signal-alarm after that time by the clock
\   oom-score ( -- n )  how soon the system ends this process when memory is short, 0 to
\       1000 (-1: not known); a copy begins with that of the process it is made from
\   oom-score-open ( -- fid | 0 )  the way to change it, which the system opens only while
\       process-dumpable? is true, and which then serves until it is closed (close-file):
\       it is this process's score that it changes, also when a copy writes there
\   oom-score-put ( n fid -- flag )  up, or down again as far as it was
\   process-dies-with-parent ( -- flag )  the system ends it when the process it was
\       copied from ends
\   process-stop ( pid -- flag )  that copy ended at once by signal-kill, also one that
\       was stopped. Only for a copy of this process that it has not let go yet
\       (process-ended): until then the system gives its number to no other
\   process-number? ( n -- flag )  the number that one process other than the system's
\       first can have: from 2 to 2^22 - 1. process-stop ends nothing for another one
\   process-signals-plain ( -- )  signal-alarm and signal-cpu end the process, and a copy
\       that ended waits to be let go, whatever was set before
\   pipe-ends-told ( -- )  from now on a write into a pipe that nobody reads any more
\       fails, here and in the copies made later; before, the system ends the process, or
\       Gforth 1.0 THROWs
\
\ Example (a copy that adds, its result read from a pipe):
\   create sum 0 ,   pipe-open drop constant to-us constant from-it
\   : adds ( -- ) 3 4 + sum !  sum 1 cells to-us fd-write-all drop  0 process-end ;
\   process-fork dup 0= [if] adds [then]   to-us fd-close
\   sum 1 cells from-it fd-read .  process-ended status-code . .  sum @ .
\   \ prints: 8 -1 0 7
\
\ State: scratch, some cells that a call and its reply pass through; one thread uses these
\ words. Helpers are private in lf-lib-private. Before process-fork the
\ caller must see to it that no other thread runs and no output waits in a buffer: a copy
\ has neither the thread nor a way to know that the output is not its own.

base @ decimal
require ./portability.fs
require ./bounds.fs
require ./outcome.fs
require ./decimal.fs
require ./module.fs

lf-lib-private module-open
lf-lib-private set-current
19 cells constant scratch-bytes   \ the longest: a status and Linux's struct rusage
\ (Not a record of the caller's: a call reads and writes it by its address, words without
\ any record use it, and nothing in it is needed after the word that filled it, but for
\ process-spent.)
create scratch scratch-bytes allot   \ what a call is given by address or gives back
: scratch-new ( -- a-addr ) scratch scratch-bytes erase scratch ;
\ Whether this is such a host: a Forth with an assembler for x86-64, and Linux.
lf-lib set-current
: file-opens? ( c-addr u -- flag )
  r/o open-file if drop false else close-file drop true then ;
lf-lib-private set-current
: linux? ( -- flag ) s" /proc/self/status" file-opens? ;
[defined] abi-code [defined] machine and dup [if] drop machine s" amd64" compare 0= [then]
linux? and
lf-lib set-current
constant process-copies?
lf-lib-private set-current

process-copies? [if]
[undefined] (fork) [if] require unix/libc.fs [then]
\ The system call nr with its arguments a1 to a6: its result, an error as its number
\ negated. (The data stack's address is kept on the C stack; the call itself destroys only
\ rcx and r11.)
abi-code system-call ( a1 a2 a3 a4 a5 a6 nr -- r )
  di push
  di ) ax mov  8 di d) r9 mov  16 di d) r8 mov  24 di d) r10 mov  32 di d) dx mov
  40 di d) si mov  48 di d) di mov
  15 c, 5 c,                              \ syscall
  di pop  ax 48 di d) mov  48 di d) ax lea  ret
end-code
[else]
-38 constant no-such-call                 \ ENOSYS
: system-call ( a1 a2 a3 a4 a5 a6 nr -- r ) 2drop 2drop 2drop drop no-such-call ;
: fork() ( -- pid ) no-such-call ;
[then]
: call-1 ( a nr -- r ) >r 0 0 0 0 0 r> system-call ;
: call-2 ( a1 a2 nr -- r ) >r 0 0 0 0 r> system-call ;
: call-3 ( a1 a2 a3 nr -- r ) >r 0 0 0 r> system-call ;
: call-4 ( a1 a2 a3 a4 nr -- r ) >r 0 0 r> system-call ;
\ The calls used, by number.
0 constant nr-read  1 constant nr-write  3 constant nr-close  7 constant nr-poll
9 constant nr-mmap  11 constant nr-munmap
138 constant nr-fstatfs  72 constant nr-fcntl
4 constant nr-stat  5 constant nr-fstat  6 constant nr-lstat
89 constant nr-readlink
2 constant nr-open  316 constant nr-renameat2
84 constant nr-rmdir  90 constant nr-chmod
13 constant nr-sigaction  33 constant nr-dup2  38 constant nr-setitimer
95 constant nr-umask  107 constant nr-geteuid
61 constant nr-wait4  62 constant nr-kill
157 constant nr-prctl  231 constant nr-exit-group
228 constant nr-clock-gettime  293 constant nr-pipe2  302 constant nr-prlimit
73 constant nr-flock
\ A call that a signal cut short is made again.
-4 constant cut-short
: again-3 ( a1 a2 a3 nr -- r )
  {: a b c nr :} begin a b c nr call-3 dup cut-short = while drop repeat ;

lf-lib set-current
: process-end ( n -- ) nr-exit-group call-1 drop ;
9 constant signal-kill  14 constant signal-alarm  24 constant signal-cpu
lf-lib-private set-current
1 constant no-hang
17 constant signal-child
\ The status is a 32-bit number, which the system writes into the low half of a cell of 0.
: ended ( pid options -- pid' status )
  {: pid options :} scratch-new drop
  begin pid scratch options scratch cell+ nr-wait4 call-4 dup cut-short =
  while drop repeat
  scratch @ ;
: status-of ( pid' status -- status' ) over 0< if drop else nip then ;
: seconds-us ( a-addr -- us ) dup @ 1000000 * swap cell+ @ + ;   \ a struct timeval
lf-lib set-current
: process-ended ( pid -- status ) 0 ended status-of ;
: process-ended-now ( pid -- status true | false )
  no-hang ended over 0= if 2drop false else status-of true then ;
: process-number? ( n -- flag ) dup 1 > swap [ 1 22 lshift ] literal < and ;
\ (Of another number the system is only asked, by signal 0, which it sends to nobody: 0
\ and the negative ones stand for many processes.)
: process-stop ( pid -- flag )
  dup process-number? tuck signal-kill and nr-kill call-2 0= and ;
: process-spent ( -- us )   \ user, then system
  scratch cell+ dup seconds-us swap 2 cells + seconds-us + ;
: process-pages ( -- n ) scratch 9 cells + @ ;   \ ru_minflt
\ The low 7 bits are the signal, 0 for none; the next byte the exit code.
: status-signal ( status -- n true | false )
  dup 0< if drop false exit then 127 and dup 0<> dup 0= if nip then ;
: status-code ( status -- n true | false )
  dup 0< over 127 and or if drop false else 8 rshift 255 and true then ;

\ ---- Pipes and descriptors.
lf-lib-private set-current
1 19 lshift constant close-at-exec
1 32 lshift 1- constant low-32
lf-lib set-current
\ (The system gives two 32-bit numbers side by side, the reading end in the low half.)
: pipe-open ( -- r-fd w-fd true | false )
  scratch-new close-at-exec nr-pipe2 call-2 0< if false exit then
  scratch @ dup low-32 and swap 32 rshift true ;
: fd-close ( fd -- ) nr-close call-1 drop ;
: fd-onto ( fd fd2 -- flag ) tuck nr-dup2 call-2 = ;
: fd-read ( c-addr u fd -- n ) -rot nr-read again-3 ;
: fd-write-all ( c-addr u fd -- flag )
  {: fd :} begin dup while
    2dup fd -rot nr-write again-3 dup 0> 0= if 3drop false exit then /string
  repeat 2drop true ;
: input-none ( -- flag )
  s\" /dev/null\z" drop 0 0 nr-open again-3 dup 0< if drop false exit then
  dup 0 fd-onto  swap ?dup if fd-close then ;
lf-lib-private set-current
: ?fd-listed ( n u -- fd n+1 | n )   \ the name of u characters, but for . and ..
  scratch swap 2dup decimal-digits? if decimal>u swap 1+ else 2drop then ;
: fds-of ( dir -- fd1 .. fdn n )
  {: dir :}
  0 begin scratch scratch-bytes dir read-dir throw while ?fd-listed repeat drop ;
lf-lib set-current
: fds-open ( -- fd1 .. fdn n )
  s" /proc/self/fd" open-dir throw {: dir :}  dir fds-of  dir close-dir throw ;
\ ---- A copy.
\ Gforth 1.0 gives every task a pipe of events (unix/pthread.fs, epiper and epipew): what
\ is read from it is executed, as an execution token, by ms, pause, key and stop. A copy
\ has both ends of the pipe that its maker reads, and could so have words run there, and
\ in every copy made later: its two descriptors become those of a new pipe.
lf-lib-private set-current
[defined] epiper [if]
: fd-moved ( fd fid -- flag )   \ fid's number is now fd's, and fd is closed
  {: fd fid :}  fd fid fileno fd-onto  fd fd-close ;
: events-anew ( -- flag )
  epiper @ 0= if true exit then   \ (Gforth was started without the pipe.)
  pipe-open 0= if false exit then {: r w :}
  r epiper @ fd-moved  w epipew @ fd-moved  and ;
lf-lib set-current
: events-fd? ( fd -- flag )
  epiper @ 0= if drop false exit then
  dup epiper @ fileno = swap epipew @ fileno = or ;
lf-lib-private set-current
[else]
: events-anew ( -- flag ) true ;
lf-lib set-current
: events-fd? ( fd -- flag ) drop false ;
[then]
lf-lib set-current
: fds-shut-but ( x xt -- )
  {: x xt :}  fds-open 0 ?do
    dup 3 <  over events-fd? or  over x swap xt execute or
    if drop else fd-close then loop ;
lf-lib-private set-current
99 constant copy-failed-code
: ?set ( flag -- )   \ false: the copy could not be made what it must be, and ends
  0= if copy-failed-code process-end then ;
lf-lib set-current
: process-fork ( -- pid ) fork() dup 0= if events-anew ?set then ;
lf-lib-private set-current
\ A struct pollfd in one cell: the descriptor in the low half, then the events asked for
\ and those that came, 16 bits each. One that is negative is passed over by the system.
1 32 lshift constant poll-in   4 32 lshift constant poll-out
48 constant poll-came-shift
lf-lib set-current
4096 constant pipe-piece   \ a write of so many does not wait when there is room
: poll-fd! ( fd a-addr -- ) swap low-32 and poll-in or swap ! ;
: poll-room! ( fd a-addr -- ) swap low-32 and poll-out or swap ! ;
: poll-ready? ( a-addr -- flag ) @ poll-came-shift rshift 0<> ;
: polls-wait ( a-addr n ms -- n' ) nr-poll again-3 ;
\ A clock in microseconds that nobody sets, from an unknown start (the system's monotonic
\ one; elsewhere the wall clock, which can go back), and waits by it: a signal that ends
\ the system's wait early does not start it again from its beginning.
lf-lib-private set-current
1 constant clock-monotonic
\ (The system's wait is a signed 32-bit number, so a long one is made in parts.)
1 31 lshift 1- constant wait-most
: wait-of ( us -- ms ) 999 + 1000 / wait-most min ;
process-copies? [if]
: waits ( ms -- ) {: ms :} 0 0 ms nr-poll call-3 drop ;
lf-lib set-current
: steady-us ( -- us )
  clock-monotonic scratch-new nr-clock-gettime call-2 drop
  scratch 2@ 1000000 * swap 1000 / + ;
[else]
: waits ( ms -- ) ms ;
lf-lib set-current
: steady-us ( -- us ) wall-clock drop ;
[then]
: sleep-until ( us -- )
  begin dup steady-us - dup 0> while wait-of waits repeat 2drop ;
: sleep-ms ( u -- ) 1000 * steady-us + sleep-until ;

\ ---- What the system says of a file (struct stat of that processor).
lf-lib-private set-current
begin-structure /stat-fields
  2 cells +field stat-which       \ the device and the file's number there
  field: stat-link-count
  field: stat-mode-half           \ the mode in the low half, then the owner
  2 cells +field stat-group
  field: stat-bytes
  2 cells +field stat-blocks
  2 cells +field stat-read-at     \ seconds, then nanoseconds
  2 cells +field stat-written-at
  2 cells +field stat-changed-at
  3 cells +field stat-rest
end-structure
lf-lib set-current
/stat-fields constant /stat
: file-stat ( z-addr a-addr follow? -- errno | 0 )
  if nr-stat else nr-lstat then call-2 negate ;
2 constant errno-none  11 constant errno-busy  17 constant errno-there
38 constant errno-no-call  22 constant errno-invalid  13 constant errno-denied
$ef53 constant ext4-system
lf-lib-private set-current
120 constant /statfs   \ its first cell is the kind
\ fcntl's: a lease (the system refuses one for reading while anybody can write; whoever
\ then opens the file for writing waits until it is given back, and its owner is told by a
\ signal: here one that nobody hears, as SIGIO could end the process).
1024 constant lease-set  10 constant signal-set
0 constant lease-read  2 constant lease-none
process-copies? [if]
: fid-control ( fid cmd arg -- n )
  {: fid cmd arg :}  fid fileno cmd arg nr-fcntl call-3 ;
\ (The signal each time: giving a lease back takes it away. When it is refused the answer
\ is no; a lease given all the same ends when the file is closed.)
: leased? ( fid -- flag )
  dup signal-set signal-child fid-control 0=
  swap lease-set lease-read fid-control 0= and ;
[then]
lf-lib set-current
\ The file that is open, whatever has its name by now.
process-copies? [if]
: fd-stat ( fd a-addr -- errno | 0 ) nr-fstat call-2 negate ;
: fid-stat ( fid a-addr -- errno | 0 ) swap fileno swap fd-stat ;
: fid-system ( fid -- n )
  {: fid | b[ /statfs ] :}  0 b[ !  fid fileno b[ nr-fstatfs call-2 drop  b[ @ ;
: nobody-writes? ( fid -- flag )
  dup leased? if lease-set lease-none fid-control 0= else drop false then ;
[else]
: fd-stat ( fd a-addr -- errno ) 2drop errno-no-call ;
: fid-stat ( fid a-addr -- errno ) fd-stat ;
: fid-system ( fid -- 0 ) drop 0 ;
: nobody-writes? ( fid -- false ) drop false ;
[then]
: errno>ior ( errno -- ior ) -512 swap - ;
lf-lib-private set-current
\ mmap's words: to be read and written; this process's own copy of what it writes; at the
\ address asked for, and nothing that lies there replaced (Linux 4.17 and later).
3 constant map-read-write   $100002 constant map-own-there
$22 constant map-own-zeros     \ of no file, anywhere
lf-lib set-current
: file-unmapped ( addr u -- ) nr-munmap call-2 drop ;
lf-lib-private set-current
\ Whether the result of mmap is the address asked for; elsewhere (Linux before 4.17) it is
\ undone.
: landed? ( addr u addr' -- flag )
  {: a u at :}  at a = if true exit then  at 0> if at u file-unmapped then false ;
lf-lib set-current
process-copies? [if]
: file-mapped ( addr u fid -- flag )
  {: a u fid :}  a u  2dup map-read-write map-own-there fid fileno 0 nr-mmap
  system-call landed? ;
[else]
: file-mapped ( addr u fid -- false ) 2drop drop false ;
[then]
: zero-pages ( u -- addr | 0 )
  0 swap map-read-write map-own-zeros -1 0 nr-mmap system-call 0 max ;
lf-lib-private set-current
12 constant errno-no-room
\ The characters and a 0 after them, in memory of its own (0: there is none).
: z-new ( c-addr u -- z-addr | 0 )
  {: a u :}  u 1+ allocate if drop 0 exit then  a over u move  0 over u + c! ;
193 constant write-create-new   \ O_WRONLY, O_CREAT and O_EXCL
438 constant rights-default     \ octal 666, less the umask
: file-claimed ( z-addr -- errno | 0 )
  write-create-new rights-default nr-open again-3
  dup 0< if negate else fd-close 0 then ;
\ (Of the system's flags for opening a file these two have other values on ARM64.)
131072 constant open-no-link    \ O_NOFOLLOW
524288 constant open-own        \ O_CLOEXEC
2 64 or open-no-link or open-own or constant open-to-lock   \ and O_RDWR, O_CREAT
6 constant lock-or-fail         \ LOCK_EX and LOCK_NB
: file-to-lock ( z-addr -- fd | n )   \ n below 0: the error
  open-to-lock rights-default nr-open again-3 ;
: locked-or-shut ( fd -- fd 0 | errno )
  dup lock-or-fail nr-flock call-2 dup 0< if negate swap fd-close else drop 0 then ;
-100 constant working-folder    \ AT_FDCWD
1 constant replace-nothing      \ RENAME_NOREPLACE
: file-placed ( z-addr z-addr2 -- errno | 0 )
  {: z z2 :}  working-folder z working-folder z2 replace-nothing 0 nr-renameat2
  system-call negate ;
: both-there? ( z-addr|0 z-addr2|0 -- flag ) 0<> swap 0<> and ;
: z-asked ( c-addr u x xt -- errno | 0 )   \ xt ( z-addr x -- errno | 0 )
  {: x xt :}  z-new {: z :}
  z if z x xt execute else errno-no-room then  z free drop ;
lf-lib set-current
: name-stat ( c-addr u a-addr follow? -- errno | 0 )
  {: a u st follow? :}  a u z-new {: z :}
  z if z st follow? file-stat else errno-no-room then
  z free drop ;
: link-text ( c-addr u b-addr n -- n' )
  {: a u b n :}  a u z-new {: z :}
  z if z b n nr-readlink call-3 else errno-no-room negate then  z free drop ;
: name-claimed ( c-addr u -- errno | 0 ) 0 [: drop file-claimed ;] z-asked ;
: name-mode! ( c-addr u mode -- errno | 0 ) [: nr-chmod call-2 negate ;] z-asked ;
: folder-gone ( c-addr u -- errno | 0 ) 0 [: drop nr-rmdir call-1 negate ;] z-asked ;
: file-locked ( c-addr u -- fd 0 | errno )
  z-new dup 0= if drop errno-no-room exit then
  dup file-to-lock swap free drop
  dup 0< if negate else locked-or-shut then ;
: name-placed ( c-addr u c-addr2 u2 -- errno | 0 )
  {: a u b v :}  a u z-new b v z-new {: z z2 :}
  z z2 both-there? if z z2 file-placed else errno-no-room then
  z free drop  z2 free drop ;
: stat-links ( a-addr -- u ) stat-link-count @ ;
: stat-mode ( a-addr -- u ) stat-mode-half @ low-32 and ;
: stat-owner ( a-addr -- u ) stat-mode-half @ 32 rshift low-32 and ;   \ a user's number
: stat-size ( a-addr -- u ) stat-bytes @ ;
: stat-accessed ( a-addr -- sec nsec ) stat-read-at cell-pair@ ;
: stat-modified ( a-addr -- sec nsec ) stat-written-at cell-pair@ ;
: stat-changed ( a-addr -- sec nsec ) stat-changed-at cell-pair@ ;
lf-lib-private set-current
: pair-same? ( a-addr1 a-addr2 -- flag ) {: a b :} a 2@ b 2@ d= ;
lf-lib set-current
: stat-same? ( a-addr1 a-addr2 -- flag ) stat-which swap stat-which pair-same? ;
: stat-unchanged? ( a-addr1 a-addr2 -- flag )
  {: a b :}  a b stat-same?  a stat-size b stat-size = and
  a stat-written-at b stat-written-at pair-same? and
  a stat-changed-at b stat-changed-at pair-same? and ;
lf-lib-private set-current
: of-type? ( mode type -- flag ) 12 lshift swap 15 12 lshift and = ;
lf-lib set-current
: stat-folder? ( mode -- flag ) 4 of-type? ;
: stat-plain? ( mode -- flag ) 8 of-type? ;
: stat-link? ( mode -- flag ) 10 of-type? ;
: stat-stream? ( mode -- flag ) dup 2 of-type? swap 1 of-type? or ;
lf-lib-private set-current
begin-structure /stat-pair
  /stat +field stat-one
  /stat +field stat-other
end-structure
\ Both files' records, into a /stat-pair: true when there are two.
: both-stat? ( c-addr u c-addr2 u2 a-addr -- flag )
  {: a u b v st :}  a u st stat-one true name-stat
  b v st stat-other true name-stat  or 0= ;
lf-lib set-current
: name-mode ( c-addr u follow? -- mode | 0 )
  {: follow? | st[ /stat ] :}  st[ follow? name-stat if 0 else st[ stat-mode then ;
: plain-file? ( c-addr u -- flag )
  true name-mode stat-plain? ;
: file-slurped ( c-addr u -- c-addr' u' true | false )
  2dup plain-file? 0= if 2drop false exit then
  ['] slurp-file catches? if 2drop false else true then ;
\ (One buffer for both: Gforth 0.7.3 reads its size as names of locals and
\ warns of a name given twice. It does no harm there: name-stat writes
\ nothing where no call can be made.)
: same-file? ( c-addr u c-addr2 u2 -- flag )
  {: a u b v | st[ /stat-pair ] :}
  a u b v compare 0= if true exit then
  a u b v st[ both-stat? 0= if false exit then
  st[ stat-one st[ stat-other stat-same? ;
: lock-stands? ( c-addr u fd -- flag )
  {: a u fd | st[ /stat-pair ] :}
  fd st[ stat-one fd-stat  a u st[ stat-other false name-stat or if false exit then
  st[ stat-one st[ stat-other stat-same? ;

\ ---- What a process says of itself.
lf-lib-private set-current
1 constant pr-set-pdeathsig  3 constant pr-get-dumpable  4 constant pr-set-dumpable
0 constant itimer-real
lf-lib set-current
\ The user as whom this process opens files; and the rights that no new file or folder of
\ its gets from now on (umask), with those of before.
: process-user ( -- u ) nr-geteuid 0 swap call-1 ;
: file-rights! ( mask -- mask' ) nr-umask call-1 ;
: process-dumpable? ( -- flag ) pr-get-dumpable nr-prctl call-1 1 = ;
: process-closed? ( -- flag ) pr-get-dumpable nr-prctl call-1 0= ;
: process-dumpable! ( flag -- flag' )
  dup 1 and pr-set-dumpable swap nr-prctl call-2 0=  swap 0<> process-dumpable? = and ;
: process-dies-with-parent ( -- flag )
  pr-set-pdeathsig signal-kill nr-prctl call-2 0= ;
0 constant limit-cpu  7 constant limit-files  9 constant limit-memory
\ (Set, then asked for again: the system's word is what counts.)
: process-limit@ ( limit -- soft hard true | false )
  {: limit :}  0 limit 0 scratch-new nr-prlimit call-4
  if false else scratch cell-pair@ true then ;
lf-lib-private set-current
: limit-is? ( soft hard limit -- flag )
  {: soft hard limit :}
  limit process-limit@ if hard = swap soft = and else false then ;
lf-lib set-current
: process-limit! ( soft hard limit -- flag )
  {: soft hard limit :}  soft hard scratch-new cell-pair!
  0 limit scratch 0 nr-prlimit call-4 0< if false else soft hard limit limit-is? then ;
lf-lib-private set-current
\ A struct sigaction of zeros: the system's own way with the signal.
: signal-plain ( signal -- )
  scratch-new 0 1 cells nr-sigaction call-4 drop ;
lf-lib set-current
: process-signals-plain ( -- )
  signal-alarm signal-plain signal-cpu signal-plain signal-child signal-plain ;
: pipe-ends-told ( -- )   \ SIGPIPE, passed over
  13 scratch-new 1 over ! 0 1 cells nr-sigaction call-4 drop ;
: process-alarm! ( seconds -- flag )
  signal-alarm signal-plain  scratch-new 2 cells + !
  itimer-real scratch 0 nr-setitimer call-3 0= ;
lf-lib-private set-current
: score-file ( -- c-addr u ) s" /proc/self/oom_score_adj" ;
: score-in ( fid -- n )   \ -1: it cannot be read
  scratch scratch-bytes rot read-line nip if drop -1 else scratch swap decimal>u then ;
lf-lib set-current
: oom-score ( -- n | -1 )
  score-file r/o open-file if drop -1 exit then  dup score-in swap close-file drop ;
: oom-score-open ( -- fid | 0 ) score-file w/o open-file if drop 0 then ;
: oom-score-put ( n fid -- flag )
  {: fid :}  n>decimal fid write-file  fid flush-file  or 0= ;
module-close
base !
