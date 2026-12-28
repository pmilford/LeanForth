\ Unit tests of src/lib/proc-status.fs: the lines of /proc/self/status by key, kB as bytes,
\ and what is no number or no such line.
include ../support/tester.fs
require ../../src/lib/proc-status.fs
lf-lib order+ lf-lib-private order+
decimal
T{ s" 12" ps-number -> 12 true }T
T{ s\"  \t 34 kB" ps-number -> 34 true }T
T{ s" " ps-number -> false }T
T{ s"   kB" ps-number -> false }T
T{ s\" Vm:\t7 kB" s" Vm:" ps-key-number -> 7 true }T
T{ s" Vm" s" Vm:" ps-key-number -> false }T
T{ s" Xm: 7" s" Vm:" ps-key-number -> false }T
T{ s" Vm: x" s" Vm:" ps-key-number -> false }T
\ This process: one thread, some memory, and no line of a made-up key; the caller's stack.
T{ 5 s" Threads:" proc-status -> 5 1 true }T
T{ s" VmRSS:" proc-status-bytes swap 1024 mod -> true 0 }T
T{ s" VmRSS:" proc-status swap s" VmRSS:" proc-status-bytes drop 512 / < -> true true }T
T{ s" NoSuch:" proc-status -> false }T
\ The machine's memory: some is left, and less than there is.
T{ available-bytes swap 1048576 u> -> true true }T
T{ available-bytes drop s" MemTotal:" s" /proc/meminfo" ps-of-file drop 1024 * u< -> true }T
T{ s" MemTotal:" s" /none/such" ps-of-file -> false }T
T{ s" NoSuch:" proc-status-bytes -> false }T
T{ s" Name:" proc-status -> false }T
\ How old the process is: young, and as old later as the time that went by. A program's
\ name can hold parentheses and blanks.
T{ process-age swap 0 300 within -> true true }T
T{ process-age drop 1200 ms process-age drop swap - 1 100 within -> true }T
T{ s" 7 (a) (b c) S 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 4242 20" ps-begun
   -> 4242 true }T
T{ s" 7 (a) S 1 2" ps-begun  s" " ps-begun -> false false }T
T{ s" 12.34 5" ps-first-number  s" /none/such" ' ps-first-number ps-text-of -> 12 true false }T
\ A folder can be opened and not be read.
T{ s" /proc" ' ps-first-number ps-text-of -> false }T
\ A line that cannot be read (a file open for writing alone) ends the search.
s" /dev/null" w/o open-file throw constant no-read
T{ no-read ps-line-read -> 0 false }T
no-read close-file throw
\ 32 MB taken and touched are held; the peak is never less than what is held.
: now ( -- u ) resident-bytes 0= throw ;
: peak ( -- u ) peak-bytes 0= throw ;
32 1024 * 1024 * constant much
now constant before
much allocate throw constant taken  taken much 1 fill
T{ now before - much 9 10 */ u< peak now 2dup u< 0= nip nip -> false true }T
taken free throw
T{ peak before - much 9 10 */ u< -> false }T
\ Files are closed: many readings leave handles for more.
T{ 3000 0 [do] now drop [loop] now 0> -> true }T
T{ s" FDSize:" proc-status swap 3000 < -> true true }T
\ A system that does not say when the process began, or how long it runs itself.
[defined] replace-word [if]
: unsaid ( c-addr u -- false ) 2drop false ;
' unsaid ' ps-begun replace-word
T{ process-age -> false }T
' unsaid ' ps-first-number replace-word
T{ process-age -> false }T
[then]
cr .( src/lib/proc-status.fs: all tests passed) cr bye
