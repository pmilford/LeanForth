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
T{ s" NoSuch:" proc-status-bytes -> false }T
T{ s" Name:" proc-status -> false }T
cr .( src/lib/proc-status.fs: all tests passed) cr bye
