\ How the C library gives out memory, which Gforth's ALLOCATE asks: set for a time in
\ which several threads take many large blocks. A general tool with no Lean knowledge;
\ untrusted: it changes where blocks lie and how fast they come, never what is in them.
\
\ glibc fetches each block of 128 KB or more from the system by itself, and gives each
\ thread a heap of its own. Every such fetch and every first use of a page takes the one
\ lock of the process's address space, so threads that read files into new memory wait
\ for each other most of the time.
\
\ Interface: c-heap-shared c-heap-small-steps. Requires process.fs and module.fs.
\   c-heap-shared ( -- flag )  from now on one heap for all threads, taken from the system
\       in pieces of 256 MB; only blocks above 32 MB are fetched by themselves. true: the
\       C library says so; false: it is another one, or this Forth cannot call it, and
\       nothing has changed. While no other thread runs
\   c-heap-small-steps ( -- )  the heap grows by 128 KB at a time again, for what comes
\       after: a process with a limit on its memory. One heap stays, and the limit of
\       32 MB. Up to 64 MB that are free at its end are kept: glibc sets that by itself
\       only until somebody sets anything, and would then give every large block back at
\       FREE and fetch it again at the next ALLOCATE. (A copy's limit is beside what the
\       process has: such free room is not counted)
\
\ Not by the environment (GLIBC_TUNABLES): a program that LeanForth starts would inherit
\ that, and a file's code could read it. A copy of the process (process.fs) has it.
\ Around the work of threads:
\   c-heap-shared drop  pool-start throw  ...  pool-stop  c-heap-small-steps
\ Example (a large block from the shared heap, and small steps again; so on every host):
\   c-heap-shared drop  1000000 allocate throw  7 over !
\   c-heap-small-steps  dup @ .  free throw
\   \ prints: 7
\
\ State: none here; the setting is the C library's.

base @ decimal
require ./module.fs
require ./process.fs

lf-lib-private module-open
\ The parameters' numbers, as malloc.h has them.
-8 constant heap-arenas-most  -3 constant heap-alone-from  -2 constant heap-step
-1 constant heap-kept-most
process-copies? [defined] lib-sym and [if]
\ int f(int, int) of the C library, by the address f. (rdi, the data stack's address, is
\ kept on the stack, which so has the place that a C function wants.)
abi-code c-call-2 ( a1 a2 f -- r )
  di push
  di ) ax mov  8 di d) si mov  16 di d) di mov  ax call
  di pop
  ax 16 di d) mov  16 di d) ax lea  ret
end-code
: glibc-name ( -- c-addr u ) s" libc.so.6" ;
\ (A library that only answers to this name has no mallopt.)
: c-word ( c-addr u -- f | 0 )
  glibc-name open-lib dup if lib-sym else nip nip then ;
: heap-set ( n parameter -- flag )
  swap s" mallopt" c-word dup if c-call-2 1 and 0<> else drop 2drop false then ;
[else]
: heap-set ( n parameter -- false ) 2drop false ;
[then]
lf-lib set-current
: c-heap-shared ( -- flag )
  1 heap-arenas-most heap-set  1 25 lshift heap-alone-from heap-set and
  1 28 lshift heap-step heap-set and ;
: c-heap-small-steps ( -- )
  1 17 lshift heap-step heap-set drop  1 26 lshift heap-kept-most heap-set drop ;
module-close
base !
