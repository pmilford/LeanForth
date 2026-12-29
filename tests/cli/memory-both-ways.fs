\ For test_memory_both_ways.py, which looks at the memory of the copies from outside; not a
\ test by itself. The words are the product's here: words-both-ways.fs compares calls, with a
\ log within the words, and so sees no write that nothing reads.
\   gforth-fast tests/cli/memory-both-ways.fs PLANT OUT0 OUT1 OUT2 EXPORT...
\ Each export is checked in three copies of this process: twice as Forth, once as machine
\ code. The line "copies P0 P1 P2" gives their numbers; each writes its report to its OUT and
\ says "ready", and then waits for a byte of standard input. Before the first, the lines "own
\ FROM TO" and "body ADDRESS": what may differ, as it is what makes the difference; and "stack
\ ADDRESS", an address in each of the stacks, which hold remnants.
\ PLANT 1: the machine code's copy also writes one cell that nobody reads.
require ../../src/lib/native/noted.fs
\ The clocks stand still, as no two runs read the same time.
: utime ( -- d ) 0 0 ;
: cputime ( -- d d ) 0 0 0 0 ;
require ../../src/load/cli-checker.fs
require ../../src/lib/process.fs
require ../../src/lib/native/translate.fs
require ../support/two-ways.fs
: ?enough ( n -- ) 10000 < abort" memory-both-ways.fs: too few words have machine code" ;
words-both-ways ?enough

lf-native order+
: .own ( addr u -- ) over + swap ." own " u. u. cr ;
: .bodies ( -- ) changes slab-count 0 ?do ." body " i changes slab-at cell+ @ u. cr loop ;
: .may-differ ( -- ) cr
  code-base code-size .own  changes slab-data drop changes slab-used-bytes .own  .bodies ;
previous
: .stacks ( -- ) sp@ ." stack " u. cr  rp@ ." stack " u. cr  lp@ ." stack " u. cr
  fp@ ." stack " u. cr ;
.may-differ .stacks

variable written   variable plant?   next-arg s>number drop plant? !
3 constant copies#   create outs copies# cells allot
: out-opened ( i -- ) next-arg w/o create-file throw fileno swap cells outs + ! ;
: outs-opened ( -- ) copies# 0 do i out-opened loop ;
outs-opened
2variable export
: export-checked ( -- )
  cli-options cli-no-manifest 1 cli-jobs!  export 2@ cli-check ." code " . cr ;
: its-way ( i -- )
  copies# 1- = if as-code plant? @ written ! else as-forth then ;
19 constant line-fd   \ standard output as it was
: ?copied ( flag -- ) 0= abort" memory-both-ways.fs: no descriptor" ;
1 line-fd fd-onto ?copied
create gate 0 ,
: waits ( -- ) s\" ready\n" line-fd fd-write-all drop  gate 1 0 fd-read drop ;
: its-work ( i -- )   \ (a THROW is printed, as it must be the same one)
  cells outs + @ 1 fd-onto drop
  ['] export-checked catch ?dup if ." THROW " . cr then  stdout flush-file drop ;
: one-copy ( i -- pid )
  process-fork ?dup if nip exit then
  dup its-way  its-work waits  0 process-end ;
: three ( -- p0 p1 p2 ) copies# 0 do i one-copy loop ;
: ended ( p0 p1 p2 -- ) copies# 0 do process-ended drop loop ;
: tried ( c-addr u -- )
  export 2!  stdout flush-file throw  three
  ." copies " 3dup rot . swap . . cr  stdout flush-file throw  ended ;
: all-tried ( -- ) begin next-arg dup while tried repeat 2drop ;
all-tried bye
