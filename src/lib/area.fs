\ Areas: stacks of their own for a word, switched by hand on the one thread
\ (coroutines). A word in one area stops in the middle with area-go and goes on
\ later where it stopped, its data, return, float and locals stacks as they were.
\ A general tool with no Lean knowledge; untrusted. Written for the Lean runtime's
\ waiting tasks (src/rt/tasks.fs; docs/design/SUSPENDABLE_TASKS.md); lib/task.fs's
\ jobs are threads that run to their end and cannot be stopped in the middle.
\
\ The method. Gforth 1.0 lays out a thread's four stacks, each with a guard page,
\ and its user variables in one block (gforth_create_thread); here no thread is
\ started on it. area-go keeps the four stack pointers and the THROW frame on the
\ data stack, moves the user pointer to the other area (up!) and takes that one's.
\ So a THROW goes to a CATCH of the area it is thrown in, and an overflow is the
\ same THROW as on the main stacks (-3, -5, -44, -2058; -4 for an underflow).
\
\ area-new ( xt u-data u-return u-float u-locals -- area ior ) makes an area, its
\ stacks of at least so many bytes; ior is area-refused when the host has no memory,
\ no guard pages or no areas, or for a size below a page or too large for the host.
\ The first area-go to it runs xt ( -- ) on empty stacks. xt never returns and lets no
\ THROW out: either ends the process with status 1 and the error on stderr
\ (area-ended for a return). area-go to the running area goes on at once.
\
\ User variables are an area's own, set when it is made as they were then: the context
\ and its owner (lib/context.fs), BASE, STATE, where output goes, the input, the text
\ of <# #>, the THROW strings. A word that stopped in the middle finds them as it left
\ them, in whatever order the areas go on. So a new or idle area has old ones: before
\ every use of it area-lend gives it the running area's context, owner, BASE and
\ output. The old context may even be gone: the main one moves when a module that adds
\ to it loads, and context-free leaves its address in the areas that were in it. So
\ free no context that a stopped area is in. All else is shared by all areas: the
\ dictionary (HERE, PAD), the search order, open files, every VARIABLE and VALUE,
\ Gforth's first-throw and the one string that >string-execute collects: do not stop
\ inside it, unless all areas write to that string ($tmp has one for each area).
\
\ A guard page is one page, as on the main stacks: a word whose local buffer is larger
\ can step over it into the area's next stack before the THROW comes.
\ Switches are not counted here, as a count would be state of this module: a program has
\ one word that calls area-go and counts (tests/lib/test_area.py asks that of src/).
\ Areas are never unmapped, since the length of a block is known to the engine alone: a
\ caller keeps them for the next use. One not used yet takes about 40 KB of memory.
\ Areas are for one thread: never go to an area that another thread made or runs in.
\
\ Example: two words that take turns.
\   area-self constant home   variable n
\   : counts ( -- ) begin 1 n +! home area-go again ;
\   ' counts 65536 65536 65536 65536 area-new throw constant a
\   a area-go  a area-go  n @ .   \ prints: 2
\
\ Interface: areas? area-new area-go area-lend area-self area-refused area-ended.
\ Without the host's words (Gforth 0.7.3, which has no guard pages) areas? is false,
\ area-new refuses and area-go throws area-refused. State: a user variable, area-xt.
\ Requires portability.fs, context.fs, macro.fs, texts.fs and module.fs; loads
\ in decimal whatever BASE is.

base @ decimal   \ the BASE kept here returns at the end
require ./portability.fs
require ./module.fs
require ./context.fs

lf-lib-private module-open
lf-lib set-current
-4102 constant area-refused
-4103 constant area-ended     \ an area's word returned
\ Whether the host has every word used below.
[defined] gforth_create_thread [defined] up! and [defined] up@ and [defined] 's and
[defined] save-task and [defined] throw-entry and [defined] backtrace-rp0 and
[defined] holdbufptr and [defined] create-input and [defined] op-vector and
[defined] user' and [defined] $execstr-ptr and [defined] catch-nobt and
constant areas? ( -- flag )
lf-lib-private set-current

areas? [if]
user area-xt
\ The end of the process, with status 1: the host's own end of a thread gives 0.
: error-said ( error -- ) [: .error-string cr ;] stderr outfile-execute ;
: area-died ( error -- ) ['] error-said catch 1 (bye) ;
\ The area's word, on an input of its own: the one open now is freed one day.
: area-runs ( -- )
  current-input off create-input  area-xt @ execute  area-ended throw ;
\ A new area's first word: whatever ends area-runs, also no memory for the input.
: area-start ( -- ) ['] area-runs catch area-died ;
\ The user variables below throw-entry are the host's for each thread, set by it; the
\ others start as the running area's, but for those that hold its blocks of memory.
: user-copied ( area -- )
  throw-entry swap udp @ throw-entry up@ - /string move ;
: cell-off ( addr area -- ) 's off ;
: blocks-own ( area -- )
  tmp$[] over cell-off  ofile over cell-off  tfile over cell-off
  stored-backtrace over cell-off  error-stack swap cell-off ;
\ The text of <# ... #> at the end of the area's page of user variables.
: digits-own ( area -- ) {: area :}
  area pagesize + {: end :}  end word-pno-size chars - holdbufptr area 's !
  end holdptr area 's !  end holdend area 's ! ;
\ What area-go takes from the area: on its return stack a cell that rdrop drops, then
\ area-start; on its data stack the THROW frame (none), rp, fp, lp.
: first-return ( area -- rp )
  rp0 over 's @ dup rot backtrace-rp0 swap 's !
  2 cells - ['] area-start >body over cell+ ! ;
: first-data ( area rp -- ) {: area rp :}
  sp0 area 's @ 4 cells - {: sp :}
  lp0 area 's @ sp !  fp0 area 's @ sp cell+ !  rp sp 2 cells + !  0 sp 3 cells + !
  sp save-task area 's ! ;
: area-set ( xt area -- )
  dup user-copied dup blocks-own dup digits-own
  tuck area-xt swap 's !  dup first-return first-data ;
: lent ( area addr -- area ) dup @ swap 2 pick 's ! ;
\ Four sizes that the host may take: an eighth of all addresses, so no sum overflows.
: size? ( u -- flag ) pagesize -1 3 rshift within ;
: sizes? ( u1 u2 u3 u4 -- u1 u2 u3 u4 flag )
  2over size? swap size? and >r  2dup size? swap size? and r> and ;
: paged ( u -- u' ) pagesize naligned ;   \ to whole pages, as end-guard? takes them
: area-made ( u-data u-return u-float u-locals -- area | 0 )
  sizes? 0= if 2drop 2drop 0 exit then
  2>r paged >r paged r> 2r> paged >r paged r>  >r swap r> gforth_create_thread ;
\ The engine says nothing when the host refuses a guard page (Linux, when the process has
\ too many mappings; an area takes ten), and an overflow would run into the next stack.
\ So each is read: the one below the data stack, and one at the upper end of each stack.
\ (catch-nobt: no backtrace is stored of that THROW, so the next one is told with its own.
\ With room for 9 or 10 mappings the engine leaves a hole in place of the last guard page,
\ which faults as well.)
: guard? ( addr -- flag ) ['] @ catch-nobt nip 0<> ;
\ (gforth-fast's stacks begin some bytes below the page's end.)
: end-guard? ( user-addr area -- flag ) 's @ paged guard? ;
: guarded? ( area -- flag ) {: area :}  area pagesize + guard?
  sp0 area end-guard? and  rp0 area end-guard? and
  fp0 area end-guard? and  lp0 area end-guard? and ;
: if-guarded ( area | 0 -- area | 0 ) dup if dup guarded? and then ;
lf-lib set-current
: area-self ( -- area ) up@ ;
: area-new ( xt u-data u-return u-float u-locals -- area ior )
  area-made if-guarded dup 0= if nip area-refused exit then  tuck area-set 0 ;
: area-lend ( area -- )
  lf-context lent lf-owner lent base lent
  op-vector lent user' outfile-id up@ + lent $execstr-ptr lent drop ;
: area-go ( area -- )
  >r  handler @ rp@ fp@ lp@ sp@ save-task !
  r@ up!  save-task @ sp! lp! fp! rp! handler ! rdrop ;
[else]
lf-lib set-current
: area-self ( -- area ) 0 ;
: area-new ( xt u-data u-return u-float u-locals -- area ior )
  2drop 2drop drop 0 area-refused ;
: area-go ( area -- ) area-refused throw ;
: area-lend ( area -- ) drop ;
[then]
module-close
base !
