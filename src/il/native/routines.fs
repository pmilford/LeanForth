\ Lean's functions in machine code: what they share. Untrusted; x86-64 and gforth-fast
\ alone (docs/design/MACHINE_CODE.md, slice 2). Loaded where native-host? is true.
\
\ A function of n parameters is entered by call with its arguments on the data stack, the
\ last in r8, and leaves its result in r8, as the machine code of our own words does
\ (lib/native/engine.fs). [r13], the place of r8 in memory, is spare in it.
\
\ Its execution token. entry-new ( -- xt ) makes a nameless word whose body is one cell:
\ the address of the machine code. Forth runs it by EXECUTE through enter-lean, the code
\ field that all of them share; machine code calls by the cell. So a caller compiled
\ before the function reaches it too. first-call, ( info -- addr ) lays down what the
\ cell holds until then: code that compiles the body and goes on in it.
\ entry-code ( xt -- addr ) the machine code of any word: an entry's, one of our own
\ words', or a way into the engine.
\
\ The routines, called with one argument in a register. All keep the registers of pool
\ (regs.fs), so that a function's variables stay where they are; rax, rcx, rdx change:
\   small-new     rcx a size class, its offset: rax a new small object's memory. Counts a
\                 heartbeat, as object.fs's alloc-small
\   dying         rax an object whose count reached 0: freed, with all that dies with it
\                 (object.fs's obj-del)
\   constant-code rax a constant's record: rax its value (emit.fs's constant-value)
\   delete-code   rax an object: del-object
\ keeping ( xt n out -- addr ) makes such a routine of a word ( x1 .. xn -- [y] ): the
\ arguments in rax, rdx; the result, when out is 1, in rax.
\
\ State: none but the region and the dictionary.

base @ decimal
require ../../lib/native/translate.fs
require ../../rt/ir.fs
require ../emit.fs

lf-il order+  lf-il-private order+
' known alias il-known   \ regs.fs has a word of that name
lf-native order+
wordlist constant lf-il-native
lf-il-native module-open

\ ---- What the routines use of the runtime, and where it is in a context.
lf-rt order+ lf-rt-private order+
' bump constant x-bump   ' del-kind constant x-del-kind   ' del-object constant x-delete
classes lf-context @ - constant classes-at
heartbeat lf-context @ - constant heartbeat-at
page-mask constant page-bits   max-ctor-tag constant last-ctor
/class 32 <> [if] .( native/routines.fs: another size of a size class) cr abort [then]
order- order-
lf-context up@ - constant context-at
: context, ( reg -- ) dup >r user-area,  context-at r@ r> ld, ;
: r13-moved, ( n -- ) cells ?dup if r13 r13 lea, then ;   \ n cells

\ ---- Execution tokens.
: next, ( -- ) cell rbx add#,  0 rbx jump-by, ;
: enter-lean, ( -- addr )   \ (EXECUTE leaves the execution token in rdx)
  code-aligned  swap-stacks, rbx push,  0 rdx call-by,  rbx pop, swap-stacks,  next, ;
' enter-lean, with-codes constant enter-lean
: native-entry? ( xt -- flag ) >code-address enter-lean = ;
\ (Gforth's general-compile, is of no use: EXECUTE after a number known while compiling is
\ compiled as that word, by general-compile, once more, without end.)
: entry-compile, ( xt -- ) postpone literal lits, postpone execute ;
: entry-new ( -- xt )
  noname create  ['] entry-compile, set-optimizer  0 ,
  latestxt enter-lean over only-code-address! ;
: entry-code ( xt -- addr ) dup native-entry? if @ else target-code then ;

\ ---- Routines made of words.
create arguments-in rax , rdx ,
: pool-reg ( i -- reg ) cells pool + @ ;
: pool-saved, ( -- ) pool# 0 do i pool-reg push, loop ;
: pool-restored, ( -- ) 0 pool# 1- do i pool-reg pop, -1 +loop ;
: argument-placed, ( n i -- )   \ argument i of n
  dup cells arguments-in + @ {: n i reg :}
  i 1+ n = if reg r8 mov, else reg i negate cells r13 st, then ;
: arguments-placed, ( n -- ) dup 0 ?do dup i argument-placed, loop  1 swap - r13-moved, ;
: keeping ( xt n out -- addr )
  {: xt n out :}  xt entry-code  code-aligned swap
  pool-saved,  n arguments-placed,  call,  r8 rax mov,
  out 1- r13-moved,  pool-restored, ret, ;
: routine ( xt n out -- addr ) ['] keeping with-codes ;

\ ---- A small object's memory.
x-bump 1 1 routine constant bump-code
: slot-taken, ( -- )   \ rcx: the size class's address
  0 rcx rax ld,  rax tested  cc-= jump-if-soon,
  0 rax rdx ld,  rdx 0 rcx st,  ret,
  lands-soon  rcx rax mov,  bump-code jump, ;
: small-new, ( -- addr )
  code-aligned  rdx context,  1 heartbeat-at rdx add#-to,
  rdx rcx add,  classes-at rcx rcx lea,  slot-taken, ;
' small-new, with-codes constant small-new

\ ---- An object that dies: rdi is the list of those still to free, linked through their
\ headers' low 48 bits as object.fs has it.
x-del-kind 2 1 routine constant kind-dead
: listed, ( -- )   \ rcx, whose count reached 0
  0 rcx r8 ld,  48 r8 shr#,  48 r8 shl#,  rdi r8 or,  r8 0 rcx st,  rcx rdi mov, ;
: child-down, ( -- )   \ rcx: a field's value
  rcx bit0-tested, cc-<> jump-if-soon,
  1 0 rcx cmp#-with32,  cc-u< jump-if-soon,  cc-= jump-if-soon,
  {: scalar persistent last :}  -1 0 rcx add#-to32,  jump-soon,
  last lands-soon  listed,  lands-soon  persistent lands-soon  scalar lands-soon ;
: children-down, ( -- )   \ of the constructor rax, whose header is in rdx
  48 rdx shr#,  rdx rdx low8,  cell rax rsi lea,  rdx tested cc-= jump-if-later,
  code-here  0 rsi rcx ld,  cell rsi add#,  child-down,  1 rdx sub32#,  cc-<> jump-if,
  lands ;
: slot-back, ( -- )   \ the small object rax is its class's first free slot
  rax rcx mov,  page-bits rcx and#,  0 rcx rcx ld,  2 rcx shl#,   \ 4 * its size
  rdx context,  rdx rcx add,
  classes-at 32 - rcx rdx ld,  rdx 0 rax st,  rax classes-at 32 - rcx st, ;
: one-freed, ( -- )   \ rax
  0 rax rdx ld,  rdx rcx mov,  56 rcx shr#,  last-ctor rcx cmp#,  cc-u> jump-if-later,
  children-down, slot-back,  jump-soon,  swap lands
  rax rdx mov,  rdi rax mov,  kind-dead call,  rax rdi mov,  lands-soon ;
: next-freed, ( loop -- )
  rdi tested cc-= jump-if-soon, swap
  rdi rax mov,  0 rax rdi ld,  16 rdi shl#,  16 rdi shr#,  jump,  lands-soon ;
: dying, ( -- addr )
  code-aligned  rsi push, rdi push, r8 push,  0 rdi lit,
  code-here one-freed, next-freed,  r8 pop, rdi pop, rsi pop, ret, ;
' dying, with-codes constant dying

\ ---- Constants, and a function's first call.
' constant-value 1 1 routine constant constant-code
x-delete 1 0 routine constant delete-code
: body-made ( info -- addr ) made-usable info-xt @ ['] entry-code with-codes ;
' body-made 1 1 routine constant make-code
: make-and-go, ( -- addr ) code-aligned make-code call,  rax jump-reg, ;
' make-and-go, with-codes constant make-and-go
: first-call, ( info -- addr ) code-here swap  rax lit,  make-and-go jump, ;
module-close order- order- order-
base !
