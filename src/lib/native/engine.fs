\ Machine code beside Gforth's engine: calls from one to the other. A general tool with
\ no Lean knowledge; untrusted. Loaded only where native-host? is true (noted.fs).
\
\ What gforth-fast 1.0.0 keeps where, on x86-64 (translate.fs compares the engine's own
\ code before anything of this runs): rbx the address of the next cell to execute, r8
\ the top of the data stack, whose place in memory is [r13], r13 the data stack, r14 the
\ return stack, rbp the locals, r12 the floating-point stack; [rsp+8], in the engine's
\ frame, holds the user area. The other registers are free between two primitives. A
\ primitive ends with mov rax,[rbx], jmp rax.
\
\ In our code rsp is Forth's return stack, and r14 keeps the engine's rsp: swap-stacks,
\ goes from one state to the other. So call and ret use the return stack, and CATCH,
\ THROW and a change of task, which move it, work as ever. Gforth handles signals on a
\ stack of their own.
\
\   engine-call, ( xt -- addr )  code that our code can call and that runs xt, any word,
\       in the engine
\   way-in, ( addr -- addr' )  code whose address can stand in the first cell of a colon
\       word's body: it runs our code at addr. The cell before addr' holds addr
\   guard, ( prim -- addr' )  the same for a word that uses its caller's return address
\       and stays threaded, prim being its first cell: called by the engine it goes on;
\       called by our code, whose return address it could not read, it THROWs
\       native-caller
\   execute-code ( -- addr )  code that runs the xt in rax: one of our words at once,
\       any other in the engine. ways-end ( addr -- ) the ways in lie from there to
\       code-here
\
\ State: the two bounds of the ways in, written once.

base @ decimal
require ./asm.fs

lf-lib-private module-open
lf-lib set-current
-4143 constant native-caller   \ a word that uses its caller's return address was
                               \ reached from machine code (through a deferred word)
module-close

lf-native module-open
: a-colon ( -- ) ;
' a-colon >code-address constant enter-colon
-16 constant code-field   \ from an xt to its code's address
: colon? ( xt -- flag ) >code-address enter-colon = ;
: swap-stacks, ( -- ) rsp r14 xchg, ;
: next, ( -- ) cell rbx add#, 0 rbx rax ld, rax jump-reg, ;
\ The user area's address, in our code.
: user-area, ( reg -- ) 8 r14 rot ld, ;

\ ---- From our code into the engine, which goes on afterwards at a cell of ours that
\ leads back. back-cell, lays it down, with the code it leads to next, and puts its
\ address, or n bytes more, into the lea at the place at.
: back-cell, ( at n -- )
  code-here negate 7 and code-allot
  code-here + swap lands-at  code-here cell+ code-cell ;
: colon-call, ( xt -- )
  rax lea-later, swap  rax push, swap-stacks,  >body rbx lea-abs, 0 rbx jump-by,
  0 back-cell, ;
\ To the xt in rdx by its code field, as EXECUTE does: that adds a cell to rbx.
: engine-jump, ( -- )
  rbx lea-later,  swap-stacks,  code-field rdx jump-by,  -1 cells back-cell, ;
: engine-call, ( xt -- addr )
  code-aligned swap  dup colon? if colon-call, else rdx lea-abs, engine-jump, then
  swap-stacks, ret, ;

\ ---- From the engine into our code.
: way-in, ( addr -- addr' )
  dup code-cell  code-here swap
  swap-stacks, call, swap-stacks,  0 r14 rbx ld,  cell r14 r14 lea,  0 rbx jump-by, ;
: caller-refused ( -- ) native-caller throw ;
: guard, ( prim -- addr' )
  code-aligned swap
  0 r14 rax ld,  code-base rcx lea-abs,  rcx rax sub,  code-size rax cmp#,
  cc-u< jump-if-later, swap  rax lit, rax jump-reg,
  lands  ['] caller-refused >body rbx lea-abs,  0 rbx jump-by, ;

\ ---- An execution token, in rax.
2variable ways   0 0 ways 2!   \ the end, the start
: ways-end ( addr -- ) code-here ways 2! ;
: way-bound, ( a-addr cc -- at )  >r rdx lea-abs, 0 rdx rcx cmp-with, r> jump-if-later, ;
\ Jumps, whose places are left, when the word of xt rax has no way in; else rcx is its.
: no-way-in, ( -- at at at )
  code-field rax rcx ld,  enter-colon rdx lit,  rdx rcx cmp,  cc-<> jump-if-later,
  0 rax rcx ld,  ways cell+ cc-u< way-bound,  ways cc-u>= way-bound, ;
: execute-code, ( -- addr )
  code-aligned  no-way-in,  -8 rcx jump-by,
  lands lands lands  rax rdx mov,  engine-jump,  swap-stacks, ret, ;
' execute-code, with-codes constant execute-code
module-close
base !
