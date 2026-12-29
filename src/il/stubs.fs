\ Bodies compiled at their first use, and what a call of one compiles. Untrusted.
\
\ A declaration's record (decls.fs) whose body is not compiled yet holds in info-maker the
\ word ( info -- ) that compiles it: a seed's body (load.fs reads it again from the seed
\ file) or a Lean.IR.Decl of a run's environment (program.fs). made ( info -- info )
\ compiles it when that is still to do; a maker that THROWs stays and runs again at the
\ next use. A record whose body does not compile becomes info-failed, and a call of it
\ prints the name and THROWs decl-failed-throw (failed-call).
\
\ Code that calls a function not compiled yet calls its stub, a deferred word that
\ function-stub ( info -- ) makes: at its first call it compiles the body and runs it on
\ the arguments, and from then on it is the compiled word (emit.fs's forward-done sets
\ it). callee-ready ( info -- ) makes the stub of a function not compiled yet that a body
\ names. It makes words, so it runs between definitions, before that body is compiled. A
\ constant needs nothing: a read of one not compiled yet compiles as emit.fs's
\ constant-value, which makes it first. stub-word ( info xt -- xt' )
\ makes a nameless word that runs xt on info.
\
\ il-find ( c-addr u -- xt | 0 ) the word of a name: a runtime word (lf-rt, then
\ lf-rt-hooks), a not-yet word (lf-rt-missing) or a compiled Lean function or constant's
\ cell (lean-code; a body is compiled when it is asked for), in that order, else 0;
\ another layer binds its imports by it and looks up nothing itself (the kernel bridge,
\ src/load/run.fs).
\
\ Example (tests/il/il.fs): a function of one argument compiled at its first call.
\   s" T.f" info-make constant f
\   :noname ( info -- ) [: 1+ ;] swap info-xt ! ; f info-maker !
\   f function-stub  f info-xt @ constant g   41 g execute .   f info-maker @ .
\   \ prints: 42 0
\
\ State: the records and the dictionary, written at a body's first use, during a run too
\ and after the seal (which closes the set of declarations, not their bodies). Two tasks
\ must not compile at once: there is no lock, because one task at a time runs compiled
\ code (src/rt/tasks.fs runs every task on one thread; heap.fs, emit.fs's closed terms)
\ until part P6 gives the dictionary and the records the heap's lock.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ../lib/module.fs
require ./decls.fs

lf-il-private module-open
: missing? ( info -- flag ) info-kind @ info-missing = ;
\ What compiled code calls in place of a declaration that did not compile, or that the
\ run's program does not have (its info-thunk THROWs Lean's error).
: failed-call ( info -- ) dup missing? if dup info-thunk @ execute then
  ." call of a declaration that did not compile: " info-name@ type cr
  decl-failed-throw throw ;
lf-il set-current
: made ( info -- info )
  dup info-maker @ ?dup if over swap execute 0 over info-maker ! then ;
\ A function's word replaced in every call of it, before the program is sealed: the word
\ it had, for the new one to call.
: function-replaced ( xt info -- old-xt )
  lean-code-sealed? abort" a function replaced after the program was sealed"
  made dup info-xt @ >r info-xt ! r> ;
lf-il-private set-current
\ Made, or the THROW of a call of a body that did not compile.
: made-usable ( info -- info ) made dup info-kind @ info-failed = if failed-call then ;
\ A stub's action.
: run-function ( i*x info -- x ) made-usable info-xt @ execute ;
\ (Locals: a definition being made keeps cells on the stack.)
: stub-word ( info xt -- xt' ) {: info xt :}
  :noname info postpone literal xt compile, postpone ; ;
\ The record is written last: a THROW before (no dictionary left) leaves it as it was.
: deferred-stub ( info -- ) dup ['] run-function stub-word noname defer latestxt
  tuck defer! over info-xt ! info-function swap info-kind ! ;
\ Machine code has stubs of its own (native/compile.fs); stub-set makes one run xt.
defer function-stub ( info -- )   ' deferred-stub is function-stub
defer stub-set ( xt stub -- )     ' defer! is stub-set
\ The maker of a name that a Q record announces, until its declaration comes.
: undeclared ( info -- ) info-failed swap info-kind ! ;
\ A constant's cell: of its name in the image, nameless in a run's program.
: cell-make ( info -- )
  dup info-decl @ if align else dup info-name@ lean-code ['] create named-in then
  here 0 , swap info-cell ! ;
: function-ready ( info -- ) dup info-xt @ if drop else function-stub then ;
: cell-ready ( info -- ) dup info-cell @ if drop else cell-make then ;
: callee-ready ( info -- ) dup info-maker @ 0<> over info-kind @ info-function = and
  if function-ready else drop then ;
\ The body of a name compiled, if it is a declaration's, and a constant's cell made.
: made-code ( c-addr u -- ) info-find ?dup 0= if exit then
  made dup info-kind @ info-constant = if cell-ready else drop then ;
lf-il set-current
: il-find ( c-addr u -- xt | 0 )
  2dup rt-search if nip nip exit then
  2dup lf-rt-missing search-wordlist if nip nip exit then
  2dup made-code lean-code search-wordlist 0= if 0 then ;
module-close
base !   \ the BASE this file was loaded with
