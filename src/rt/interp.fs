\ The exports of Lean 4.35.0's IR interpreter (src/library/ir_interpreter.cpp) that
\ an import reaches, answered from LeanForth's program image (the seeds' compiled
\ code, src/il), as Lean's answers them from its executable. LeanForth has no IR
\ interpreter: where Lean's would run IR that its executable lacks, these refuse
\ (a THROW of rt-no-interpreter, the name on standard error), never answer
\ otherwise. Untrusted: they run compiled code; nothing here reads or writes the
\ kernel's store.
\
\ run-mod-init-core ( sym -- r ) lean_run_mod_init_core (1187-1201; InitAttr.lean's
\ runModInitCore, sym borrowed): IO ok true when sym is the C symbol of a module
\ initialiser the image holds (the loader ran every initialiser of the image before
\ any run, as Lean's executable runs its own at start-up, so Lean's second call
\ returns at once), ok false when it holds none of that name: Lean then runs the
\ module's [init] declarations itself.
\ eval-const ( env opts c -- r ) lean_eval_const (1176-1184, with run_boxed 1160-1166
\ and call_boxed 1068-1098; Environment.lean's evalConstCore, all three borrowed):
\ Except.error "cannot evaluate code because 'D' uses 'sorry' and/or contains errors"
\ when getSorryDep names D; Except.error "(interpreter) unknown declaration 'C'" when
\ the environment holds no IR declaration C (findInterpDecl); else Except.ok of a
\ nullary declaration's value (the image's constant, boxed by the declaration's IR
\ type as box_t boxes it: a struct or union type gives Except.error "not implemented
\ yet"), or of a closure of the image's function (C._boxed when the image has it, as
\ lookup_symbol prefers the boxed symbol) taking all its parameters. Lean's option
\ interpreter.prefer_native defaults to true, so its executable's code runs too.
\
\ Hooks: the Lean exports decl-get-sorry-dep and ir-find-env-decl ( env n -- opt ),
\ both owned, bound from the seed's X records; image-init? ( c-addr u -- n ) (1: the
\ image holds the initialiser of that C symbol, 0: not, -1: its seed cut it, a P record),
\ image-name ( n escape -- s ) (Name.toString of the image, n borrowed),
\ image-constant ( n -- v true | false ) and image-function ( n -- xt true | false )
\ (n borrowed), the image's answers that src/il's loader sets (src/load/run.fs).
\ Without an image no symbol is held and nothing is compiled.
\
\ State: the hooks, set once before any run. Requires io.fs, string.fs, ctor.fs and
\ closure.fs. Example: with no image bound, no module initialiser is found.
\   s" initialize_Init" mk-string run-mod-init-core   \ IO ok (box 0)

base @ decimal
require ./io.fs
require ./string.fs
require ./ctor.fs
require ./closure.fs

rt-open
lf-rt set-current
-4313 constant rt-no-interpreter   \ IR that Lean's interpreter would run, not compiled
-4314 constant rt-init-cut   \ a module initialiser that a --reached seed cut
export-hook decl-get-sorry-dep ( env n -- opt )   \ Lean.IR.getSorryDep's export
export-hook ir-find-env-decl ( env n -- opt )     \ Lean.IR.findInterpDecl's export
defer image-init? ( c-addr u -- n )
defer image-name ( n escape -- s )
defer image-constant ( n -- v true | false )
defer image-function ( n -- xt true | false )
lf-rt-private set-current
: no-image ( n -- false ) drop false ;
:noname ( c-addr u -- n ) 2drop 0 ; is image-init?
:noname ( n escape -- s ) 2drop rt-unlinked throw ; is image-name
' no-image is image-constant  ' no-image is image-function
\ A module whose initialisers the seed cut (dump_ir.lean --reached): true would skip its
\ [init] declarations, false would run them a second time; neither is Lean's answer.
: cut-init ( c-addr u -- )
  s" leanforth: the seed cut the initialisers of " err-type err-type
  s\"  (a --reached seed); a module file's import needs them\n" err-type
  rt-init-cut throw ;
: init-answer ( c-addr u -- flag )
  2dup image-init? dup 0< if drop cut-init then nip nip 0> ;
lf-rt set-current
: run-mod-init-core ( sym -- r ) string-text init-answer 1 and box io-result-mk-ok ;
lf-rt-private set-current
\ Lean's C++ prints a name unescaped (name.cpp's operator<<: display_name, escape false).
: name+ ( s n -- s' ) 0 image-name tuck string-append swap dec ;
: except-error ( s -- r ) 0 ctor-1 ;
: except-ok ( v -- r ) 1 ctor-1 ;
: sorry-text ( d -- s ) s" cannot evaluate code because '" mk-string swap name+
  s" ' uses 'sorry' and/or contains errors" push-chars ;
: unknown-text ( c -- s ) s" (interpreter) unknown declaration '" mk-string swap name+
  s" '" push-chars ;
\ The hooks take their arguments owned; env and c stay the caller's.
: owned2 ( env c -- env c ) over inc dup inc ;
: sorry-dep ( env c -- opt ) owned2 decl-get-sorry-dep ;
: env-decl ( env c -- opt ) owned2 ir-find-env-decl ;
\ Refused: code that Lean's IR interpreter would run, which the image lacks.
: no-code ( c -- ) s" leanforth: no compiled code in the image for " err-type
  0 image-name dup string-text err-type dec
  s\" ; LeanForth has no IR interpreter (lean_eval_const)\n" err-type
  rt-no-interpreter throw ;
\ box_t by the IRType's constructor index: float uint8 uint16 uint32 uint64 usize erased
\ object tobject float32 struct union tagged void.
: box-none ( v -- v ) ;
create type-boxes
  ' box-float , ' box , ' box , ' box-uint32 , ' box-uint64 , ' box-usize ,
  ' box-none , ' box-none , ' box-none , ' box-float32 , 0 , 0 , ' box-none , ' box-none ,
\ An IRType's index; a struct or union (an object, ctor 10 or 11) gives -1.
: type-index ( t -- i ) dup 1 and if 1 rshift else drop -1 then ;
: type-box ( t -- xt | 0 ) type-index dup 0< if drop 0 exit then cells type-boxes + @ ;
: object-type? ( i -- flag ) dup 6 9 within swap 12 14 within or ;
: value-of ( c -- v ) dup image-constant if nip exit then no-code ;
\ A nullary declaration's value, boxed by its type t (an object's count raised, as
\ call_boxed does): Except.ok, or the error of box_t's struct and union.
: constant-of ( c t -- r )
  dup type-box ?dup 0= if 2drop s" not implemented yet" mk-string except-error exit then
  >r type-index object-type? swap value-of r> execute swap if dup inc then except-ok ;
: closure-of ( c arity -- r ) >r dup image-function 0= if no-code then nip
  r> 0 alloc-closure except-ok ;
: decl-arity ( decl -- n ) 1 ctor-get array-size ;
: run-decl ( c decl -- r )
  dup decl-arity ?dup if nip closure-of exit then 2 ctor-get constant-of ;
\ Option's none is box 0, a scalar; some is an object.
: decl-run ( c opt -- r ) dup scalar? if drop unknown-text except-error exit then
  dup 0 ctor-get rot swap run-decl swap dec ;
: sorry-error ( opt -- r ) dup 0 ctor-get sorry-text swap dec except-error ;
lf-rt set-current
: eval-const ( env opts c -- r ) nip 2dup sorry-dep dup scalar? 0=
  if nip nip sorry-error exit then drop tuck env-decl decl-run ;
lf-rt-private set-current
rt-close
base !
