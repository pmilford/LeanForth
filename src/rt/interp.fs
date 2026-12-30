\ The exports of Lean 4.35.0's IR interpreter (src/library/ir_interpreter.cpp, "cpp"
\ below) that an import and the elaborator reach. LeanForth has no IR interpreter: a
\ declaration of the program image (the seeds' compiled code) runs from there, as Lean's
\ from its executable, and any other is compiled to a Forth word from its IR at its first
\ call (src/il/program.fs, which sets the hooks code-value, code-boxed and code-init!).
\ Here are Lean's rules and its exact error texts. Untrusted: this runs compiled code;
\ nothing here reads or writes the kernel's store.
\
\ run-mod-init-core ( sym -- r ) lean_run_mod_init_core (cpp 1187-1201; InitAttr.lean's
\ runModInitCore, sym borrowed): IO ok true when sym is the C symbol of a module
\ initialiser the image holds (the loader ran every initialiser of the image before
\ any run, as Lean's executable runs its own at start-up, so Lean's second call
\ returns at once), ok false when it holds none of that name: Lean then runs the
\ module's [init] declarations itself (run-init).
\ eval-const ( env opts c -- r ) lean_eval_const (1176-1184, with run_boxed 1160-1166
\ and call_boxed 1068-1098; Environment.lean's evalConstCore, all three borrowed):
\ Except.error "cannot evaluate code because 'D' uses 'sorry' and/or contains errors"
\ when getSorryDep names D; Except.error "(interpreter) unknown declaration 'C'" when
\ the environment holds no IR declaration C (findInterpDecl); else Except.ok of a
\ nullary declaration's value (code-value, boxed by the declaration's IR type as box_t
\ boxes it: a struct or union type gives Except.error "not implemented yet"), or of a
\ closure of the function (code-boxed) taking all its parameters.
\ run-init ( env opts decl init -- r ) lean_run_init (1130-1150 and 1202-1206; InitAttr's
\ runInit, all borrowed): the IO action init run on the world; an ok result's value marked
\ persistent and kept as decl's (code-init!), an IO error given back as it is, a C++
\ exception as an IO userError of its text. No sorry check here, as in Lean.
\ Lean's option interpreter.prefer_native (default true, cpp 54-55, 1050) at false makes
\ Lean interpret what its executable holds too, but for an extern and a declaration with
\ an init attribute (cpp 848). eval-const and run-init hand it to the program with each
\ call, and program.fs then compiles the environment's IR instead of taking the image's.
\
\ Exceptions. Lean's interpreter reports an error by a C++ exception, which eval-const and
\ run-init turn into their results. raise ( s -- ) keeps the String s and THROWs
\ rt-exception; caught-text ( code -- s ) takes it back, any other THROW passed on. The
\ texts, each with a name as C++ prints it (unescaped): unknown-text ( n -- s ) (cpp
\ 873-875), init-read-text ( n -- s ) (920-923), no-native-text ( env n -- s ) (967-973),
\ no-ir-text ( n -- s ) (183-188, an extern asked for its body).
\ They come when the code runs, as in Lean, not when it is compiled.
\
\ Hooks. The Lean exports decl-get-sorry-dep, ir-find-env-decl, ir-find-env-decl-boxed
\ ( env n -- opt ), get-symbol-stem ( env n -- s ), get-regular-init-fn-name-for
\ ( env n -- opt ), get-init-fn-name-for ( env n -- opt ) (the builtin ones too) and
\ get-export-name-for ( env n -- opt ) (program.fs asks both), and
\ mk-mangled-boxed-name ( s -- s' ) take their arguments owned
\ and are bound from the seed's X records (owned2 ( env n -- env n ) counts both first);
\ options-get-bool ( opts n default -- flag ), Option.getBool's, owns opts and n too.
\ options-ready ( -- ) registers interpreter.prefer_native, the one option that Lean's
\ C++ registers (cpp 1213), so that -D and set_option know it: src/il/run.fs asks for it
\ when the modules are initialised. It is register-option ( n decl -- r ), the export of
\ Lean.registerOption; without one in the seeds nothing knows of options, and nothing is
\ done.
\ The others borrow and are set by src/load/run.fs: image-init?
\ ( c-addr u -- n ) (1: the image holds the initialiser of that C symbol, 0: not, -1: its
\ seed cut it, a P record), image-name ( n escape -- s ) (Name.toString of the image),
\ code-value ( env n -- v ) (a constant's value, unboxed), code-boxed ( env n -- xt ) (the
\ word that a closure of the function holds: boxed parameters and result), code-init!
\ ( v env n -- ) (an [init] constant's value, unboxed, kept), code-native! ( flag -- )
\ (whether the lookups that follow prefer the image's code). Without an image no symbol
\ is held and code is refused (rt-no-interpreter).
\
\ State: the hooks, set once before any run, and the text of the exception being thrown,
\ in the task's context. Requires io.fs, string.fs, ctor.fs and closure.fs.
\ Example: with no image bound, no module initialiser is found.
\   s" initialize_Init" mk-string run-mod-init-core   \ IO ok (box 0)

base @ decimal
require ./io.fs
require ./string.fs
require ./ctor.fs
require ./closure.fs
require ../lib/context.fs
require ../lib/bounds.fs

rt-open
lf-rt set-current
-4313 constant rt-no-interpreter   \ no compiled code, and none can be made here
-4314 constant rt-init-cut   \ a module initialiser that a --reached seed cut
-4315 constant rt-exception  \ a C++ exception of Lean's interpreter, its text kept
export-hook decl-get-sorry-dep ( env n -- opt )   \ Lean.IR.getSorryDep's export
export-hook ir-find-env-decl ( env n -- opt )     \ Lean.IR.findInterpDecl's export
export-hook ir-find-env-decl-boxed ( env n -- opt )   \ findInterpDeclBoxed's: n._boxed
export-hook get-symbol-stem ( env n -- s )        \ Lean.getSymbolStem's
export-hook get-regular-init-fn-name-for ( env n -- opt )   \ getRegularInitFnNameFor?'s
export-hook get-init-fn-name-for ( env n -- opt )   \ getInitFnNameFor?'s
export-hook get-export-name-for ( env n -- opt )   \ getExportNameFor?'s
export-hook mk-mangled-boxed-name ( s -- s' )     \ Lean.mkMangledBoxedName's
defer image-init? ( c-addr u -- n )
defer image-name ( n escape -- s )
defer code-value ( env n -- v )
defer code-boxed ( env n -- xt )
defer code-init! ( v env n -- )
defer code-native! ( flag -- )
export-hook register-option ( n decl -- r )   \ Lean.registerOption's
export-hook options-get-bool ( opts n default -- flag )   \ Lean.Option.getBool's
lf-rt-private set-current
: no-code ( env n -- ) 2drop rt-no-interpreter throw ;
:noname ( c-addr u -- n ) 2drop 0 ; is image-init?
:noname ( n escape -- s ) 2drop rt-unlinked throw ; is image-name
' no-code is code-value  ' no-code is code-boxed
:noname ( v env n -- ) rot drop no-code ; is code-init!
' drop is code-native!
:noname ( n decl -- r ) dec dec io-ok-unit ; is register-option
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
\ ---- Exceptions and their texts
lf-rt-private set-current
1 cells context-record: exception   \ the String of the exception thrown, or 0
lf-rt set-current
: raise ( s -- ) exception cell-take ?dup if dec then exception ! rt-exception throw ;
: caught-text ( code -- s ) dup rt-exception <> if throw then drop exception cell-take ;
lf-rt-private set-current
\ Lean's C++ prints a name unescaped (name.cpp's operator<<: display_name, escape false).
: name+ ( s n -- s' ) 0 image-name tuck string-append swap dec ;
: string+ ( s t -- s' ) tuck string-append swap dec ;
: sorry-text ( d -- s ) s" cannot evaluate code because '" mk-string swap name+
  s" ' uses 'sorry' and/or contains errors" push-chars ;
lf-rt set-current
: unknown-text ( n -- s ) s" (interpreter) unknown declaration '" mk-string swap name+
  s" '" push-chars ;
: init-read-text ( n -- s )
  s" cannot evaluate `[init]` declaration '" mk-string swap name+
  s" ' in the same module" push-chars ;
: no-ir-text ( n -- s ) s" (interpreter) IR of declaration '" mk-string swap name+
  s" ' not available; this may point to a missing `meta` check in a metaprogram"
  push-chars ;
\ Both counted: the hooks take their arguments owned; env and n stay the caller's.
: owned2 ( env n -- env n ) over inc dup inc ;
lf-rt-private set-current
\ s, then the two symbols Lean looked for, and how to get them.
: symbols+ ( s env n -- s' ) owned2 get-symbol-stem dup dup inc mk-mangled-boxed-name
  rot s" ' (symbols '" push-chars swap string+ s" ' or '" push-chars swap string+ ;
: remedy+ ( s -- s' )
  s\" ').\nFor declarations from `Init`, `Std`, or `Lean`, you need to set " push-chars
  s" `supportInterpreter := true` in the relevant `lean_exe` statement in" push-chars
  s"  your `lakefile.lean`." push-chars ;
lf-rt set-current
: no-native-text ( env n -- s )
  s" Could not find native implementation of external declaration '" mk-string over name+
  -rot symbols+ remedy+ ;
lf-rt-private set-current
: sorry-dep ( env n -- opt ) owned2 decl-get-sorry-dep ;
\ n's IR declaration, counted, or Lean's exception (cpp 872-878).
: need-decl ( env n -- decl )
  tuck owned2 ir-find-env-decl option-take ?dup if nip exit then unknown-text raise ;
\ box_t by the IRType's constructor index: float uint8 uint16 uint32 uint64 usize erased
\ object tobject float32 struct union tagged void.
: box-none ( v -- v ) ;
create type-boxes
  ' box-float , ' box , ' box , ' box-uint32 , ' box-uint64 , ' box-usize ,
  ' box-none , ' box-none , ' box-none , ' box-float32 , 0 , 0 , ' box-none , ' box-none ,
create type-unboxes   \ and unbox_t
  ' unbox-float , ' unbox , ' unbox , ' unbox-uint32 , ' unbox-uint64 , ' unbox-usize ,
  ' box-none , ' box-none , ' box-none , ' unbox-float32 , 0 , 0 ,
  ' box-none , ' box-none ,
\ An IRType's index; a struct or union (an object, ctor 10 or 11) gives -1.
: type-index ( t -- i ) dup 1 and if 1 rshift else drop -1 then ;
\ The word of type t in one of the tables; a struct's or union's has none (box_t's throw).
: type-word ( t table -- xt )
  swap type-index dup 0< if drop 0 else cells + @ then
  ?dup 0= if s" not implemented yet" mk-string raise then ;
: object-type? ( i -- flag ) dup 6 9 within swap 12 14 within or ;
: decl-type ( decl -- t ) 2 ctor-get ;
: decl-arity ( decl -- n ) 1 ctor-get array-size ;
\ A nullary declaration's value, boxed by its type (an object's count raised, as
\ call_boxed does).
: constant-of ( env n decl -- x ) decl-type {: t :}
  code-value t type-boxes type-word execute t type-index object-type? if dup inc then ;
: closure-of ( env n arity -- x ) >r code-boxed r> 0 alloc-closure ;
\ call_boxed with no argument: a constant's value or a function's closure, owned.
: call-boxed ( env n -- x ) 2dup need-decl dup >r decl-arity ?dup
  if closure-of else r@ constant-of then r> dec ;
: sorry-check ( env n -- )
  sorry-dep option-take ?dup if dup sorry-text swap dec raise then ;
: run-boxed ( env n -- x ) 2dup sorry-check call-boxed ;
\ run_init's end for an ok result: its value persistent, kept as n's by its type.
: unboxed-as ( v decl -- v' ) decl-type type-unboxes type-word execute ;
: init! ( v env n -- ) {: v env n :} v scalar? 0= if v mark-persistent then
  env n need-decl v over unboxed-as env n code-init! dec ;
: init-run ( env n init -- r ) {: env n init :} 1 env init call-boxed apply-1
  dup io-result-is-ok if io-result-take-value env n init! io-ok-unit then ;
\ The option's value; the look costs no heartbeats (Lean keeps it with its interpreter).
: prefer-native-name ( -- n ) 0 box s" interpreter" mk-string name-mk-str
  s" prefer_native" mk-string name-mk-str ;
: prefer-native? ( opts -- flag )
  heartbeats@ swap dup inc prefer-native-name 1 options-get-bool swap heartbeats! ;
: data-true ( -- d ) 1 0 1 alloc-ctor 1 swap 0 u8-field! ;   \ DataValue.ofBool true
\ Its OptionDecl: name, declName, defValue, descr, deprecation?.
: prefer-native-decl ( -- decl )
  prefer-native-name 0 box data-true
  s" (interpreter) whether to use precompiled code where available" mk-string
  0 box  0 5 0 ctor-n ;
: options-taken ( opts -- ) prefer-native? code-native! ;
lf-rt set-current
: options-ready ( -- ) prefer-native-name prefer-native-decl register-option dec ;
: eval-const ( env opts c -- r ) over options-taken nip ['] run-boxed catch ?dup
  if nip nip caught-text except-error else except-ok then ;
: run-init ( env opts n init -- r ) rot options-taken ['] init-run catch ?dup
  if >r 2drop drop r> caught-text mk-io-user-error io-result-mk-error then ;
lf-rt-private set-current
rt-close
base !
