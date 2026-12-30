\ The code of a run that is not in the program image: declarations that arrive with an
\ import (or are made in the file being elaborated) as Lean.IR.Decl objects of an
\ environment, each compiled to a Forth word when it is first called. Lean interprets them
\ (src/library/ir_interpreter.cpp, "cpp"); here ir-object.fs reads the Decl and emit.fs
\ compiles it. Untrusted.
\
\ code-value-of ( env n -- v ), code-boxed-of ( env n -- xt ) and init-value!
\ ( v env n -- ) are the hooks code-value, code-boxed and code-init! of src/rt/interp.fs.
\ program-counts ( -- records bodies ) how many declarations the run met and how many it
\ compiled.
\
\ Which code runs (lookup_symbol, cpp 827-868). A declaration found in the environment is
\ the image's when Lean's executable would hold its symbol: Lean's own getSymbolStem
\ gives l_NAME, a module without a package (the toolchain's), and the image has code of
\ that name. The stem of a package's declaration is lp_PACKAGE_NAME, never the image's,
\ whatever its name. Any other declaration gets a record of its own (decls.fs's
\ /lean-info) with a stub. (Lean then also looks for the C name that the declaration is
\ exported under, any symbol of its executable, and runs that; the image does not know
\ which names those are, so a declaration with @[export] is refused when it would run.
\ Mathlib and its packages have none.)
\ With interpreter.prefer_native=false (prefer-native! ( flag -- ), the hook code-native!)
\ only an extern and a declaration with an init attribute, builtin or not, are looked for
\ in the image (cpp 848), under either name; all else is compiled from the environment's
\ IR, its callees too, whenever they are compiled (info-own). A Decl has one record: the
\ option at its first lookup decides, as Lean's process keeps the first lookup of a name.
\
\ Records and stubs. The key of a record is the address of the Decl object, never its
\ name: an environment only grows and a function's callees are declared before it, so
\ every environment that holds a Decl holds the same Decls of its callees, and two
\ environments with different code under one name hold different Decls and get different
\ words. The table counts each key, so its address is never used again. A stub is a
\ deferred word (stubs.fs, as a seed's body has): at the first call it reads the Decl,
\ compiles it, is set to the new word
\ and runs it; a callee met while reading gets its own record and stub. A record counts
\ the environment it was found in until it is compiled, and its callees are found there.
\ A Name's record is remembered by the Name object's address for one environment, the last
\ one asked (a body names its callees by the same few objects).
\
\ Constants (cpp 881-932) are computed at their first read and kept as long as the record
\ (Lean: as long as one interpreter; seen only by a constant's side effects). An [init]
\ constant has the value that run-init kept for it, by its name (g_init_globals), else
\ its read raises Lean's error.
\ Errors come when the code runs: a callee that is not declared, or an extern that the
\ image lacks, compiles to a call that raises Lean's text (interp.fs's raise).
\ A Decl that is not well formed, or a form without words (struct and union), is refused:
\ a message on standard error and a THROW of ir-refused-throw, nothing compiled of it.
\
\ Heartbeats. Reading and compiling run Lean's own code (findInterpDecl, getSymbolStem),
\ which allocates; the heartbeat count is put back after it (else a tactic near
\ maxHeartbeats would differ). Native Lean does not compile, but it runs those lookups
\ too, once a name for each interpreter (lookup_symbol, get_decl), and counts them:
\ LeanForth may count fewer. Not measured (slice M2).
\
\ State: one program record in the task's context (lib/context.fs); the compiled words and
\ records stay in the dictionary until the process ends. Compiling writes the dictionary,
\ so one task at a time runs such code (part P6 gives it the heap's lock). A compile
\ inside another's reading (a task that Lean's code waits for) takes a second emitter.
\ Requires ir-object.fs, emit.fs, image.fs and src/rt. Example (tests/il/program.fs): with
\ an environment env that declares `twice`, compiled and run once.
\   env n-twice code-boxed-of 21 box swap execute unbox .  program-counts . .
\   \ prints: 42 1 1

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ../lib/module.fs
require ../lib/memo.fs
require ../lib/slab.fs
require ../lib/context.fs
require ../lib/bounds.fs
require ../lib/bytes.fs
require ../lib/decimal.fs
require ./il.fs
require ./decls.fs
require ./stubs.fs
require ./emit.fs
require ./image.fs
require ./ir-object.fs

lf-il set-current
lf-il-private module-open
rt-needs inc dec option-take ctor-get array-size string-text out-of-memory heartbeats@
rt-needs heartbeats! ir-find-env-decl ir-find-env-decl-boxed get-symbol-stem
rt-needs get-regular-init-fn-name-for get-init-fn-name-for get-export-name-for raise
rt-needs unknown-text
rt-needs ?room init-read-text no-native-text no-ir-text owned2
begin-structure /il-program
  /memo +field prog-codes     \ a Decl object -> its record
  /memo +field prog-names     \ a Name object -> its record in prog-env
  field: prog-env             \ the environment prog-names is of, counted, or 0
  field: prog-own             \ interpreter.prefer_native is false for the lookups now
  /slab +field prog-inits     \ the records with a value of run-init
  field: prog-em              \ an emitter not in use, or 0
  field: prog-records  field: prog-bodies
end-structure
/il-program context-record: program
67108864 constant program-arena   \ of the IL of one declaration (most are under 100 kB)

\ ---- emitters: one kept between compiles; a compile inside another makes a second
: new-emitter ( -- em ) program-arena il-arena-new [rt] ?room emit-new [rt] ?room ;
: free-emitter ( em -- ) dup emit-arena swap emit-free il-arena-free ;
: take-emitter ( -- em ) program prog-em cell-take ?dup 0= if new-emitter then ;
: give-emitter ( em -- ) program prog-em dup @ if drop free-emitter else ! then ;
: program-free ( -- ) program prog-codes memo-free program prog-names memo-free
  program prog-inits slab-free program prog-em cell-take ?dup if free-emitter then ;
' program-free context-teardown

\ ---- Lean's lookups (the hooks take their arguments owned; env and n stay ours)
: find-decl ( env n -- d | 0 ) [rt] owned2 [rt] ir-find-env-decl [rt] option-take ;
: find-boxed ( env n -- d | 0 ) [rt] owned2 [rt] ir-find-env-decl-boxed [rt] option-take ;
\ A module without a package: its symbols are l_NAME (mkPackageSymbolPrefix).
: l-stem? ( env n -- flag ) [rt] owned2 [rt] get-symbol-stem
  dup [rt] string-text s" l_" string-prefix? swap [rt] dec ;
: some? ( opt -- flag ) [rt] option-take dup if [rt] dec true then ;
: init-fn? ( env n -- flag ) [rt] owned2 [rt] get-regular-init-fn-name-for some? ;
: decl-name-of ( d -- n ) 0 [rt] ctor-get ;   \ borrowed

: init-marked? ( env n -- flag ) [rt] owned2 [rt] get-init-fn-name-for some? ;
: export-name? ( env n -- flag ) [rt] owned2 [rt] get-export-name-for some? ;

\ ---- interpreter.prefer_native: the names met under the other value are forgotten. (A
\ compile leaves the value its code was asked for under; interp.fs sets it at each call.)
: own! ( flag -- )
  dup program prog-own @ = if drop exit then  program prog-own !
  program prog-env cell-take ?dup if [rt] dec then ;
\ (A Decl that is not well formed is no extern: stub-record then refuses it by its name.)
: extern? ( d -- flag ) ['] extern-decl? catch if drop false then ;
\ Whether Lean looks for a symbol of its executable (cpp 848).
: looked-for? ( env n d own? -- flag )
  0= if 2drop drop true exit then
  extern? if 2drop true else init-marked? then ;

\ ---- refusals
: refuse ( info c-addr u -- )
  rot info-name@ s" leanforth: refused: the IR of " err-labelled
  s" leanforth: the reason: " err-labelled ir-refused-throw throw ;
\ The reason of outcome full, the limit of the nesting printed before it.
: full-reason ( -- c-addr u )
  nest-limit u>decimal s" leanforth: the deepest nesting of a body: " err-labelled
  s" no room for its IL, or its join points and case arms nest deeper than that" ;
\ The outcome of a THROW of the reader: malformed, or no room.
: refuse-read ( info code -- ) seed-caught outcome-full =
  if full-reason else s" it is not a well-formed Lean.IR.Decl" then refuse ;

\ ---- compiling a record's Decl
defer name-record ( env n -- info )
: callee-of ( n info -- info' ) dup info-own @ own!  info-env @ swap name-record ;
: decl-into ( info em -- decl ) {: info em :}
  info info-decl @ ['] callee-of info em emit-arena read-decl ;
: read-checked ( info em -- decl ) dup emit-arena il-empty
  over >r ['] decl-into catch ?dup if nip nip r@ swap refuse-read then r> drop ;
\ The environment is needed until the body is compiled.
: env-done ( info -- ) info-env cell-take ?dup if [rt] dec then ;
: compile-with ( info em -- ) 2dup read-checked {: info em decl :}
  em decl info emit-code ok? 0= if info em emit-why why-text refuse then
  1 program prog-bodies +! info env-done ;
: compile-one ( info -- ) take-emitter ['] compile-with ['] give-emitter finally ;
\ Refused: Lean may run another function, found by the C name (cpp 855-864).
: by-symbol? ( info -- flag )
  {: info :} info info-env @  info info-decl @ dup decl-name-of swap  info info-own @
  looked-for? ;
: ?exported ( info -- info ) dup by-symbol? 0= if exit then
  dup info-env @ over info-decl @ decl-name-of export-name? if
  s" its @[export] name, which Lean looks up in its executable, is not supported yet"
  refuse then ;
\ An extern has no code to compile. Called with arguments: call's error (cpp 966-973);
\ read as a constant, or its closure run: decl_fun_body's (cpp 183-188).
: no-native ( info -- )
  dup info-env @ swap info-decl @ decl-name-of [rt] no-native-text [rt] raise ;
: no-ir ( info -- ) ?exported info-decl @ decl-name-of [rt] no-ir-text [rt] raise ;
\ A record whose IR was refused stays refused.
: usable ( info -- info ) dup info-kind @ info-failed = if decl-failed-throw throw then ;
: compile-own ( info -- )
  ?exported dup info-decl @ extern-decl? if no-native then compile-one ;
: compile-uncounted ( info beats -- ) drop compile-own ;
: beats-back ( beats -- ) [rt] heartbeats! ;
: compile-record ( info -- )
  usable [rt] heartbeats@ ['] compile-uncounted ['] beats-back finally ;

\ ---- stubs
\ The value that run-init kept under info's name for another Decl object of it.
: init-named ( info -- v true | false )
  info-name @ program prog-inits slab-data cells bounds ?do
    dup i @ info-name @ cell-counted= if drop i @ info-cell @ @ true unloop exit then
  cell +loop drop false ;
\ An [init] constant that no run-init gave a value (cpp 919-923).
: init-read ( info -- v )
  ?exported info-decl @ decl-name-of [rt] init-read-text [rt] raise ;
: init-constant? ( info -- flag ) dup info-env @ swap info-decl @ decl-name-of init-fn? ;
\ A constant's first read (emit.fs's lazy@ keeps the value). A value of run-init's counts
\ first, whatever the environment says of [init] (cpp 886-892): a file with a `module`
\ header does not see that attribute on an import's constant.
: run-constant ( info -- v ) dup init-named if nip exit then
  dup init-constant? if init-read exit then
  dup info-decl @ extern-decl? if no-ir then dup compile-record info-thunk @ execute ;
: own-stub ( info -- ) ['] compile-record over info-maker ! function-stub ;
: constant-stub ( info -- ) dup cell-make dup lazy-mark
  info-constant over info-kind ! dup ['] run-constant stub-word swap info-thunk ! ;

\ ---- records
\ An empty record of Name n's text.
: text-record ( n -- info ) 1 name-string dup [rt] string-text info-lay swap [rt] dec ;
\ Decl d of env, not in the image: its shape checked, then its stub.
: stub-record ( env d -- info ) dup decl-name-of text-record {: env d info :}
  env [rt] inc env info info-env ! d info info-decl !  program prog-own @ info info-own !
  d ['] decl-shape catch ?dup if nip info swap refuse-read then
  obj-type? info info-obj ! [rt] array-size info info-arity ! drop
  info dup info-arity @ if own-stub else constant-stub then info ;
: record-counted ( info -- info ) 1 program prog-records +! ;
: code-at ( d -- a-addr | 0 ) 0 program prog-codes memo-at ;
\ Keep info as d's record; the table counts d.
: keep-code ( d info -- ) over [rt] inc swap 0 program prog-codes memo! [rt] ?room ;
: inits-limit ( -- n ) cell slab-limit-max ;
: inits-ready ( -- ) program prog-inits dup slab-live? if drop exit then
  cell inits-limit rot slab-init [rt] ?room ;
: tables-ready ( -- ) 1 1 program prog-codes memo-once [rt] ?room
  1 1 program prog-names memo-once [rt] ?room inits-ready ;
\ d's own record, made once: compiled from its IR, never the image's.
: own-record ( env d -- info ) dup code-at ?dup if nip nip @ exit then
  tuck stub-record tuck keep-code record-counted ;
\ The image's record of n when Lean's executable would hold n's symbol, else 0.
: image-record ( env n -- info | 0 ) tuck l-stem? if image-info else drop 0 then ;
: decl-record ( env n d -- info ) dup code-at ?dup if >r drop 2drop r> @ exit then
  {: env n d :}  env n d program prog-own @ looked-for? if
    env n image-record ?dup if d over keep-code exit then then env d own-record ;
\ The record of a name that env does not declare: a call raises Lean's error.
: raise-unknown ( info -- ) info-decl @ [rt] unknown-text [rt] raise ;
: unknown-record ( n -- info ) dup text-record tuck info-decl !
  info-missing over info-kind ! ['] raise-unknown over info-thunk ! ;
\ ( env n d -- info ), d counted by find-decl and given back.
: found-record ( env n d -- info ) dup >r decl-record r> [rt] dec ;
: new-record ( env n -- info )
  2dup find-decl ?dup if found-record exit then nip dup [rt] inc unknown-record ;

\ ---- names in one environment
: names-of ( env -- ) program prog-env @ over = if drop exit then
  dup [rt] inc program prog-env dup @ swap rot swap ! ?dup if [rt] dec then
  1 1 program prog-names memo-ready [rt] ?room ;
:noname ( env n -- info ) tables-ready over names-of
  dup 0 program prog-names memo-at ?dup if nip nip @ exit then
  2dup new-record rot names-of tuck swap 0 program prog-names memo!
  [rt] ?room ; is name-record

\ ---- the hooks of src/rt/interp.fs
\ An image's record whose body is compiled now (its kind is asked next).
: image-made ( info -- info ) dup info-source @ if made then ;
\ n's record in env, by a Name that may not outlive the call, or Lean's error.
: record-of ( env n -- info ) tables-ready
  2dup find-decl ?dup if found-record image-made usable exit then
  nip [rt] unknown-text [rt] raise ;
: no-native-of ( env n -- ) [rt] no-native-text [rt] raise ;
: constant? ( info -- flag ) info-kind @ info-constant = ;
\ The image's function, its boxed form first (cpp 851-862).
: image-boxed ( env n -- xt ) dup compiled-function if nip nip exit then no-native-of ;
\ What a closure of info itself runs: its word; of an extern, stub_m's error.
: closure-xt ( info -- xt )
  dup info-decl @ extern-decl? if ['] no-ir stub-word exit then info-xt @ ;
\ A compiled function's boxed form is another declaration (cpp 1085-1090): found by the
\ function's name, since NAME._boxed of an import may have no module of its own.
: own-boxed ( env n info -- xt ) >r 2dup find-boxed ?dup
  if nip tuck own-record swap [rt] dec r> drop else 2drop r> then closure-xt ;
lf-il set-current
: code-value-of ( env n -- v )
  2dup record-of dup constant? if nip nip constant-value exit then drop no-native-of ;
: code-boxed-of ( env n -- xt )
  2dup record-of dup info-decl @ if own-boxed exit then drop image-boxed ;
: init-value! ( v env n -- ) 2dup record-of dup constant? 0= if drop no-native-of then
  nip nip dup program prog-inits slab-push [rt] ?room info-cell @ ! ;
: prefer-native! ( flag -- ) 0= own! ;
: program-counts ( -- records bodies ) program prog-records cell-pair@ ;
module-close
base !   \ the BASE this file was loaded with
