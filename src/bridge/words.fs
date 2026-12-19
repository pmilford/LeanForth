\ The kernel bridge's word lists and its imports (part P4 of
\ docs/design/TRANSLATION_ROUTE.md; docs/development/BRIDGE.md): the functions
\ Lean 4.35.0 implements in C++ over Lean's Expr, Level and Name objects, as
\ runtime words. Untrusted: a fault here makes a computation wrong, never a
\ proof accepted. On src/rt (its public words) and src/lib alone.
\
\ Word lists. The externs themselves go into lf-rt under the naming rule of
\ docs/development/RUNTIME.md (lean_expr_instantiate is expr-instantiate), so
\ that the emitter finds them; the bridge's other public words into lf-bridge,
\ its helpers into lf-bridge-private. A bridge file opens with bridge-open
\ and closes with bridge-close, as a runtime file does with rt-open: nothing
\ of the bridge stays in the search order once it has loaded.
\
\ Imports. Lean's C++ calls Lean functions exported under C names
\ (lean_expr_mk_app is Lean.mkAppEx, @[export]); the bridge calls them through
\ import words of lf-bridge-imports, made by `import: NAME LEAN-NAME` with NAME
\ the runtime word's name of the C name (expr-mk-app) and LEAN-NAME the Lean
\ function the export comes down to (Lean.Expr.app._override: mkAppEx is mkApp
\ is the constructor app, whose computed data field Lean compiles into that
\ function), or `-`. bridge-bind ( -- ) finds each import not found yet, by
\ NAME, then by LEAN-NAME, in the word lists bridge-import-from ( wid -- )
\ named (searched in that order, at most four). The loader of compiled code
\ binds an exported function under its C name (src/il's lf-rt-missing, rt-bind
\ of the seed's X record) and every compiled function under its Lean name
\ (lean-code), so `lf-rt bridge-import-from lf-rt-missing bridge-import-from
\ lean-code bridge-import-from` before the seeds load, and bridge-bind after
\ they are compiled and before they are initialised (src/il's load-bind hook),
\ are the whole binding (src/load/run.fs). The second name serves a seed that
\ holds the constructor but not the export, as a file's seed (scripts/dump_ir.lean
\ --file) does when Lean's compiler unfolded the export into the constructor.
\ `import-boxed:` makes the same for a function whose LEAN-NAME is a _boxed one
\ with a Bool result, which it unboxes. Calling an import that no word list
\ held when bound THROWs bridge-unbound (-4420) after naming itself on
\ standard error.
\
\ Example: an import found in lf-rt (as a test does).
\   lf-bridge-imports order+  lf-rt bridge-import-from  bridge-bind
\   3 box 4 box nat-add unbox .   \ prints 7 (nat-add is lf-rt's own)
\
\ State: the import list (four cells and a count) and each import's found xt,
\ written at load time only: bridge-import-from and bridge-bind abort once
\ bridge-sealed? ( -- flag ) is true (the layer entry makes it the compiled
\ program's seal, src/il's lean-code-sealed?); a call never writes.

base @ decimal
require ../lib/module.fs
require ../lib/bytes.fs
require ../rt/object.fs

[undefined] lf-bridge [if]
wordlist constant lf-bridge
wordlist constant lf-bridge-private
wordlist constant lf-bridge-imports
\ Open a bridge file: lf-rt, the imports and lf-bridge searched, helpers by default.
: bridge-open ( -- previous )
  lf-rt order+ lf-bridge-imports order+ lf-bridge order+ lf-bridge-private module-open ;
\ Close it: the search order as before bridge-open.
: bridge-close ( previous -- ) module-close order- order- order- ;
[then]

bridge-open
\ The registry: the word lists searched, and the newest import record (0: none yet).
begin-structure /registry
  field: reg-count
  field: reg-imports
  4 cells +field reg-wids
end-structure
create registry /registry allot  registry /registry erase
lf-bridge set-current
-4420 constant bridge-unbound
defer bridge-sealed? ( -- flag )  ' false is bridge-sealed?
lf-bridge-private set-current
: ?unsealed ( -- )
  bridge-sealed? abort" the kernel bridge is sealed: no import is bound now" ;
\ The xt of the name c-addr u in the import word lists, 0 when none holds it.
: import-find ( c-addr u -- xt | 0 )
  registry reg-count @ 0 ?do 2dup i cells registry reg-wids + @ search-wordlist
    if nip nip unloop exit then loop 2drop 0 ;
\ An import's record: then NAME and LEAN-NAME (counted).
begin-structure /import
  field: im-link    \ the import made before it (0 for the first)
  field: im-xt      \ the found xt, 0 until bridge-bind finds it
  field: im-boxed   \ LEAN-NAME's boxed Bool unboxed
end-structure
: import-name ( body -- c-addr u ) /import + count ;
: import-lean ( body -- c-addr u ) import-name + aligned count ;
: unbound ( body -- )
  s" Lean function not bound: " stderr write-file drop
  import-name stderr write-line drop bridge-unbound throw ;
: unboxing ( xt -- xt' ) >r :noname r> compile, postpone 1 postpone rshift postpone ; ;
\ The function by LEAN-NAME, unboxed when the record says so.
: by-lean ( body -- xt | 0 )
  dup import-lean import-find dup 0= if nip exit then
  swap im-boxed @ if unboxing then ;
: found ( body -- xt | 0 ) dup import-name import-find ?dup if nip exit then by-lean ;
: bind-one ( body -- ) dup im-xt @ if drop exit then dup found swap im-xt ! ;
: import-call ( i*x body -- j*x ) dup im-xt @ ?dup if nip execute exit then unbound ;
: import-make ( flag "name" "lean-name" -- )
  get-current >r lf-bridge-imports set-current >in @ create >in !
  here registry reg-imports @ , 0 , swap , registry reg-imports !
  parse-name counted, parse-name counted, align
  r> set-current does> import-call ;
lf-bridge set-current
\ A table or memo that the heap refused: Lean's out of memory (C++'s bad_alloc).
: ?room ( outcome -- ) ok? 0= if out-of-memory then ;
\ Search wid for the bridge's imports, after the word lists named before.
: bridge-import-from ( wid -- )
  ?unsealed registry reg-count @ 4 < 0=
  abort" bridge-import-from: four word lists already"
  registry reg-count @ cells registry reg-wids + !  1 registry reg-count +! ;
\ Every import not bound yet found in the word lists named (load time only).
: bridge-bind ( -- )
  ?unsealed registry reg-imports @ begin ?dup while dup bind-one im-link @ repeat ;
\ import: NAME LEAN-NAME ( -- ) an import word NAME ( i*x -- j*x ) in lf-bridge-imports.
: import: ( "name" "lean-name" -- ) false import-make ;
\ import-boxed: NAME LEAN-NAME ( -- ) the same, LEAN-NAME's boxed Bool unboxed.
: import-boxed: ( "name" "lean-name" -- ) true import-make ;
bridge-close
base !
