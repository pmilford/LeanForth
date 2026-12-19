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
\ function), or `-`. An import word finds its function at its first call, by
\ NAME, then by LEAN-NAME, in the word lists bridge-import-from ( wid -- )
\ named (searched in that order, at most four). The loader of compiled code
\ binds an exported function under its C name (src/il's lf-rt-missing, rt-bind
\ of the seed's X record) and every compiled function under its Lean name
\ (lean-code), so `lf-rt bridge-import-from lf-rt-missing bridge-import-from
\ lean-code bridge-import-from` after loading src/il is the whole binding
\ (src/load/run.fs). The second name serves a seed that holds the constructor
\ but not the export, as a file's seed (scripts/dump_ir.lean --file) does when
\ Lean's compiler unfolded the export into the constructor. `import-boxed:`
\ makes the same for a function whose LEAN-NAME is a _boxed one with a Bool
\ result, which it unboxes. An import that no word list holds THROWs
\ bridge-unbound (-4420) after naming itself on standard error. The found xt
\ is kept in the word: a write after the program is sealed, of the same value
\ whatever task makes it.
\
\ Example: an import found in lf-rt (as a test does).
\   lf-bridge-imports order+  lf-rt bridge-import-from
\   3 box 4 box nat-add unbox .   \ prints 7 (nat-add is lf-rt's own)
\
\ State: the import list (four cells and a count, written while loading)
\ and each import's found xt.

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
-4420 constant bridge-unbound
create import-wids 4 cells allot
variable import-count
\ The xt of the name c-addr u in the import word lists, 0 when none holds it.
: import-find ( c-addr u -- xt | 0 )
  import-count @ 0 ?do 2dup i cells import-wids + @ search-wordlist
    if nip nip unloop exit then loop 2drop 0 ;
\ An import's record: the found xt (0 until found), the unboxing flag, NAME
\ and LEAN-NAME (counted).
: import-name ( body -- c-addr u ) 2 cells + count ;
: import-lean ( body -- c-addr u ) import-name + aligned count ;
: unbound ( body -- )
  s" Lean function not bound: " stderr write-file drop
  import-name stderr write-line drop bridge-unbound throw ;
: unboxing ( xt -- xt' ) >r :noname r> compile, postpone 1 postpone rshift postpone ; ;
\ The function by LEAN-NAME, unboxed when the record says so.
: by-lean ( body -- xt | 0 )
  dup import-lean import-find dup 0= if nip exit then
  swap cell+ @ if unboxing then ;
: found ( body -- xt | 0 ) dup import-name import-find ?dup if nip exit then by-lean ;
\ The import's xt, found and kept at its first call.
: import-xt ( body -- xt )
  dup @ ?dup if nip exit then dup found ?dup if tuck swap ! exit then unbound ;
: import-make ( flag "name" "lean-name" -- )
  get-current >r lf-bridge-imports set-current
  >in @ create >in ! 0 , , parse-name counted, parse-name counted, align r> set-current
  does> import-xt execute ;
lf-bridge set-current
\ Three cells copied, and dropped (the walks keep two nodes and a record).
: 3dup ( x1 x2 x3 -- x1 x2 x3 x1 x2 x3 ) 2 pick 2 pick 2 pick ;
: 3drop ( x1 x2 x3 -- ) 2drop drop ;
\ A table or memo that the heap refused: Lean's out of memory (C++'s bad_alloc).
: ?room ( outcome -- ) ok? 0= if out-of-memory then ;
\ Search wid for the bridge's imports, after the word lists named before.
: bridge-import-from ( wid -- )
  import-count @ 4 < 0= abort" bridge-import-from: four word lists already"
  import-count @ cells import-wids + ! 1 import-count +! ;
\ import: NAME LEAN-NAME ( -- ) an import word NAME ( i*x -- j*x ) in lf-bridge-imports.
: import: ( "name" "lean-name" -- ) false import-make ;
\ import-boxed: NAME LEAN-NAME ( -- ) the same, LEAN-NAME's boxed Bool unboxed.
: import-boxed: ( "name" "lean-name" -- ) true import-make ;
bridge-close
base !
