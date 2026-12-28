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
\ NAME, then by LEAN-NAME, with bridge-find ( c-addr u -- xt | 0 ): the bridge
\ looks up no name itself. The loader of compiled code binds an exported
\ function under its C name (src/il's lf-rt-missing, rt-bind of the seed's X
\ record) and every compiled function under its Lean name (lean-code), and its
\ il-find searches lf-rt, lf-rt-missing and lean-code in that order; so
\ `' il-find is bridge-find` before the seeds load, and bridge-bind after they
\ are compiled and before they are initialised (src/il's load-bind hook), are
\ the whole binding (src/load/run.fs). The second name serves a seed that
\ holds the constructor but not the export, as a file's seed (scripts/dump_ir.lean
\ --file) does when Lean's compiler unfolded the export into the constructor.
\ `import-boxed:` makes the same for a function whose LEAN-NAME is a _boxed one
\ with a Bool result, which it unboxes. Calling an import that no word list
\ held when bound THROWs bridge-unbound (-4420) after naming itself on
\ standard error.
\
\ Example: an import found in lf-rt (as a test does, src/il loaded).
\   lf-bridge-imports order+  ' il-find is bridge-find  bridge-bind
\   3 box 4 box nat-add unbox .   \ prints 7 (nat-add is lf-rt's own)
\
\ State: the import list (its last import) and each import's found xt,
\ written at load time only: bridge-bind aborts once
\ bridge-sealed? ( -- flag ) is true (the layer entry makes it the compiled
\ program's seal, src/il's lean-code-sealed?); a call never writes.

base @ decimal
require ../lib/module.fs
require ../lib/bounds.fs
require ../lib/bytes.fs
require ../lib/slab.fs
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
lf-bridge set-current
-4420 constant bridge-unbound
defer bridge-sealed? ( -- flag )  ' false is bridge-sealed?
\ The word of a name, else 0: src/il's il-find, set by the layer entry (load/run.fs).
defer bridge-find ( c-addr u -- xt | 0 )
lf-bridge-private set-current
variable imports  0 imports !   \ the last import made (0 for none)
: ?unsealed ( -- )
  bridge-sealed? abort" the kernel bridge is sealed: no import is made or bound now" ;
\ An import's record: then NAME and LEAN-NAME (counted).
begin-structure /import
  field: im-link    \ the import made before it (0 for the first)
  field: im-xt      \ the found xt, 0 until bridge-bind finds it
  field: im-boxed   \ LEAN-NAME's boxed Bool unboxed
end-structure
: import-name ( body -- c-addr u ) /import + count ;
: import-lean ( body -- c-addr u ) import-name + aligned count ;
: unbound ( body -- )
  import-name s" Lean function not bound: " err-labelled bridge-unbound throw ;
: unboxing ( xt -- xt' )
  >r :noname r> compile, 1 postpone literal postpone rshift postpone ; ;
\ The function by LEAN-NAME, unboxed when the record says so.
: by-lean ( body -- xt | 0 )
  dup import-lean bridge-find dup 0= if nip exit then
  swap im-boxed @ if unboxing then ;
: found ( body -- xt | 0 ) dup import-name bridge-find ?dup if nip exit then by-lean ;
: bind-one ( body -- ) dup im-xt @ if drop exit then dup found swap im-xt ! ;
: import-call ( i*x body -- j*x ) dup im-xt @ ?dup if nip execute exit then unbound ;
: import-make ( flag "name" "lean-name" -- )
  ?unsealed get-current >r lf-bridge-imports set-current >in @ create >in !
  here imports @ , 0 , swap , imports !
  parse-name counted, parse-name counted, align
  r> set-current does> import-call ;
lf-bridge set-current
\ A table or memo that the heap refused: Lean's out of memory (C++'s bad_alloc).
: ?room ( outcome -- ) ok? 0= if out-of-memory then ;
\ Whether xt ended by a THROW; what lay on the stack before it is then as deep as it was.
\ (Not Ctrl-C, which Gforth throws: that is the user's, and goes on.)
-28 constant user-interrupt
: caught ( i*x xt -- j*x flag ) catch dup user-interrupt = if throw then 0<> ;
\ A slab made anew, empty, for units of a size (what it had is let go).
: units-anew ( unit slab -- )
  {: slab :}  slab slab-free  dup slab-limit-max slab slab-init ?room ;
\ n units of a size, all 0; n cells.
: units-zeroed ( n unit slab -- ) tuck units-anew slab-zeroed ?room ;
: cells-zeroed ( n slab -- ) 1 cells swap units-zeroed ;
\ Whether an import (its xt) is bound: a command without Lean's code asks before it calls.
: import-bound? ( xt -- flag ) >body im-xt @ 0<> ;
\ Every import not bound yet found by bridge-find (load time only).
: bridge-bind ( -- ) ?unsealed imports @ begin ?dup while dup bind-one im-link @ repeat ;
\ import: NAME LEAN-NAME ( -- ) an import word NAME ( i*x -- j*x ) in lf-bridge-imports.
: import: ( "name" "lean-name" -- ) false import-make ;
\ import-boxed: NAME LEAN-NAME ( -- ) the same, LEAN-NAME's boxed Bool unboxed.
: import-boxed: ( "name" "lean-name" -- ) true import-make ;
bridge-close
base !
