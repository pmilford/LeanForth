\ Unit tests of src/bridge/words.fs's imports: bound when the seed is compiled, before it is
\ initialised (support.fs's load-seed: load-init's load-bind hook, set by src/load/run.fs),
\ an import that no word list holds THROWs bridge-unbound when called (not bound later), an
\ import-boxed: found by its LEAN-NAME is unboxed, at most four word lists are searched, and
\ once the compiled program is sealed neither the word lists nor the imports are written.
include support.fs
: c-A ( -- e ) s" A" cst ;
\ Imports made after the binding: unbound until bridge-bind, which finds what it can.
import: no-such-import No.Such.function
import-boxed: const-app? BridgeTest.isConstApp._boxed
T{ ' no-such-import catch -> bridge-unbound }T      \ unbound: never found at its call
bridge-bind
T{ ' no-such-import catch -> bridge-unbound }T
T{ c-A const-app? s" F" cst c-A app const-app? -> 0 1 }T   \ by LEAN-NAME, its Bool unboxed
T{ 3 box 4 box nat-add unbox -> 7 }T
\ Four word lists at most (src/load/run.fs names three).
T{ lf-rt ' bridge-import-from catch -> 0 }T
T{ lf-rt ' bridge-import-from catch nip -> -2 }T
\ Sealed: nothing written.
lean-code-seal
T{ bridge-sealed? -> true }T
T{ ' bridge-bind catch -> -2 }T
T{ lf-rt ' bridge-import-from catch nip -> -2 }T
T{ c-A const-app? -> 0 }T                          \ bound imports still run
bye
