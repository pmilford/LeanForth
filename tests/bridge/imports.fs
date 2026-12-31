\ Unit tests of src/bridge/words.fs's imports: bound when the seed is compiled, before it is
\ initialised (support.fs's load-seed: load-init's load-bind hook, set by src/load/run.fs),
\ an import that no word list holds THROWs bridge-unbound when called (not bound later), an
\ import-boxed: found by its LEAN-NAME is unboxed, the names are found by src/il's il-find
\ (the bridge looks up none itself), and once the compiled program is sealed no import is
\ made or written.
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
\ il-find: lf-rt's word, a missing word's stand-in, a compiled Lean function, else 0. The
\ stand-in: get-mvar-assignment, which no lf-rt word is and the seed binds by an X record
\ (Lean.MetavarContext.getExprAssignmentExp's export).
T{ action-of bridge-find ' il-find = -> true }T
T{ s" nat-add" il-find s" nat-add" lf-rt search-wordlist drop = -> true }T
T{ s" get-mvar-assignment" lf-rt search-wordlist -> 0 }T
T{ s" get-mvar-assignment" il-find
   s" get-mvar-assignment" lf-rt-missing search-wordlist drop = -> true }T
T{ s" BridgeTest.isConstApp._boxed" il-find 0<> -> true }T
T{ s" No.Such.function" il-find -> 0 }T
\ unit-zeroed: one unit behind those that are there, all 0, though the memory was used before.
/slab buffer: some  some /slab erase   2 cells some units-anew
T{ some unit-zeroed dup 2@ rot 7 9 rot 2!  some unit-zeroed 2@  0 some slab-at 2@  some slab-count -> 0 0 0 0 7 9 2 }T
T{ 0 some slab-at 5 6 rot 2!  some slab-drop  8 8 1 some slab-at 2!  some unit-zeroed 2@  some slab-count -> 0 0 2 }T
some slab-free
\ Sealed: nothing written.
lean-code-seal
T{ bridge-sealed? -> true }T
T{ ' bridge-bind catch -> -2 }T
T{ s" import: late Late.fn" ' evaluate catch nip nip -> -2 }T   \ no import made after the seal
T{ s" late" lf-bridge-imports search-wordlist -> 0 }T
T{ c-A const-app? -> 0 }T                          \ bound imports still run
bye
