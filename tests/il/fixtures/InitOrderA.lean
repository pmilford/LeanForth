/-
The module that tests/il/fixtures/InitImports.lean imports (review tr-p3a M4, the reviewer's
OrdA): initialisers of both attributes that nothing calls, each appending to an IO.Ref, which
Lean's main runs, in declaration order, before the importing module's. scripts/il_fixtures.py
compiles it (lean -o, on LEAN_PATH) before it dumps the importing file and links it into the
native program.
-/
initialize logA : IO.Ref (List String) ← IO.mkRef []
def pushA (s : String) : IO Unit := logA.modify (· ++ [s])
initialize pushA "A1"
builtin_initialize pushA "A2"
initialize kA : Nat ← do pushA "A3"; pure 10
