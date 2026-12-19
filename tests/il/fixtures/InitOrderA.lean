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
-- Names of the form of the compiler's closed terms (`X._closed_N`) that are a user's constants
-- (review tr-p3b L2): one with an init function and a plain one, read by the importing file.
initialize Foo._closed_1 : IO.Ref Nat ← IO.mkRef 7
def Bar._closed_2 : Nat := (List.range 10).foldl (· + ·) 0
