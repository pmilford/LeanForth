/-
The initialisers of an imported module (review tr-p3a M4): InitOrderA's `initialize pushA "A1"`
and `builtin_initialize pushA "A2"` are reached by no code of this file, yet Lean's main runs
every imported module's initialiser before the program, so trail sees A1 and A2 (and the length
5 that cB counts). The file's seed holds every initialiser of its imports (scripts/dump_ir.lean's
file mode); bin/leanforth run runs them, in Lean's order. Each `-- run: NAME ARG...` line is a run
of `bin/leanforth run --seed tests/il/fixtures/init-imports.seed NAME ARG...` whose output must
equal what pinned Lean's compiled program prints (scripts/il_fixtures.py: native, since #eval
does not run builtin_initialize).
-/
import InitOrderA
initialize pushA "B1"
initialize cB : Nat ← do pushA "B2"; return (← logA.get).length + kA
unsafe def trail (n : Nat) : List String :=
  match unsafeIO logA.get with | .ok v => v ++ [toString (n + cB)] | .error _ => []
-- A user's constants named as closed terms are (review tr-p3b L2): initialised, never read lazily.
unsafe def closedNames (n : Nat) : String :=
  match unsafeIO Foo._closed_1.get with | .ok v => s!"{v + n} {Bar._closed_2}" | .error _ => ""
-- run: trail 0
-- run: trail 5
-- run: closedNames 1
