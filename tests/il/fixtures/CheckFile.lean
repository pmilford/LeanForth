/-
Lean's front end on a file of its own, for bin/leanforth run on the seeds of Init, Std and Lean
(make test-il-mathlib, slice M1 of the translation route): `checkFile PATH` runs
Lean.Elab.runFrontend on the text of PATH as `lean PATH` does (enableInitializersExecution first,
as Lean's main does; the module files found on LEAN_PATH), so that what it prints can be compared
byte for byte with `lean PATH`. It gives "ok" when Lean's exit status would be 0, "failed" when 1.
-/
import Lean
open Lean

unsafe def checkFile (path : String) : String :=
  match unsafeIO (do
    enableInitializersExecution
    searchPathRef.set (← addSearchPathFromEnv {})
    let env? ← Elab.runFrontend (← IO.FS.readFile path) {} path `_stdin
    return if env?.isSome then "ok" else "failed") with
  | .ok s => s
  | .error e => "error: " ++ toString e
