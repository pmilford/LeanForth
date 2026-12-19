/-
Lean's front end run by bin/leanforth run on the seeds of Init, Std and Lean (part P3c of the
translation route): `frontend k` runs Lean.Elab.runFrontend on input k of `inputs`, as `lean`
runs a file (enableInitializersExecution first, as Lean's main does), and gives "ok" when it
returned an environment, "failed" when not, or the IO error.
The messages (#check's output) print as Lean prints them. The argument enters the call, so that
it is no closed term.
-/
import Lean
open Lean

def inputs : Array String := #["prelude\n#check Type", "prelude\n#check Prop", "#check Nat"]

/-- runFrontend on input k, the search path first set from LEAN_PATH when `path`. -/
unsafe def frontendOf (path : Bool) (k : Nat) : String :=
  match unsafeIO (do
    enableInitializersExecution
    if path then searchPathRef.set (← addSearchPathFromEnv {})
    let env? ← Elab.runFrontend inputs[k]! {} "<input>" `Frontend
    return if env?.isSome then "ok" else "failed") with
  | .ok s => s
  | .error e => "error: " ++ toString e

unsafe def frontend (k : Nat) : String := frontendOf false k
/-- An input that imports (Init): its .olean files are found on LEAN_PATH. -/
unsafe def frontendImports (k : Nat) : String := frontendOf true k

-- run: frontend 0
-- run: frontend 1
