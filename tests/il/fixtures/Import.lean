/-
Lean's import of a library run by bin/leanforth run on the seeds of Init, Std and Lean (slice 5a
of the translation route: the module files read by src/rt/region.fs). `importCounts k exts`
imports root k of `roots` as `lean` does (importModules, the .olean files found on LEAN_PATH, the
extensions' import run when exts, enableInitializersExecution first as Lean's main does) and gives
its counts: modules, constants, whether `Nat.add` is one, the extension entries of the modules'
data in all, and each extension's entries by name. The argument enters the call, so that it is no
closed term.
-/
import Lean
open Lean

def roots : Array Name := #[`Init, `Std, `Lean]

/-- Each extension's entries over the imported modules' data, by the extension's name. -/
def extensionCounts (env : Environment) : Array (String × Nat) :=
  let m : Std.HashMap String Nat := env.header.moduleData.foldl (fun m md =>
    md.entries.foldl (fun m (n, es) => m.insert n.toString (m.getD n.toString 0 + es.size)) m) {}
  m.toArray.qsort (fun a b => a.1 < b.1)

/-- The counts of an environment, one line, then a line for each extension. -/
def countsOf (env : Environment) : String :=
  let counts := extensionCounts env
  let total := counts.foldl (· + ·.2) 0
  s!"modules {env.header.moduleNames.size} constants {env.constants.map₁.size} " ++
  s!"Nat.add {env.contains ``Nat.add} entries {total} extensions {counts.size}" ++
  String.join (counts.toList.map fun (n, c) => s!"\n{n} {c}")

unsafe def importCounts (k : Nat) (exts : Bool) : String :=
  match unsafeIO (do
    if exts then enableInitializersExecution
    searchPathRef.set (← addSearchPathFromEnv {})
    let env ← importModules #[{ module := roots[k]! }] {} (loadExts := exts)
    return countsOf env) with
  | .ok s => s
  | .error e => "error: " ++ toString e

/-- The milliseconds `importModules` takes for root k (as `importCounts`), for measurements only:
docs/development/MODULE_FILES.md compares them with native Lean's on the same machine. -/
unsafe def importMs (k : Nat) (exts : Bool) : String :=
  match unsafeIO (do
    if exts then enableInitializersExecution
    searchPathRef.set (← addSearchPathFromEnv {})
    let t0 ← IO.monoMsNow
    let env ← importModules #[{ module := roots[k]! }] {} (loadExts := exts)
    let t1 ← IO.monoMsNow
    return s!"modules {env.header.moduleNames.size} ms {t1 - t0}") with
  | .ok s => s
  | .error e => "error: " ++ toString e

-- run: importCounts 0 false
-- run: importCounts 0 true
-- run: importCounts 1 false
