/- Module files with constants Lean's kernel never checked, for tests/elab/elab_corpus.py:
`lean --run BadModules.lean DIR` writes DIR/FalseImport.olean and the others. Lean itself
trusts what it imports, so it accepts every file that uses them. -/
import Lean
open Lean

def thm (name : Name) (type value : Expr) : ConstantInfo :=
  .thmInfo { name, levelParams := [], type, value }

/-- A proof of False that is none, a sound theorem beside it, and an instance made of the first. -/
def falseImport : Array ConstantInfo := #[
  thm `bad (mkConst ``False) (mkConst ``True.intro),
  thm `fine (mkConst ``True) (mkConst ``True.intro),
  .defnInfo { name := `instBad, levelParams := [], hints := .abbrev, safety := .safe
              type := mkApp (mkConst ``Inhabited [0]) (mkConst ``False)
              value := mkApp2 (mkConst ``Inhabited.mk [0]) (mkConst ``False) (mkConst `bad) }]

/-- An unsafe proof of False, and a theorem, safe as written, that uses it. -/
def lieImport : Array ConstantInfo := #[
  .defnInfo { name := `iu, levelParams := [], hints := .opaque, safety := .unsafe
              type := mkConst ``False, value := mkConst `iu },
  thm `lie (mkConst ``False) (mkConst `iu)]

def sorryImport : Array ConstantInfo := #[
  thm `unproved (mkConst ``False) (mkApp2 (mkConst ``sorryAx [0]) (mkConst ``False) (mkConst ``false))]

/-- An enumeration as Lean's kernel makes it, its recursor's type then replaced by False. -/
def badRecursor (env : Environment) : Except Kernel.Exception (Array ConstantInfo) := do
  let one : InductiveType := { name := `Uno, type := mkSort 1, ctors := [{ name := `Uno.mk, type := mkConst `Uno }] }
  let env ← env.addDeclCore 0 0 (.inductDecl [] 0 [one] false) none
  return #[`Uno, `Uno.mk, `Uno.rec].filterMap fun n => env.find? n |>.map fun
    | .recInfo v => .recInfo { v with type := mkConst ``False, levelParams := [] }
    | c => c

def write (dir : System.FilePath) (name : Name) (constants : Array ConstantInfo) : IO Unit :=
  saveModuleData (dir / s!"{name}.olean") name {
    isModule := false, imports := #[{ module := `Init }], constNames := constants.map (·.name)
    constants, extraConstNames := #[], entries := #[] }

def main (args : List String) : IO Unit := do
  searchPathRef.set (← addSearchPathFromEnv {})
  let dir : System.FilePath := args.head!
  let env ← importModules #[{ module := `Init }] {}
  write dir `FalseImport falseImport
  write dir `SorryImport sorryImport
  write dir `LieImport lieImport
  match badRecursor env with
  | .ok constants => write dir `BadRecursor constants
  | .error e => throw (IO.userError (← (e.toMessageData {}).toString))
