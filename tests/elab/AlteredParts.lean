/- Copies of module A of tests/elab/modules.txt whose private part is not what its main part was
made with, or, for the variant shown-otherwise, whose other parts are not: `lean --run AlteredParts.lean DIR` reads DIR/A.olean and its other parts and writes
DIR/VARIANT/A.olean and so on. Lean never compares the parts. -/
import Lean
open Lean

def endings : Array String := #["olean", "olean.server", "olean.private"]

def mapConstant (name : Name) (f : ConstantInfo → ConstantInfo) (data : ModuleData) : ModuleData :=
  { data with constants := data.constants.map fun c => if c.name == name then f c else c }

def without (name : Name) (data : ModuleData) : ModuleData :=
  { data with constNames := data.constNames.filter (· != name)
              constants := data.constants.filter (·.name != name) }

def hidIs (n : Nat) : Expr :=
  mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) (mkConst `hid) (mkNatLit n)

def onTheorem (f : TheoremVal → ConstantInfo) : ConstantInfo → ConstantInfo
  | .thmInfo v => f v
  | c => c

def onDefinition (n : Nat) : ConstantInfo → ConstantInfo
  | .defnInfo v => .defnInfo { v with value := mkNatLit n }
  | c => c

def variants : List (String × (ModuleData → ModuleData)) := [
  ("retyped", mapConstant `hidT (onTheorem fun v => .thmInfo { v with type := hidIs 4 })),
  ("lacking", without `hidT),
  ("other-parameters", mapConstant `hidT (onTheorem fun v => .thmInfo { v with levelParams := [`u] })),
  ("other-value", mapConstant `hid (onDefinition 4)),
  ("other-exposed-value", mapConstant `shown (onDefinition 5)),
  ("assumed-behind", mapConstant `hidT (onTheorem fun v => .axiomInfo { v with isUnsafe := false }))]

def outerVariants : List (String × (ModuleData → ModuleData)) := [
  ("shown-otherwise", mapConstant `shown (onDefinition 5))]

def main (args : List String) : IO Unit := do
  let dir : System.FilePath := args.head!
  let parts ← readModuleDataParts (endings.map fun e => dir / s!"A.{e}")
  let altered := variants.map (·, true) ++ outerVariants.map (·, false)
  for ((name, change), private?) in altered do
    IO.FS.createDirAll (dir / name)
    let datas := parts.mapIdx fun i (data, _) => if (i == 2) == private? then change data else data
    saveModuleDataParts `A (endings.zipWith (fun e d => (dir / name / s!"A.{e}", d)) datas)
