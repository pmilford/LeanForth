/- Module files that Lean's own commands do not write, for tests/bridge/built.fs, which gives them to
src/bridge/built.fs as if a file's process had sent them
(`lean --run tests/bridge/built-modules.lean DIR`, kept in tests/bridge/fixtures/built).
- Base has axioms P, Q : Prop, p : P, q : Q. All below import it, and what is said.
- One proves `tw` by p and `h` by tw. Wrong proves `tw` by q; Other by an axiom of its own; Over, which imports
  One, again by q.
- Stray proves `u` by `tw`, and Alike `h` by `tw` as One does; neither imports a module that has `tw`. Loop, which
  imports Alike, proves `tw` by `h`.
- Bad has a right proof of `z`, then a wrong one of `x` and `y` over it; Fine has right ones of all three.
- TwoBad proves `tw` and then `h` by q, as Wrong does the one. Clash proves another `tw`, by q : Q. Prefixed has the one name `pre.tw`.
- N1 and N2 have each a definition `n`, not the same. Loose has an unsafe axiom, and a theorem over it.
- Two: `tw`, twice. Free has a definition that rests on no axiom; Marked that and an unsafe one that uses itself.
- Sorry has the axiom `sorryAx`, a theorem by it and one by p.
- Numbered has the names `pre.1` and `pre.tw`. OddName's one name is the number 7, NoImports' imports are, and SigShape's
  names of constants in `.ir.sig`: no Lean code that is not unsafe makes such.
- IrName has a constant's name in `.ir`, and no constant.
- Parted, in five parts: `claim` : P, a theorem, which the first two parts show as an axiom. IrConst has a constant in `.ir`,
  SigConst one in `.ir.sig`, IrImports other imports in `.ir`, OneImport others in the second part, NoFlag says in the
  second part that it is no module, Shown shows `claim` : Q, and Served does in the second part alone.
-/
import Lean
open Lean

def P := mkConst `P
def ax (name : Name) (type : Expr) (isUnsafe := false) : ConstantInfo :=
  .axiomInfo { name, levelParams := [], type, isUnsafe }
def thm (name value : Name) (type := P) : ConstantInfo :=
  .thmInfo { name, levelParams := [], type, value := mkConst value }
def defn (name value : Name) : ConstantInfo :=
  .defnInfo { name, levelParams := [], type := mkSort 0, value := mkConst value, hints := .abbrev, safety := .safe }

def data (imports : Array Name) (constants : Array ConstantInfo) (isModule := false) : ModuleData :=
  { isModule, imports := imports.map ({ module := · }), constNames := constants.map (·.name), constants,
    extraConstNames := #[], entries := #[] }

/-- The number 7 where something else belongs. -/
unsafe def seven {α : Type} : α := unsafeCast (7 : Nat)

unsafe def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "usage: DIR")
  let file (name : Name) (ending : String) := System.FilePath.mk dir / s!"{name}.{ending}"
  let save (name : Name) (constants : Array ConstantInfo) (imports : Array Name := #[]) :=
    saveModuleData (file name "olean") name (data (#[`Base] ++ imports) constants)
  let prop := mkSort 0
  saveModuleData (file `Base "olean") `Base
    (data #[] #[ax `P prop, ax `Q prop, ax `p P, ax `q (mkConst `Q)])
  save `One #[thm `tw `p, thm `h `tw]
  save `Wrong #[thm `tw `q]
  save `Other #[ax `p2 P, thm `tw `p2]
  save `Over #[thm `tw `q] #[`One]
  save `Stray #[thm `u `tw]
  save `Alike #[thm `h `tw]
  save `Loop #[thm `tw `h] #[`Alike]
  save `Bad #[thm `z `p, thm `x `q, thm `y `x]
  save `Fine #[thm `x `p, thm `y `x, thm `z `p]
  save `TwoBad #[thm `tw `q, thm `h `q]
  save `Clash #[thm `tw `q (mkConst `Q)]
  save `Prefixed #[thm `pre.tw `p]
  save `N1 #[defn `n `P]
  save `N2 #[defn `n `Q]
  save `Loose #[ax `trick P true, thm `user `trick]
  save `Two #[thm `tw `p, thm `tw `p]
  let falsum := .forallE `p prop (.bvar 0) .default
  let free : ConstantInfo :=
    .defnInfo { name := `free, levelParams := [], type := prop, value := falsum, hints := .abbrev, safety := .safe }
  save `Free #[free]
  let marked : ConstantInfo := .defnInfo
    { name := `marked, levelParams := [], type := prop, value := mkConst `marked, hints := .opaque, safety := .unsafe }
  save `Marked #[free, marked]
  save `Sorry #[ax `sorryAx P, thm `open `sorryAx, thm `shut `p]
  save `Numbered #[thm (.num `pre 1) `p, thm `pre.tw `p]
  save `OddName #[thm seven `p]
  saveModuleData (file `NoImports "olean") `NoImports { (data #[] #[thm `z `p]) with imports := seven }
  let shown := #[ax `claim P]
  let part (constants : Array ConstantInfo) (imports := #[`Base]) (isModule := true) := data imports constants isModule
  let five (name : Name) (first second sig ir : ModuleData) : IO Unit := do
    saveModuleDataParts name #[(file name "olean", first), (file name "olean.server", second),
      (file name "olean.private", part #[thm `claim `p])]
    saveModuleDataParts name #[(file name "ir.sig", sig), (file name "ir", ir)]
  let none := data #[] #[]
  let ir := part #[]
  five `Parted (part shown) (part shown) none ir
  five `IrConst (part shown) (part shown) none (part shown)
  five `IrName (part shown) (part shown) none { part #[] with constNames := #[`claim] }
  five `SigConst (part shown) (part shown) (data #[] shown) ir
  five `IrImports (part shown) (part shown) none (part #[] #[])
  five `OneImport (part shown) (part shown #[]) none ir
  five `NoFlag (part shown) (part shown (isModule := false)) none ir
  five `Served (part shown) (part #[ax `claim (mkConst `Q)]) none ir
  five `Shown (part #[ax `claim (mkConst `Q)]) (part #[ax `claim (mkConst `Q)]) none ir
  five `SigShape (part shown) (part shown) { none with constNames := seven } ir
