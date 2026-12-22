/- Module files that Lean's own commands do not write easily, for tests/cli/test_olean.py
(`lean --run tests/cli/olean-modules.lean DIR`): each imports Init.Prelude and is saved
with Lean's saveModuleData as DIR/NAME.olean.
- Large: `deep : Nat`, Nat.succ applied 20,000 times, and `long : String`, a literal of
  70,000 characters.
- Two and Both, for --session: Two has a theorem `twice`, a definition `n` := 2; Both
  imports it and has `twice` too, a theorem `bad` whose proof is of another type, `overBad`
  that uses it, and `last`, which is right. Clash has another `n`.
- SmallTwo, SmallBoth, SmallClash, SmallClashLate, SmallUnsafe, SmallCycle, SmallStray, SmallMid, SmallWarn: the
  same without any import of
  Lean's, over axioms of their own, for tests/cli/library.fs, which reads them from
  tests/bridge/fixtures (SmallCycle imports itself; test_olean.py compares those files with new ones).
  SmallStray has True's block, constants that say they belong to a block that does not have
  them (a constructor and a recursor of True that True does not list, a recursor of no type,
  a constructor of a type that is not there, a type whose block is said to be True's), a
  theorem over the first, and one that is right.
  SmallMid has False's block and True's, with `lost` (a type whose block is said to be
  True's) between True and True.intro, then two axioms, a wrong theorem and a right one.
  SmallWarn has an inductive type whose data say, wrongly, that it is recursive, a theorem
  over it, and one that is right.
- UsesUnsafe: an unsafe axiom, and a theorem marked safe whose proof is that axiom. -/
import Lean
open Lean

def deep (n : Nat) : Expr :=
  n.fold (fun _ _ e => mkApp (mkConst ``Nat.succ) e) (mkConst ``Nat.zero)

def defn (name type : Name) (value : Expr) : ConstantInfo :=
  .defnInfo { name, levelParams := [], type := mkConst type, value, hints := .abbrev,
              safety := .safe }

def usesUnsafe : Array ConstantInfo :=
  let t := mkConst ``True
  #[.axiomInfo { name := `trick, levelParams := [], type := t, isUnsafe := true },
    .thmInfo { name := `user, levelParams := [], type := t, value := mkConst `trick }]

def thm (name type value : Name) : ConstantInfo :=
  .thmInfo { name, levelParams := [], type := mkConst type, value := mkConst value }

def save (dir : System.FilePath) (name : Name) (constants : Array ConstantInfo)
    (imports : Array Import := #[]) (base : Array Import := #[{ module := `Init.Prelude }]) :
    IO Unit :=
  saveModuleData (dir / s!"{name}.olean") name
    { isModule := false, imports := base ++ imports,
      constNames := constants.map (·.name), constants, extraConstNames := #[], entries := #[] }

def ax (name : Name) (type : Expr) (isUnsafe := false) : ConstantInfo :=
  .axiomInfo { name, levelParams := [], type, isUnsafe }

def small (dir : System.FilePath) : IO Unit := do
  let prop := mkSort Level.zero
  let n (k : Name) : ConstantInfo := .defnInfo {
    name := `n, levelParams := [], type := prop, value := mkConst k, hints := .abbrev,
    safety := .safe }
  let save (name : Name) (constants : Array ConstantInfo) (imports : Array Name) : IO Unit :=
    save dir name constants (imports.map fun m => { module := m }) #[]
  save `SmallTwo #[ax `P prop, ax `Q prop, ax `p (mkConst `P), thm `twice `P `p, n `P] #[]
  save `SmallBoth #[thm `twice `P `p, thm `bad `Q `p, thm `overBad `Q `bad,
    thm `last `P `twice] #[`SmallTwo]
  save `SmallClash #[n `Q] #[`SmallTwo]
  save `SmallClashLate #[ax `R prop, ax `S prop, n `Q, ax `T prop] #[`SmallTwo]
  save `SmallUnsafe #[ax `trick (mkConst `P) true, thm `user `P `trick] #[`SmallTwo]
  save `SmallCycle #[] #[`SmallCycle]
  let env ← importModules #[{ module := `Init.Prelude }] {}
  let block := #[``True, ``True.intro, ``True.rec].filterMap env.find?
  let ctor (name induct : Name) : ConstantInfo := .ctorInfo {
    name, levelParams := [], type := mkConst `P, induct, cidx := 0, numParams := 0,
    numFields := 0, isUnsafe := false }
  let recursor (name : Name) (all : List Name) : ConstantInfo := .recInfo {
    name, levelParams := [], type := mkConst `P, all, numParams := 0, numIndices := 0,
    numMotives := 0, numMinors := 0, rules := [], k := false, isUnsafe := false }
  let lost : ConstantInfo := .inductInfo {
    name := `lost, levelParams := [], type := prop, numParams := 0, numIndices := 0,
    all := [``True], ctors := [], numNested := 0, isRec := false, isUnsafe := false,
    isReflexive := false }
  save `SmallStray (block ++ #[ax `P prop, thm `useStray `P `strayCtor, ctor `strayCtor ``True,
    recursor `strayRec [``True], recursor `noBlock [], ctor `noType `Missing,
    thm `right ``True ``True.intro, lost]) #[]
  let falses := #[``False, ``False.rec].filterMap env.find?
  save `SmallMid (falses ++ block[:1] ++ #[lost] ++ block[1:] ++ #[ax `A prop, ax `B prop,
    thm `wrong ``False ``True.intro, thm `right ``True ``True.intro]) #[]
  let p := mkConst `P
  let w := mkConst `W
  let warnType : ConstantInfo := .inductInfo {
    name := `W, levelParams := [], type := prop, numParams := 0, numIndices := 0,
    all := [`W], ctors := [`W.mk], numNested := 0, isRec := true, isUnsafe := false,
    isReflexive := false }
  let decls : List Declaration := [
    .axiomDecl { name := `P, levelParams := [], type := prop, isUnsafe := false },
    .inductDecl [] 0 [{ name := `W, type := prop, ctors := [
      { name := `W.mk, type := .forallE `h p w .default }] }] false]
  let mut added := env.toKernelEnv
  for d in decls do
    let .ok e := added.addDeclCore 0 0 d none | throw (IO.userError "SmallWarn")
    added := e
  save `SmallWarn (#[ax `P prop, ax `p p, warnType] ++ #[`W.mk, `W.rec].filterMap added.find? ++
    #[.thmInfo { name := `useW, levelParams := [], type := w,
                 value := mkApp (mkConst `W.mk) (mkConst `p) }, thm `last `P `p]) #[]

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "usage: DIR")
  save dir `Large #[defn `deep ``Nat (deep 20000),
    defn `long ``String (mkStrLit ("".pushn 'a' 70000))]
  let n (k : Nat) := defn `n ``Nat (mkRawNatLit k)
  save dir `Two #[thm `twice ``True ``True.intro, n 2]
  save dir `Both #[thm `twice ``True ``True.intro, thm `bad ``False ``True.intro,
    thm `overBad ``False `bad, thm `last ``True `twice] #[{ module := `Two }]
  save dir `Clash #[n 1] #[{ module := `Two }]
  save dir `UsesUnsafe usesUnsafe
  small dir
