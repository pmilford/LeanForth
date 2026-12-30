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
- SmallSecond, SmallWrong, SmallBack, SmallSelf, over SmallTwo: another proof of its theorem `twice`, by an axiom
  of its own; a wrong one; one by a theorem that uses `twice`; `twice` itself. SmallTwins has two theorems with a
  right proof and `t3` with a wrong one, and over it SmallRound proves t1 by t2 and t2 by t1, SmallRight t2 by its
  own t1 and t3 rightly, SmallOnBad t1 by a theorem that is refused, and t2 rightly.
  SmallAgain has that wrong t3 word for word, t1 by an axiom of its own and t2 by t3.
  SmallChain, over SmallTwo, has h1 by twice and h2 by h1; over it SmallLoop, SmallLong and SmallThrough have
  those two word for word: SmallLoop proves twice by h1, SmallLong by a new theorem over another over h2 (each a
  circle), SmallThrough by an axiom, and `after` by h2. SmallRing proves twice by h1, h1 by h2, h2 by twice.
- UsesUnsafe: an unsafe axiom, and a theorem marked safe whose proof is that axiom.
- Modules in three parts (public, server, private), whose private part is right: Claim := True and
  claim_holds : Claim. Honest: the other parts as Lean writes them. PublicOther: both say Claim := False.
  ServerOther: the server part alone does. PublicMore: both have an axiom more, `other : False`.
  PublicSafe: an unsafe `bad : False`, a safe axiom in both. OtherImports: the public part imports nothing.
- ThroughB3: axioms A, B : Prop and b : B; an inductive T with T.mk : A → T, its recursor's
  field k altered; theorems over T that rest on A through T alone, and on A, B and b. -/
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

def throughB3 (env : Environment) : Except Kernel.Exception (Array ConstantInfo) := do
  let ax name type := Declaration.axiomDecl { name, levelParams := [], type, isUnsafe := false }
  let thm name type value := Declaration.thmDecl { name, levelParams := [], type, value }
  let (a, b, t, prop) := (mkConst `A, mkConst `B, mkConst `T, mkSort 0)
  let mk : Constructor := { name := `T.mk, type := .forallE `a a t .default }
  let decls := [ax `A prop, ax `B prop, ax `b b,
    .inductDecl [] 0 [{ name := `T, type := mkSort 1, ctors := [mk] }] false,
    thm `viaT (.forallE `p prop (.forallE `x t (.forallE `h (.bvar 1) (.bvar 2) .default) .default) .default)
      (.lam `p prop (.lam `x t (.lam `h (.bvar 1) (.bvar 0) .default) .default) .default),
    thm `viaTandB (.forallE `x t b .default) (.lam `x t (mkConst `b) .default)]
  let env ← decls.foldlM (fun env d => env.addDeclCore 0 0 d none) env
  return #[`A, `B, `b, `T, `T.mk, `T.rec, `viaT, `viaTandB].filterMap fun n => env.find? n |>.map fun
    | .recInfo v => .recInfo { v with k := !v.k }
    | c => c

def thm (name type value : Name) : ConstantInfo :=
  .thmInfo { name, levelParams := [], type := mkConst type, value := mkConst value }

def save (dir : System.FilePath) (name : Name) (constants : Array ConstantInfo)
    (imports : Array Import := #[]) (base : Array Import := #[{ module := `Init.Prelude }]) :
    IO Unit :=
  saveModuleData (dir / s!"{name}.olean") name
    { isModule := false, imports := base ++ imports,
      constNames := constants.map (·.name), constants, extraConstNames := #[], entries := #[] }

def prelude : Array Import := #[{ module := `Init.Prelude }]

def part (constants : Array ConstantInfo) (imports := prelude) : ModuleData :=
  { isModule := true, imports, constNames := constants.map (·.name), constants, extraConstNames := #[],
    entries := #[] }

def claim (value : Name) : ConstantInfo :=
  .defnInfo { name := `Claim, levelParams := [], type := .sort .zero, value := mkConst value, hints := .abbrev,
              safety := .safe }
def holds : TheoremVal :=
  { name := `claim_holds, levelParams := [], type := mkConst `Claim, value := mkConst ``True.intro }
def falsity (name : Name) : ConstantVal := { name, levelParams := [], type := mkConst ``False }
def bad : ConstantInfo :=
  .defnInfo { falsity `bad with value := mkConst `bad, hints := .opaque, safety := .unsafe }

def parted : List (Name × List ModuleData) :=
  let shown := #[claim ``True, .axiomInfo { holds with isUnsafe := false }]
  let other := #[claim ``False, .axiomInfo { holds with isUnsafe := false }]
  let real := #[claim ``True, .thmInfo holds]
  let more := shown.push (.axiomInfo { falsity `other with isUnsafe := false })
  let safe := #[.axiomInfo { falsity `bad with isUnsafe := false }]
  [(`Honest, [part shown, part shown, part real]),
   (`PublicOther, [part other, part other, part real]),
   (`ServerOther, [part shown, part other, part real]),
   (`PublicMore, [part more, part more, part real]),
   (`PublicSafe, [part safe, part safe, part #[bad]]),
   (`OtherImports, [part shown (imports := #[]), part shown, part real])]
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
  let two := #[`SmallTwo]
  save `SmallSecond #[ax `p2 (mkConst `P), thm `twice `P `p2, thm `after `P `twice] two
  save `SmallWrong #[ax `q (mkConst `Q), thm `twice `P `q, thm `after `P `twice] two
  save `SmallBack #[thm `twice `P `helper, thm `helper `P `more, thm `more `P `twice] two
  save `SmallSelf #[thm `twice `P `twice] two
  save `SmallTwins #[ax `P prop, ax `Q prop, ax `p (mkConst `P), ax `q (mkConst `Q), thm `t1 `P `p, thm `t2 `P `p,
    thm `t3 `P `q] #[]
  let twins := #[`SmallTwins]
  save `SmallRound #[thm `t1 `P `t2, thm `t2 `P `t1] twins
  save `SmallRight #[ax `p2 (mkConst `P), thm `t2 `P `t1, thm `t1 `P `p2, thm `t3 `P `p] twins
  save `SmallAgain #[thm `t3 `P `q, ax `p2 (mkConst `P), thm `t1 `P `p2, thm `t2 `P `t3] twins
  save `SmallOnBad #[ax `p2 (mkConst `P), thm `bad `P `q, thm `t1 `P `bad, thm `t2 `P `p2] twins
  let chain := #[thm `h1 `P `twice, thm `h2 `P `h1]
  save `SmallChain chain two
  save `SmallRing #[thm `twice `P `h1, thm `h1 `P `h2, thm `h2 `P `twice] #[`SmallChain]
  save `SmallLoop (#[thm `twice `P `h1] ++ chain) #[`SmallChain]
  save `SmallLong (#[thm `twice `P `new1, thm `new1 `P `new2, thm `new2 `P `h2] ++ chain) #[`SmallChain]
  save `SmallThrough (#[ax `p2 (mkConst `P), thm `after `P `h2, thm `twice `P `p2] ++ chain) #[`SmallChain]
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
  for (name, datas) in parted do
    let files := ["olean", "olean.server", "olean.private"].map fun e => System.FilePath.mk dir / s!"{name}.{e}"
    saveModuleDataParts name (files.zip datas).toArray
  initSearchPath (← getBuildDir)
  match throughB3 (← importModules #[{ module := `Init.Prelude }] {}) with
  | .ok constants => save dir `ThroughB3 constants
  | .error e => throw (IO.userError (← (e.toMessageData {}).toString))
  small dir
