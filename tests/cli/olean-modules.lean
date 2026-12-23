/- Module files that Lean's own commands do not write easily, for tests/cli/test_olean.py
(`lean --run tests/cli/olean-modules.lean DIR`): each imports Init.Prelude and is saved
with Lean's saveModuleData as DIR/NAME.olean.
- Large: `deep : Nat`, Nat.succ applied 20,000 times, and `long : String`, a literal of
  70,000 characters.
- UsesUnsafe: an unsafe axiom, and a theorem marked safe whose proof is that axiom.
- Modules in three parts (public, server, private), whose private part is right: Claim := True and
  claim_holds : Claim. Honest: the other parts as Lean writes them. PublicOther: both say Claim := False.
  ServerOther: the server part alone does. PublicMore: both have an axiom more, `other : False`.
  PublicSafe: an unsafe `bad : False`, a safe axiom in both. OtherImports: the public part imports nothing. -/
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

def save (dir : System.FilePath) (name : Name) (constants : Array ConstantInfo) : IO Unit :=
  saveModuleData (dir / s!"{name}.olean") name
    { isModule := false, imports := #[{ module := `Init.Prelude }],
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

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "usage: DIR")
  save dir `Large #[defn `deep ``Nat (deep 20000),
    defn `long ``String (mkStrLit ("".pushn 'a' 70000))]
  save dir `UsesUnsafe usesUnsafe
  for (name, datas) in parted do
    let files := ["olean", "olean.server", "olean.private"].map fun e => System.FilePath.mk dir / s!"{name}.{e}"
    saveModuleDataParts name (files.zip datas).toArray
