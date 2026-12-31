import Lean
open Lean
run_cmd do
  let mut t : Expr := mkConst ``Nat.zero
  for _ in [0:30000] do t := mkApp (mkConst ``Nat.succ) t
  let u := mkLevelSucc levelZero
  Lean.Elab.Command.liftCoreM <| addDecl <| .thmDecl { name := `deep, levelParams := [], type := mkApp3 (mkConst ``Eq [u]) (mkConst ``Nat) t t, value := mkApp2 (mkConst ``Eq.refl [u]) (mkConst ``Nat) t }
theorem beside : 1 = 1 := rfl
