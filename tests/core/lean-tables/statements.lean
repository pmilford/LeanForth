import Lean
/-! A statement computes a number, its proof computes it again and then another one: the places of literals are used
again between the two when the statement's scratch is given back. -/
set_option Elab.async false
open Lean Meta
structure W (n : Nat) where
  x : Nat
def Q (n : Nat) (_ : W n) : Prop := n = n
def B : Nat := 18446744073709551616
/-- The type phase computes a number, the value phase computes it again and then another one. -/
def ty (a b c d a' b' : Expr) : MetaM Expr := do
  let add x y := mkApp2 (mkConst ``Nat.add) x y
  withLocalDeclD `w (mkApp (mkConst ``W) (add a b)) fun w => do
    let q := mkApp2 (mkConst ``Q) (add c d) w
    withLocalDeclD `q q fun h => do
      mkForallFVars #[w, h] (mkApp3 (mkConst ``Eq [.one]) (mkConst ``Nat) (add c d) (add a' b'))
run_meta do
  let mut k := 0
  let l (n : Nat) := mkRawNatLit n
  let T := 18446744073709551616
  for (a, b, c, d, a', b') in [(2,5,3,4,4,5), (2,5,3,4,1,6), (2,5,3,4,40,60), (T+2,5,T+3,4,T+4,5), (T+2,5,T+3,4,T+1,6), (T+2,5,T+3,4,2*T+3,4), (2,5,3,4,T+3,4), (T+2,5,T+3,4,3,4), (2,5,3,4,T-1,8), (T-1,8,T,7,3,4), (T*T+2,5,T*T+3,4,T*T+T+3,4), (T*T+2,5,T*T+3,4,T*T+4,3)] do
    let t ← ty (l a) (l b) (l c) (l d) (l a') (l b')
    let add x y := mkApp2 (mkConst ``Nat.add) x y
    let v ← withLocalDeclD `w (mkApp (mkConst ``W) (add (l a) (l b))) fun w =>
      withLocalDeclD `q (mkApp2 (mkConst ``Q) (add (l c) (l d)) w) fun h =>
        mkLambdaFVars #[w, h] (mkApp2 (mkConst ``Eq.refl [.one]) (mkConst ``Nat) (add (l c) (l d)))
    let n := Name.mkSimple s!"m{k}"; k := k + 1
    let dl := Declaration.thmDecl { name := n, levelParams := [], type := t, value := v }
    let ok := match (← getEnv).addDeclCore 0 10000 dl none with | .ok _ => "accepted" | .error _ => "rejected"
    IO.println s!"M {n} {ok} {a} {b} {c} {d} {a'} {b'}"
    match (← getEnv).addDeclCore 0 10000 dl none (doCheck := false) with
    | .ok e => setEnv e
    | .error _ => throwError "not added"
