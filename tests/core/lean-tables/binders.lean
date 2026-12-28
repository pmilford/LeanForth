import Lean
/-! As statements.lean, with the wrong number in the binders, behind another literal of the proof, or as one of four
fields: the entry of a number that straddles the end of what is left. -/
set_option Elab.async false
open Lean Meta
structure W (n : Nat) where
  x : Nat
def Q (n : Nat) (_ : W n) : Prop := n = n
inductive V | v (a b c d : Nat)
/-- Statement: for w : W (a+b), Q (c+d) w -> l = r; proof: rfl at l. -/
def add (x y : Nat) : Expr := mkApp2 (mkConst ``Nat.add) (mkRawNatLit x) (mkRawNatLit y)
def give (n : Name) (t v : Expr) : MetaM Unit := do
  let dl := Declaration.thmDecl { name := n, levelParams := [], type := t, value := v }
  let ok := match (← getEnv).addDeclCore 0 10000 dl none with | .ok _ => "accepted" | .error _ => "rejected"
  IO.println s!"M {n} {ok}"
  match (← getEnv).addDeclCore 0 10000 dl none (doCheck := false) with
  | .ok e => setEnv e
  | .error _ => throwError "not added"

def test (n : Name) (a b c d : Nat) (α l r : Expr) : MetaM Unit := do
  withLocalDeclD `w (mkApp (mkConst ``W) (add a b)) fun w =>
    withLocalDeclD `q (mkApp2 (mkConst ``Q) (add c d) w) fun h => do
      let t ← mkForallFVars #[w, h] (mkApp3 (mkConst ``Eq [.one]) α l r)
      let v ← mkLambdaFVars #[w, h] (mkApp2 (mkConst ``Eq.refl [.one]) α l)
      give n t v
def V4 (a b c d : Expr) : Expr := mkApp4 (mkConst ``V.v) a b c d
/-- Statement: for w : W (a+b), Q (c+d) w -> 3 = 3; proof with binders W (a'+b'), Q (c'+d') of another number. -/
def testB (n : Name) (a b c d a' b' c' d' : Nat) : MetaM Unit := do
  let N := mkConst ``Nat
  let r := mkRawNatLit 3
  let t ← withLocalDeclD `w (mkApp (mkConst ``W) (add a b)) fun w => withLocalDeclD `q (mkApp2 (mkConst ``Q) (add c d) w) fun h =>
    mkForallFVars #[w, h] (mkApp3 (mkConst ``Eq [.one]) N r r)
  let v ← withLocalDeclD `w (mkApp (mkConst ``W) (add a' b')) fun w => withLocalDeclD `q (mkApp2 (mkConst ``Q) (add c' d') w) fun h =>
    mkLambdaFVars #[w, h] (mkApp2 (mkConst ``Eq.refl [.one]) N r)
  give n t v
/-- As test, but the proof first computes 7 (one limb) in the first binder's type. -/
def testC (n : Name) (a b c d : Nat) (α l r : Expr) : MetaM Unit := do
  let N := mkConst ``Nat
  let Wa := mkApp (mkConst ``W) (add a b)
  let first := mkApp (.lam `u (.forallE `x (mkApp (mkConst ``W) (add 3 4)) N .default) Wa .default)
    (.lam `x (mkApp (mkConst ``W) (add 1 6)) (mkRawNatLit 3) .default)
  let t ← withLocalDeclD `w Wa fun w => withLocalDeclD `q (mkApp2 (mkConst ``Q) (add c d) w) fun h =>
    mkForallFVars #[w, h] (mkApp3 (mkConst ``Eq [.one]) α l r)
  let v ← withLocalDeclD `w first fun w => withLocalDeclD `q (mkApp2 (mkConst ``Q) (add c d) w) fun h =>
    mkLambdaFVars #[w, h] (mkApp2 (mkConst ``Eq.refl [.one]) α l)
  give n t v
run_meta do
  let N := mkConst ``Nat
  let T := 18446744073709551616
  test `s0 2 5 3 4 N (add 4 5) (add 3 4)                       -- 9 lies where 7 was
  test `s1 2 5 3 4 N (add 3 4) (add 4 5)                       -- 7 given back, then 9 there
  test `s2 (T+2) 5 (T+3) 4 N (add (2*T+3) 4) (add (T+3) 4)     -- same low limb
  test `s3 (T+2) 5 (T+3) 4 N (add (T+4) 5) (add (T+3) 4)       -- same high limb
  test `s4 (T+2) 5 (T+3) 4 (mkConst ``V)                       -- the entry straddles the end of the slab
    (V4 (add 3 4) (add (T+3) 4) (add 1 1) (add (T+3) 4)) (V4 (add 1 6) (add (T+1) 6) (add 2 0) (add (2*T+3) 4))
  test `s5 (T+2) 5 (T+3) 4 (mkConst ``V)
    (V4 (add 3 4) (add (T+3) 4) (add 1 1) (add (T+3) 4)) (V4 (add 1 6) (add (T+1) 6) (add 2 0) (add (T+1) 6))
  testB `b0 2 5 3 4 4 5 5 4
  testB `b1 (T+2) 5 (T+3) 4 (2*T+2) 5 (2*T+3) 4
  testB `b2 (T+2) 5 (T+3) 4 (T+4) 5 (T+5) 4
  testB `b3 2 5 3 4 1 6 6 1
  testC `c0 (T+2) 5 (T+3) 4 (mkConst ``V)
    (V4 (add 3 4) (add (T+3) 4) (add 30 40) (add (T+3) 4)) (V4 (add 1 6) (add (T+1) 6) (add 20 50) (add (70*T+3) 4))
  testC `c1 (T+2) 5 (T+3) 4 (mkConst ``V)
    (V4 (add 3 4) (add (T+3) 4) (add 30 40) (add (T+3) 4)) (V4 (add 1 6) (add (T+1) 6) (add 20 50) (add (T+1) 6))
