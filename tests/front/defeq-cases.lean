import Lean
open Lean Meta

def pl (l : Level) : String := match l.toNat with
  | some n => toString n
  | none => "?l"

partial def sx : Expr → MetaM String
  | .bvar i => return s!"#{i}"
  | .const n us => return n.toString ++ ".{" ++ String.intercalate "," (us.map pl) ++ "}"
  | .fvar id => return (← id.getUserName).toString
  | .mvar id => return "?" ++ (← id.getDecl).userName.toString
  | .app f a => return s!"(app {← sx f} {← sx a})"
  | .lam _ t b _ => return s!"(lam {← sx t} {← sx b})"
  | .forallE _ t b _ => return s!"(pi {← sx t} {← sx b})"
  | .letE _ t v b _ => return s!"(let {← sx t} {← sx v} {← sx b})"
  | .proj _ i e => return s!"(proj {i} {← sx e})"
  | .sort l => return "Sort " ++ pl l
  | .lit (.natVal n) => return toString n
  | .mdata _ e => return s!"<md>{← sx e}"
  | e => return s!"?? {e}"

def answer (t s : Expr) (go : MetaM Bool) : MetaM Unit := do
  let saved ← saveState
  try
    if ← go then
      IO.println s!"true {← sx (← instantiateMVars t)} {← sx (← instantiateMVars s)}"
    else
      IO.println "false"
  catch ex =>
    match ex with
    | .internal id _ => IO.println (if id == isDefEqStuckExceptionId then "stuck" else "error")
    | _ => IO.println "error"
  saved.restore

def eqCase (t s : Expr) : MetaM Unit := answer t s (isDefEq t s)

def stuckCase (t s : Expr) : MetaM Unit :=
  answer t s (withConfig (fun c => { c with isDefEqStuckEx := true }) (isDefEq t s))

def dstuckCase (t s : Expr) : MetaM Unit :=
  answer t s (withNewMCtxDepth (withConfig (fun c => { c with isDefEqStuckEx := true })
    (isDefEq t s)))

def guardCase (t s : Expr) : MetaM Unit :=
  answer t s (withConfig (fun c => { c with isDefEqStuckEx := true }) (isDefEqGuarded t s))

def metaCase (t s : Expr) : MetaM Unit :=
  answer t s (withConfig (fun c => { c with foApprox := false, ctxApprox := false }) (isDefEq t s))

def deepCase (t s : Expr) : MetaM Unit := answer t s (withNewMCtxDepth (isDefEq t s))

def redCase (t s : Expr) : MetaM Unit := answer t s (withReducible (isDefEq t s))

def instCase (t s : Expr) : MetaM Unit :=
  answer t s (withTransparency .instances (isDefEq t s))

def implCase (t s : Expr) : MetaM Unit :=
  answer t s (withTransparency .implicit (isDefEq t s))

def kabsCase (e p : Expr) : MetaM Unit := do
  let saved ← saveState
  try
    let r ← withReducible (kabstract e p)
    let shown ← sx r
    IO.println (if r.hasLooseBVars then s!"true {shown}" else "false")
  catch _ => IO.println "error"
  saved.restore

def nat : Expr := mkConst ``Nat

run_meta do
  withLocalDeclD `m nat fun m => do
  withLocalDeclD `z nat fun z => do
  withLocalDeclD `s nat fun s => do
  withLocalDeclD `k nat fun k => do
  withLocalDeclD `x nat fun x => do
  withLocalDeclD `a nat fun a => do
  withLocalDeclD `b nat fun b => do
  withLocalDeclD `p (mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) nat nat) fun p => do
  let sfun := mkLambda `y .default nat (mkApp s (mkBVar 0))
  withLetDecl `g nat sfun fun g => do
  let n ← mkFreshExprMVar nat (userName := `n)
  let h ← mkFreshExprMVar nat (userName := `h)
  let f ← mkFreshExprMVar nat (userName := `f)
  let q ← mkFreshExprMVar nat (userName := `q)
  f.mvarId!.assign sfun
  let nat2 := mkForall `y .default nat nat
  let r ← mkFreshExprMVar nat (userName := `r)
  let t ← mkFreshExprMVar nat2 (userName := `t)
  let y ← mkFreshExprMVar (mkForall `y .default nat nat2) (userName := `y)
  let eqab := mkApp3 (mkConst ``Eq [Level.one]) nat a b
  withLocalDeclD `j nat fun j => do
  withLocalDeclD `e eqab fun e => do
  withLocalDeclD `c eqab fun c => do
  withLocalDeclD `u nat2 fun u => do
  withLocalDeclD `v (mkConst ``PUnit [Level.one]) fun v => do
  withLocalDeclD `w (mkConst ``PUnit [Level.one]) fun w => do
  withLocalDeclD `i (mkForall `y .default eqab nat) fun i => do
  let o ← mkFreshExprMVar nat (kind := .syntheticOpaque) (userName := `o)
  withLocalDeclD `d (mkForall `y .default nat (mkConst ``PUnit [Level.one])) fun d => do
  let lu ← mkFreshLevelMVar
  let l ← mkFreshExprMVar (mkConst ``String.Pos.Raw) (userName := `l)
  let hnat := mkApp3 (mkConst ``HAdd [Level.zero, Level.zero, Level.zero]) nat nat nat
  withLocalDeclD `H hnat fun ih => do
  let im ← mkFreshExprMVar hnat (userName := `I)
  let _ := (m, z, k, x, p, g, n, h, q, r, t, y, j, e, c, u, v, w, i, o, d, lu, l, ih, im)
  eqCase k k
  eqCase k x
  eqCase (mkConst `Nat []) (mkConst `Nat [])
  eqCase (mkConst `Nat.zero []) (mkConst `Nat.succ [])
  eqCase (mkSort Level.zero) (mkSort Level.zero)
  eqCase (mkSort Level.zero) (mkSort Level.one)
  eqCase (mkRawNatLit 2) (mkRawNatLit 2)
  eqCase (mkRawNatLit 2) (mkRawNatLit 3)
  eqCase (mkConst `PUnit [Level.one]) (mkConst `PUnit [(mkLevelSucc Level.one)])
  eqCase (mkLambda `y .default (mkConst `Nat []) (mkBVar 0)) (mkLambda `y .default (mkConst `Nat []) (mkBVar 0))
  eqCase (mkLambda `y .default (mkConst `Nat []) (mkBVar 0)) (mkLambda `y .default (mkSort Level.zero) (mkBVar 0))
  eqCase (mkForall `y .default (mkConst `Nat []) (mkConst `Nat [])) (mkForall `y .default (mkConst `Nat []) (mkConst `Nat []))
  eqCase (mkForall `y .default (mkConst `Nat []) (mkConst `Nat [])) (mkForall `y .default (mkConst `Nat []) (mkSort Level.zero))
  eqCase (mkLambda `y .default (mkConst `Nat []) (mkApp (mkConst `Nat.succ []) (mkBVar 0))) (mkLambda `y .default (mkConst `Nat []) (mkApp (mkConst `Nat.succ []) n))
  eqCase (mkLambda `y .default (mkConst `Nat []) n) (mkLambda `y .default (mkConst `Nat []) k)
  eqCase (mkLambda `y .default (mkConst `Nat []) n) (mkLambda `y .default (mkConst `Nat []) (mkBVar 0))
  eqCase (mkLet `y (mkConst `Nat []) k x) x
  eqCase (mkLet `y (mkConst `Nat []) k (mkBVar 0)) k
  eqCase g (mkLambda `y .default (mkConst `Nat []) (mkApp s (mkBVar 0)))
  eqCase (mkLambda `y .default (mkConst `Nat []) (mkApp u (mkBVar 0))) u
  eqCase u (mkLambda `y .default (mkConst `Nat []) (mkApp u (mkBVar 0)))
  eqCase (mkLambda `y .default (mkConst `Nat []) (mkApp (mkConst `Nat.succ []) (mkBVar 0))) (mkConst `Nat.succ [])
  eqCase (mkLambda `y .default (mkConst `Nat []) (mkApp t (mkBVar 0))) u
  eqCase (mkLambda `y .default (mkConst `Nat []) (mkApp t (mkBVar 0))) (mkConst `Nat.succ [])
  eqCase (mkLambda `y .default (mkConst `Nat []) (mkApp t (mkBVar 0))) (mkLambda `y .default (mkConst `Nat []) (mkApp u (mkBVar 0)))
  eqCase e c
  eqCase e (mkApp (mkApp (mkConst `Eq.refl [Level.one]) (mkConst `Nat [])) a)
  eqCase n k
  eqCase k n
  eqCase n (mkApp (mkConst `Nat.succ []) k)
  eqCase n j
  eqCase r k
  eqCase r j
  eqCase n (mkApp (mkConst `Nat.succ []) n)
  eqCase n (mkConst `Nat [])
  eqCase t (mkConst `Nat.succ [])
  eqCase t u
  eqCase n h
  eqCase o k
  eqCase n o
  eqCase (mkApp t j) (mkApp (mkConst `Nat.succ []) j)
  eqCase (mkApp t j) (mkApp (mkConst `Nat.succ []) k)
  eqCase (mkApp t j) (mkApp u j)
  eqCase (mkApp t k) (mkApp (mkConst `Nat.succ []) k)
  metaCase (mkApp t k) (mkApp (mkConst `Nat.succ []) k)
  eqCase (mkApp (mkApp y k) k) (mkApp (mkApp (mkConst `Nat.add []) k) k)
  eqCase (mkApp (mkApp y j) j) (mkApp (mkApp (mkConst `Nat.add []) j) j)
  eqCase (mkApp (mkApp y j) k) (mkApp (mkApp (mkConst `Nat.add []) k) j)
  eqCase (mkApp t k) (mkApp t k)
  eqCase (mkApp t k) (mkApp t x)
  eqCase (mkApp t (mkRawNatLit 2)) (mkApp (mkConst `Nat.succ []) k)
  eqCase (mkApp t k) n
  eqCase n r
  eqCase r n
  eqCase n (mkRawNatLit 2)
  eqCase (mkApp u k) (mkApp u x)
  eqCase (mkApp u k) (mkApp u n)
  eqCase (mkApp u n) (mkApp (mkConst `Nat.succ []) k)
  eqCase (mkApp (mkApp (mkApp (mkApp (mkConst `Prod.mk [Level.zero, Level.zero]) (mkConst `Nat [])) (mkConst `Nat [])) a) b) (mkApp (mkApp (mkApp (mkApp (mkConst `Prod.mk [Level.zero, Level.zero]) (mkConst `Nat [])) (mkConst `Nat [])) a) n)
  eqCase (mkApp (mkApp (mkApp (mkApp (mkConst `Prod.mk [Level.zero, Level.zero]) (mkConst `Nat [])) (mkConst `Nat [])) a) b) (mkApp (mkApp (mkApp (mkApp (mkConst `Prod.mk [Level.zero, Level.zero]) (mkConst `Nat [])) (mkConst `Nat [])) b) a)
  eqCase p (mkApp (mkApp (mkApp (mkApp (mkConst `Prod.mk [Level.zero, Level.zero]) (mkConst `Nat [])) (mkConst `Nat [])) (mkProj `Prod 0 p)) (mkProj `Prod 1 p))
  eqCase (mkApp (mkApp (mkApp (mkApp (mkConst `Prod.mk [Level.zero, Level.zero]) (mkConst `Nat [])) (mkConst `Nat [])) a) b) p
  eqCase (mkProj `Prod 0 p) a
  eqCase (mkProj `Prod 0 p) (mkProj `Prod 0 (mkApp (mkApp (mkConst `id [Level.one]) (mkApp (mkApp (mkConst `Prod [Level.zero, Level.zero]) (mkConst `Nat [])) (mkConst `Nat []))) p))
  eqCase (mkProj `Prod 0 (mkApp (mkApp (mkConst `id [Level.one]) (mkApp (mkApp (mkConst `Prod [Level.zero, Level.zero]) (mkConst `Nat [])) (mkConst `Nat []))) (mkApp (mkApp (mkApp (mkApp (mkConst `Prod.mk [Level.zero, Level.zero]) (mkConst `Nat [])) (mkConst `Nat [])) a) b))) (mkProj `Prod 0 (mkApp (mkApp (mkConst `id [Level.one]) (mkApp (mkApp (mkConst `Prod [Level.zero, Level.zero]) (mkConst `Nat [])) (mkConst `Nat []))) (mkApp (mkApp (mkApp (mkApp (mkConst `Prod.mk [Level.zero, Level.zero]) (mkConst `Nat [])) (mkConst `Nat [])) a) k)))
  eqCase (mkProj `Prod 0 (mkApp (mkApp (mkConst `id [Level.one]) (mkApp (mkApp (mkConst `Prod [Level.zero, Level.zero]) (mkConst `Nat [])) (mkConst `Nat []))) (mkApp (mkApp (mkApp (mkApp (mkConst `Prod.mk [Level.zero, Level.zero]) (mkConst `Nat [])) (mkConst `Nat [])) a) b))) (mkProj `Prod 0 (mkApp (mkApp (mkConst `id [Level.one]) (mkApp (mkApp (mkConst `Prod [Level.zero, Level.zero]) (mkConst `Nat [])) (mkConst `Nat []))) (mkApp (mkApp (mkApp (mkApp (mkConst `Prod.mk [Level.zero, Level.zero]) (mkConst `Nat [])) (mkConst `Nat [])) k) b)))
  eqCase (mkProj `Prod 0 (mkApp (mkApp (mkConst `id [Level.one]) (mkApp (mkApp (mkConst `Prod [Level.zero, Level.zero]) (mkConst `Nat [])) (mkConst `Nat []))) (mkApp (mkApp (mkApp (mkApp (mkConst `Prod.mk [Level.zero, Level.zero]) (mkConst `Nat [])) (mkConst `Nat [])) a) n))) (mkProj `Prod 0 (mkApp (mkApp (mkConst `id [Level.one]) (mkApp (mkApp (mkConst `Prod [Level.zero, Level.zero]) (mkConst `Nat [])) (mkConst `Nat []))) (mkApp (mkApp (mkApp (mkApp (mkConst `Prod.mk [Level.zero, Level.zero]) (mkConst `Nat [])) (mkConst `Nat [])) a) b)))
  eqCase (mkProj `Prod 0 (mkApp (mkApp (mkConst `id [Level.one]) (mkApp (mkApp (mkConst `Prod [Level.zero, Level.zero]) (mkConst `Nat [])) (mkConst `Nat []))) (mkApp (mkApp (mkApp (mkApp (mkConst `Prod.mk [Level.zero, Level.zero]) (mkConst `Nat [])) (mkConst `Nat [])) a) n))) (mkProj `Prod 0 (mkApp (mkApp (mkConst `id [Level.one]) (mkApp (mkApp (mkConst `Prod [Level.zero, Level.zero]) (mkConst `Nat [])) (mkConst `Nat []))) (mkApp (mkApp (mkApp (mkApp (mkConst `Prod.mk [Level.zero, Level.zero]) (mkConst `Nat [])) (mkConst `Nat [])) b) b)))
  eqCase (mkProj `Prod 0 p) (mkProj `Prod 1 p)
  redCase (mkProj `Prod 0 p) (mkProj `Prod 0 (mkApp (mkApp (mkConst `id [Level.one]) (mkApp (mkApp (mkConst `Prod [Level.zero, Level.zero]) (mkConst `Nat [])) (mkConst `Nat []))) p))
  redCase (mkProj `Add 0 (mkConst `instAddNat [])) (mkProj `Add 0 (mkApp (mkApp (mkConst `id [Level.one]) (mkApp (mkConst `Add [Level.zero]) (mkConst `Nat []))) (mkConst `instAddNat [])))
  stuckCase (mkProj `Prod 0 p) (mkProj `Prod 0 (mkApp (mkApp (mkConst `id [Level.one]) (mkApp (mkApp (mkConst `Prod [Level.zero, Level.zero]) (mkConst `Nat [])) (mkConst `Nat []))) p))
  eqCase (mkProj `String.Pos.Raw 0 l) k
  eqCase k (mkProj `String.Pos.Raw 0 l)
  deepCase (mkProj `String.Pos.Raw 0 l) k
  eqCase (mkApp (mkApp (mkApp (mkApp (mkConst `Nat.rec [Level.one]) (mkLambda `y .default (mkConst `Nat []) (mkConst `Nat []))) z) (mkLambda `y .default (mkConst `Nat []) (mkLambda `y .default (mkConst `Nat []) (mkBVar 0)))) (mkConst `Nat.zero [])) z
  eqCase (mkApp (mkLambda `y .default (mkConst `Nat []) (mkApp (mkConst `Nat.succ []) (mkBVar 0))) k) (mkApp (mkConst `Nat.succ []) k)
  eqCase (mkApp (mkApp (mkApp (mkApp (mkConst `Nat.rec [Level.one]) (mkLambda `y .default (mkConst `Nat []) (mkConst `Nat []))) z) (mkLambda `y .default (mkConst `Nat []) (mkLambda `y .default (mkConst `Nat []) (mkBVar 0)))) n) k
  eqCase (mkApp (mkApp (mkApp (mkApp (mkConst `Nat.rec [Level.one]) m) z) s) (mkConst `Nat.zero [])) z
  eqCase n (mkApp (mkApp (mkApp (mkApp (mkConst `Nat.rec [Level.one]) (mkLambda `y .default (mkConst `Nat []) (mkConst `Nat []))) n) (mkLambda `y .default (mkConst `Nat []) (mkLambda `y .default (mkConst `Nat []) (mkBVar 0)))) (mkConst `Nat.zero []))
  eqCase (mkLambda `y .default (mkConst `Nat []) k) k
  eqCase v w
  eqCase v (mkConst `PUnit.unit [Level.one])
  eqCase (mkConst `PUnit.unit [Level.one]) w
  eqCase (mkApp (mkConst `Nat.succ []) h) (mkApp (mkConst `Nat.succ []) (mkApp (mkConst `Nat.succ []) k))
  eqCase (mkApp (mkConst `Nat.succ []) h) (mkApp (mkConst `Nat.succ []) (mkApp (mkConst `Nat.succ []) r))
  eqCase (mkApp (mkConst `Nat.succ []) (mkApp (mkConst `Nat.succ []) h)) (mkApp (mkConst `Nat.succ []) k)
  eqCase (mkApp (mkConst `Nat.succ []) k) (mkApp (mkConst `Nat.succ []) x)
  eqCase (mkApp (mkConst `Nat.succ []) h) (mkRawNatLit 3)
  eqCase (mkApp (mkConst `Nat.succ []) k) (mkRawNatLit 0)
  eqCase (mkRawNatLit 0) (mkConst `Nat.zero [])
  eqCase (mkRawNatLit 1) (mkConst `Nat.zero [])
  eqCase (mkRawNatLit 3) (mkApp (mkConst `Nat.succ []) (mkApp (mkConst `Nat.succ []) (mkApp (mkConst `Nat.succ []) (mkConst `Nat.zero []))))
  eqCase (mkApp (mkConst `Nat.succ []) (mkRawNatLit 7)) (mkRawNatLit 8)
  eqCase (mkApp (mkConst `Nat.succ []) (mkRawNatLit 7)) (mkRawNatLit 9)
  eqCase (mkApp (mkApp (mkConst `Nat.sub []) (mkRawNatLit 5)) (mkRawNatLit 2)) (mkRawNatLit 3)
  eqCase (mkApp (mkApp (mkConst `Nat.beq []) (mkRawNatLit 3)) (mkRawNatLit 3)) (mkConst `Bool.true [])
  redCase (mkApp (mkApp (mkConst `Nat.beq []) (mkRawNatLit 3)) (mkRawNatLit 3)) (mkConst `Bool.true [])
  eqCase (mkApp (mkApp (mkConst `Nat.mul []) (mkRawNatLit 2)) (mkRawNatLit 3)) (mkApp (mkApp (mkConst `Nat.add []) k) (mkRawNatLit 1))
  redCase (mkApp (mkConst `Nat.succ []) (mkApp (mkApp (mkConst `id [Level.one]) (mkConst `Nat [])) (mkRawNatLit 3))) (mkRawNatLit 4)
  eqCase (mkApp (mkConst `Nat.succ []) (mkApp (mkApp (mkConst `id [Level.one]) (mkConst `Nat [])) (mkRawNatLit 3))) (mkRawNatLit 4)
  eqCase (mkApp (mkConst `Nat.succ []) h) (mkApp (mkApp (mkApp (mkApp (mkApp (mkApp (mkConst `HAdd.hAdd [Level.zero, Level.zero, Level.zero]) (mkConst `Nat [])) (mkConst `Nat [])) (mkConst `Nat [])) (mkApp (mkApp (mkConst `instHAdd [Level.zero]) (mkConst `Nat [])) (mkConst `instAddNat []))) (mkApp (mkApp (mkApp (mkConst `OfNat.ofNat [Level.zero]) (mkConst `Nat [])) (mkRawNatLit 0)) (mkApp (mkConst `instOfNatNat []) (mkRawNatLit 0)))) (mkApp (mkApp (mkApp (mkApp (mkApp (mkApp (mkConst `HAdd.hAdd [Level.zero, Level.zero, Level.zero]) (mkConst `Nat [])) (mkConst `Nat [])) (mkConst `Nat [])) (mkApp (mkApp (mkConst `instHAdd [Level.zero]) (mkConst `Nat [])) (mkConst `instAddNat []))) k) (mkApp (mkApp (mkApp (mkConst `OfNat.ofNat [Level.zero]) (mkConst `Nat [])) (mkRawNatLit 1)) (mkApp (mkConst `instOfNatNat []) (mkRawNatLit 1)))))
  eqCase (mkApp (mkApp (mkApp (mkApp (mkApp (mkApp (mkConst `HAdd.hAdd [Level.zero, Level.zero, Level.zero]) (mkConst `Nat [])) (mkConst `Nat [])) (mkConst `Nat [])) (mkApp (mkApp (mkConst `instHAdd [Level.zero]) (mkConst `Nat [])) (mkConst `instAddNat []))) k) (mkApp (mkApp (mkApp (mkConst `OfNat.ofNat [Level.zero]) (mkConst `Nat [])) (mkRawNatLit 0)) (mkApp (mkConst `instOfNatNat []) (mkRawNatLit 0)))) k
  eqCase k (mkApp (mkApp (mkApp (mkApp (mkApp (mkApp (mkConst `HAdd.hAdd [Level.zero, Level.zero, Level.zero]) (mkConst `Nat [])) (mkConst `Nat [])) (mkConst `Nat [])) (mkApp (mkApp (mkConst `instHAdd [Level.zero]) (mkConst `Nat [])) (mkConst `instAddNat []))) k) (mkApp (mkApp (mkApp (mkConst `OfNat.ofNat [Level.zero]) (mkConst `Nat [])) (mkRawNatLit 0)) (mkApp (mkConst `instOfNatNat []) (mkRawNatLit 0))))
  eqCase (mkApp (mkApp (mkApp (mkApp (mkApp (mkApp (mkConst `HAdd.hAdd [Level.zero, Level.zero, Level.zero]) (mkConst `Nat [])) (mkConst `Nat [])) (mkConst `Nat [])) (mkApp (mkApp (mkConst `instHAdd [Level.zero]) (mkConst `Nat [])) (mkConst `instAddNat []))) k) (mkApp (mkApp (mkApp (mkConst `OfNat.ofNat [Level.zero]) (mkConst `Nat [])) (mkRawNatLit 0)) (mkApp (mkConst `instOfNatNat []) (mkRawNatLit 0)))) (mkApp (mkApp (mkApp (mkApp (mkApp (mkApp (mkConst `HAdd.hAdd [Level.zero, Level.zero, Level.zero]) (mkConst `Nat [])) (mkConst `Nat [])) (mkConst `Nat [])) (mkApp (mkApp (mkConst `instHAdd [Level.zero]) (mkConst `Nat [])) (mkConst `instAddNat []))) x) (mkApp (mkApp (mkApp (mkConst `OfNat.ofNat [Level.zero]) (mkConst `Nat [])) (mkRawNatLit 0)) (mkApp (mkConst `instOfNatNat []) (mkRawNatLit 0))))
  eqCase (mkApp (mkApp (mkConst `Nat.add []) k) (mkApp (mkApp (mkApp (mkConst `OfNat.ofNat [Level.zero]) (mkConst `Nat [])) (mkRawNatLit 0)) (mkApp (mkConst `instOfNatNat []) (mkRawNatLit 0)))) k
  eqCase k (mkApp (mkApp (mkConst `Nat.add []) k) (mkApp (mkApp (mkApp (mkConst `OfNat.ofNat [Level.zero]) (mkConst `Nat [])) (mkRawNatLit 0)) (mkApp (mkConst `instOfNatNat []) (mkRawNatLit 0))))
  eqCase (mkApp (mkApp (mkConst `Nat.add []) k) (mkConst `Nat.zero [])) (mkApp (mkApp (mkConst `Nat.add []) x) (mkRawNatLit 0))
  eqCase (mkApp (mkApp (mkApp (mkApp (mkApp (mkApp (mkConst `HAdd.hAdd [Level.zero, Level.zero, Level.zero]) (mkConst `Nat [])) (mkConst `Nat [])) (mkConst `Nat [])) (mkApp (mkApp (mkConst `instHAdd [Level.zero]) (mkConst `Nat [])) (mkConst `instAddNat []))) k) (mkApp (mkApp (mkApp (mkConst `OfNat.ofNat [Level.zero]) (mkConst `Nat [])) (mkRawNatLit 1)) (mkApp (mkConst `instOfNatNat []) (mkRawNatLit 1)))) (mkApp (mkConst `Nat.succ []) k)
  deepCase n k
  deepCase (mkApp u n) (mkApp u k)
  redCase (mkConst `Nat.add []) (mkConst `Nat.mul [])
  eqCase (mkConst `Nat.add []) (mkConst `Nat.mul [])
  redCase (mkApp (mkApp (mkConst `Nat.add []) k) x) (mkApp (mkApp (mkConst `Nat.add []) k) x)
  redCase (mkApp (mkApp (mkConst `Nat.add []) k) x) (mkApp (mkApp (mkConst `Nat.add []) x) k)
  eqCase (mkApp (mkApp (mkConst `Nat.add []) k) x) (mkApp (mkApp (mkConst `Nat.add []) x) k)
  instCase (mkApp u k) (mkApp u x)
  instCase (mkApp (mkApp (mkConst `Nat.add []) k) x) (mkApp (mkApp (mkConst `Nat.add []) k) n)
  implCase (mkApp u n) (mkApp u k)
  redCase t (mkLambda `y .default (mkApp (mkApp (mkConst `id [(mkLevelSucc Level.one)]) (mkSort Level.one)) (mkConst `Nat [])) (mkBVar 0))
  redCase (mkApp (mkApp (mkConst `Eq.refl [Level.one]) (mkConst `Nat.add [])) a) (mkApp (mkApp (mkConst `Eq.refl [Level.one]) (mkConst `Nat.mul [])) a)
  redCase (mkConst `Nat.add []) k
  eqCase n (mkApp (mkApp (mkConst `Nat.add []) n) k)
  eqCase (mkApp (mkConst `outParam [(mkLevelSucc Level.one)]) (mkSort Level.one)) (mkSort Level.one)
  implCase (mkApp (mkConst `outParam [(mkLevelSucc Level.one)]) (mkSort (mkLevelSucc lu))) (mkSort Level.one)
  eqCase (mkApp (mkConst `outParam [Level.one]) (mkConst `Nat [])) (mkConst `Nat [])
  redCase (mkConst `Nat []) (mkApp (mkConst `outParam [Level.one]) (mkConst `Nat []))
  eqCase (mkApp (mkConst `outParam [Level.one]) (mkConst `Nat [])) (mkApp (mkApp (mkConst `id [(mkLevelSucc Level.one)]) (mkSort Level.one)) (mkConst `Nat []))
  eqCase (mkApp (mkApp (mkConst `id [Level.one]) (mkConst `Nat [])) k) k
  eqCase (mkApp (mkApp (mkApp (mkApp (mkApp (mkApp (mkConst `HAdd.hAdd [Level.zero, Level.zero, Level.zero]) (mkConst `Nat [])) (mkConst `Nat [])) (mkConst `Nat [])) (mkApp (mkApp (mkConst `instHAdd [Level.zero]) (mkConst `Nat [])) (mkConst `instAddNat []))) k) x) (mkApp (mkApp (mkApp (mkApp (mkConst `Add.add [Level.zero]) (mkConst `Nat [])) (mkConst `instAddNat [])) k) x)
  eqCase (mkApp (mkApp (mkApp (mkApp (mkConst `Add.add [Level.zero]) (mkConst `Nat [])) (mkConst `instAddNat [])) k) x) (mkApp (mkApp (mkApp (mkApp (mkApp (mkApp (mkConst `HAdd.hAdd [Level.zero, Level.zero, Level.zero]) (mkConst `Nat [])) (mkConst `Nat [])) (mkConst `Nat [])) (mkApp (mkApp (mkConst `instHAdd [Level.zero]) (mkConst `Nat [])) (mkConst `instAddNat []))) k) x)
  eqCase (mkApp (mkApp (mkApp (mkApp (mkApp (mkApp (mkConst `HAdd.hAdd [Level.zero, Level.zero, Level.zero]) (mkConst `Nat [])) (mkConst `Nat [])) (mkConst `Nat [])) (mkApp (mkApp (mkConst `instHAdd [Level.zero]) (mkConst `Nat [])) (mkConst `instAddNat []))) k) x) (mkApp (mkApp (mkConst `Nat.add []) k) x)
  eqCase (mkApp (mkApp (mkApp (mkApp (mkApp (mkApp (mkConst `HAdd.hAdd [Level.zero, Level.zero, Level.zero]) (mkConst `Nat [])) (mkConst `Nat [])) (mkConst `Nat [])) (mkApp (mkApp (mkConst `instHAdd [Level.zero]) (mkConst `Nat [])) (mkConst `instAddNat []))) n) x) (mkApp (mkApp (mkApp (mkApp (mkConst `Add.add [Level.zero]) (mkConst `Nat [])) (mkConst `instAddNat [])) k) x)
  eqCase (mkApp (mkApp (mkApp (mkApp (mkApp (mkApp (mkConst `HAdd.hAdd [Level.zero, Level.zero, Level.zero]) (mkConst `Nat [])) (mkConst `Nat [])) (mkConst `Nat [])) (mkApp (mkApp (mkConst `instHAdd [Level.zero]) (mkConst `Nat [])) (mkConst `instAddNat []))) k) x) (mkApp (mkApp (mkApp (mkApp (mkApp (mkApp (mkConst `HAdd.hAdd [Level.zero, Level.zero, Level.zero]) (mkConst `Nat [])) (mkConst `Nat [])) (mkConst `Nat [])) (mkApp (mkApp (mkConst `instHAdd [Level.zero]) (mkConst `Nat [])) (mkConst `instAddNat []))) x) k)
  eqCase (mkConst `id [Level.one]) (mkConst `id [(mkLevelSucc Level.one)])
  eqCase (mkApp (mkConst `outParam [Level.one]) n) (mkApp (mkApp (mkConst `Nat.add []) k) x)
  eqCase (mkApp (mkConst `outParam [Level.one]) n) (mkConst `Nat [])
  eqCase (mkApp (mkApp (mkConst `id [Level.one]) (mkConst `Nat [])) (mkApp (mkApp (mkConst `Nat.add []) n) x)) (mkApp (mkApp (mkConst `Nat.add []) k) x)
  eqCase (mkApp (mkApp (mkConst `Nat.add []) n) x) (mkApp (mkApp (mkConst `Nat.add []) k) x)
  redCase (mkApp (mkApp (mkApp (mkApp (mkApp (mkApp (mkConst `HAdd.hAdd [Level.zero, Level.zero, Level.zero]) (mkConst `Nat [])) (mkConst `Nat [])) (mkConst `Nat [])) (mkApp (mkApp (mkConst `instHAdd [Level.zero]) (mkConst `Nat [])) (mkConst `instAddNat []))) k) x) (mkApp (mkApp (mkApp (mkApp (mkApp (mkApp (mkConst `HAdd.hAdd [Level.zero, Level.zero, Level.zero]) (mkConst `Nat [])) (mkConst `Nat [])) (mkConst `Nat [])) (mkApp (mkApp (mkApp (mkApp (mkConst `HAdd.mk [Level.zero, Level.zero, Level.zero]) (mkConst `Nat [])) (mkConst `Nat [])) (mkConst `Nat [])) (mkLambda `y .default (mkConst `Nat []) (mkLambda `y .default (mkConst `Nat []) (mkApp (mkApp (mkApp (mkApp (mkConst `Add.add [Level.zero]) (mkConst `Nat [])) (mkConst `instAddNat [])) (mkBVar 1)) (mkBVar 0)))))) k) x)
  instCase (mkApp (mkApp (mkApp (mkApp (mkApp (mkApp (mkConst `HAdd.hAdd [Level.zero, Level.zero, Level.zero]) (mkConst `Nat [])) (mkConst `Nat [])) (mkConst `Nat [])) (mkApp (mkApp (mkConst `instHAdd [Level.zero]) (mkConst `Nat [])) (mkConst `instAddNat []))) k) x) (mkApp (mkApp (mkApp (mkApp (mkConst `Add.add [Level.zero]) (mkConst `Nat [])) (mkConst `instAddNat [])) k) x)
  implCase (mkApp (mkApp (mkApp (mkApp (mkConst `Prod.mk [Level.zero, Level.zero]) (mkConst `Nat [])) (mkConst `Nat [])) a) b) (mkApp (mkApp (mkApp (mkApp (mkConst `Prod.mk [Level.zero, Level.zero]) (mkConst `Nat [])) (mkConst `Nat [])) a) n)
  instCase (mkConst `Nat.add []) k
  metaCase (mkApp (mkApp (mkConst `id [Level.one]) (mkConst `Nat [])) n) (mkApp (mkApp (mkApp (mkConst `Prod.fst [Level.zero, Level.zero]) (mkConst `Nat [])) (mkConst `Nat [])) (mkApp (mkApp (mkApp (mkApp (mkConst `Prod.mk [Level.zero, Level.zero]) (mkConst `Nat [])) (mkConst `Nat [])) a) b))
  metaCase (mkApp (mkApp (mkApp (mkConst `Prod.fst [Level.zero, Level.zero]) (mkConst `Nat [])) (mkConst `Nat [])) (mkApp (mkApp (mkApp (mkApp (mkConst `Prod.mk [Level.zero, Level.zero]) (mkConst `Nat [])) (mkConst `Nat [])) a) b)) (mkApp (mkApp (mkConst `id [Level.one]) (mkConst `Nat [])) n)
  eqCase (mkApp (mkApp (mkConst `id [Level.one]) (mkConst `Nat [])) (mkApp (mkApp (mkConst `Nat.mul []) k) x)) (mkApp (mkApp (mkConst `Nat.mul []) k) x)
  eqCase (mkApp (mkApp (mkConst `Nat.mul []) k) x) (mkApp (mkApp (mkConst `id [Level.one]) (mkConst `Nat [])) (mkApp (mkApp (mkConst `Nat.mul []) k) x))
  eqCase (mkApp (mkApp (mkConst `id [Level.one]) (mkConst `Nat [])) (mkApp (mkApp (mkConst `Nat.add []) k) x)) (mkApp (mkApp (mkApp (mkApp (mkApp (mkApp (mkConst `Function.comp [Level.one, Level.one, Level.one]) (mkConst `Nat [])) (mkConst `Nat [])) (mkConst `Nat [])) (mkApp (mkConst `id [Level.one]) (mkConst `Nat []))) (mkApp (mkConst `Nat.add []) k)) x)
  eqCase (mkApp (mkConst `Nat.pred []) x) (mkApp (mkConst `Nat.pred []) (mkApp (mkApp (mkConst `id [Level.one]) (mkConst `Nat [])) x))
  eqCase (mkApp (mkApp (mkConst `id [Level.one]) (mkForall `y .default (mkConst `Nat []) (mkForall `y .default (mkConst `Nat []) (mkConst `Nat [])))) (mkConst `Nat.mul [])) (mkConst `Nat.add [])
  redCase (mkConst `Unit []) (mkApp (mkConst `outParam [Level.one]) (mkConst `Unit []))
  eqCase (mkConst `Unit []) (mkApp (mkConst `outParam [Level.one]) (mkConst `Unit []))
  eqCase (mkApp (mkApp (mkConst `id [(mkLevelSucc Level.one)]) (mkSort Level.one)) (mkConst `Nat [])) (mkApp (mkConst `outParam [Level.one]) (mkConst `Nat []))
  eqCase (mkApp (mkApp (mkApp (mkApp (mkApp (mkApp (mkConst `HAdd.hAdd [Level.zero, Level.zero, Level.zero]) (mkConst `Nat [])) (mkConst `Nat [])) (mkConst `Nat [])) (mkApp (mkApp (mkApp (mkApp (mkConst `HAdd.mk [Level.zero, Level.zero, Level.zero]) (mkConst `Nat [])) (mkConst `Nat [])) (mkConst `Nat [])) (mkLambda `y .default (mkConst `Nat []) (mkLambda `y .default (mkConst `Nat []) (mkApp u (mkBVar 1)))))) k) x) (mkApp (mkApp (mkConst `id [Level.one]) (mkConst `Nat [])) (mkApp u k))
  eqCase (mkApp (mkApp (mkConst `id [Level.one]) (mkConst `Nat [])) x) (mkApp (mkApp (mkConst `id [Level.one]) (mkConst `Nat [])) (mkApp (mkApp (mkConst `id [Level.one]) (mkConst `Nat [])) x))
  eqCase (mkApp (mkApp (mkConst `Nat.decLt []) k) x) (mkApp (mkApp (mkConst `Nat.decLt []) k) (mkApp (mkApp (mkConst `id [Level.one]) (mkConst `Nat [])) x))
  eqCase (mkApp (mkApp (mkApp (mkApp (mkApp (mkApp (mkConst `HAdd.hAdd [Level.zero, Level.zero, Level.zero]) (mkConst `Nat [])) (mkConst `Nat [])) (mkConst `Nat [])) (mkApp (mkApp (mkConst `instHAdd [Level.zero]) (mkConst `Nat [])) (mkConst `instAddNat []))) k) x) (mkApp (mkApp (mkApp (mkApp (mkApp (mkApp (mkConst `HAdd.hAdd [Level.zero, Level.zero, Level.zero]) (mkConst `Nat [])) (mkConst `Nat [])) (mkConst `Nat [])) (mkApp (mkApp (mkConst `instHAdd [Level.zero]) (mkConst `Nat [])) (mkConst `instAddNat []))) k) (mkApp (mkApp (mkConst `id [Level.one]) (mkConst `Nat [])) x))
  eqCase (mkConst `id [Level.one, Level.one]) (mkConst `id [(mkLevelSucc Level.one)])
  eqCase (mkConst `id [Level.one]) (mkApp (mkConst `id [Level.one]) (mkConst `Nat []))
  eqCase (mkApp (mkApp (mkConst `id [Level.one]) (mkConst `Nat [])) (mkApp u k)) (mkApp (mkApp (mkApp (mkApp (mkApp (mkApp (mkConst `HMul.hMul [Level.zero, Level.zero, Level.zero]) (mkConst `Nat [])) (mkConst `Nat [])) (mkConst `Nat [])) (mkApp (mkApp (mkApp (mkApp (mkConst `HMul.mk [Level.zero, Level.zero, Level.zero]) (mkConst `Nat [])) (mkConst `Nat [])) (mkConst `Nat [])) (mkLambda `y .default (mkConst `Nat []) (mkLambda `y .default (mkConst `Nat []) (mkApp u (mkBVar 1)))))) k) x)
  eqCase (mkConst `id [lu]) (mkConst `id [Level.one])
  eqCase (mkApp (mkConst `Nat.isValidChar []) k) (mkApp (mkConst `Nat.isValidChar []) (mkApp (mkApp (mkConst `id [Level.one]) (mkConst `Nat [])) k))
  metaCase k (mkApp (mkProj `Prod 0 (mkApp (mkApp (mkConst `id [Level.one]) (mkApp (mkApp (mkConst `Prod [Level.zero, Level.zero]) (mkForall `y .default (mkConst `Nat []) (mkConst `Nat []))) (mkConst `Nat []))) (mkApp (mkApp (mkApp (mkApp (mkConst `Prod.mk [Level.zero, Level.zero]) (mkForall `y .default (mkConst `Nat []) (mkConst `Nat []))) (mkConst `Nat [])) (mkLambda `y .default (mkConst `Nat []) (mkBVar 0))) (mkRawNatLit 0)))) k)
  metaCase (mkApp (mkProj `Prod 0 (mkApp (mkApp (mkConst `id [Level.one]) (mkApp (mkApp (mkConst `Prod [Level.zero, Level.zero]) (mkForall `y .default (mkConst `Nat []) (mkConst `Nat []))) (mkConst `Nat []))) (mkApp (mkApp (mkApp (mkApp (mkConst `Prod.mk [Level.zero, Level.zero]) (mkForall `y .default (mkConst `Nat []) (mkConst `Nat []))) (mkConst `Nat [])) (mkLambda `y .default (mkConst `Nat []) (mkBVar 0))) (mkRawNatLit 0)))) k) k
  redCase k (mkApp (mkProj `Prod 0 (mkApp (mkApp (mkConst `id [Level.one]) (mkApp (mkApp (mkConst `Prod [Level.zero, Level.zero]) (mkForall `y .default (mkConst `Nat []) (mkConst `Nat []))) (mkConst `Nat []))) (mkApp (mkApp (mkApp (mkApp (mkConst `Prod.mk [Level.zero, Level.zero]) (mkForall `y .default (mkConst `Nat []) (mkConst `Nat []))) (mkConst `Nat [])) (mkLambda `y .default (mkConst `Nat []) (mkBVar 0))) (mkRawNatLit 0)))) k)
  instCase k (mkApp (mkProj `Prod 0 (mkApp (mkApp (mkConst `id [Level.one]) (mkApp (mkApp (mkConst `Prod [Level.zero, Level.zero]) (mkForall `y .default (mkConst `Nat []) (mkConst `Nat []))) (mkConst `Nat []))) (mkApp (mkApp (mkApp (mkApp (mkConst `Prod.mk [Level.zero, Level.zero]) (mkForall `y .default (mkConst `Nat []) (mkConst `Nat []))) (mkConst `Nat [])) (mkLambda `y .default (mkConst `Nat []) (mkBVar 0))) (mkRawNatLit 0)))) k)
  metaCase a (mkProj `Prod 0 (mkApp (mkApp (mkConst `id [Level.one]) (mkApp (mkApp (mkConst `Prod [Level.zero, Level.zero]) (mkConst `Nat [])) (mkConst `Nat []))) (mkApp (mkApp (mkApp (mkApp (mkConst `Prod.mk [Level.zero, Level.zero]) (mkConst `Nat [])) (mkConst `Nat [])) a) b)))
  eqCase (mkApp (mkConst `Nat.succ []) h) (mkRawNatLit 9223372036854775808)
  eqCase (mkApp (mkConst `Nat.succ []) (mkApp (mkApp (mkApp (mkApp (mkApp (mkApp (mkConst `HAdd.hAdd [Level.zero, Level.zero, Level.zero]) (mkConst `Nat [])) (mkConst `Nat [])) (mkConst `Nat [])) (mkApp (mkApp (mkConst `instHAdd [Level.zero]) (mkConst `Nat [])) (mkConst `instAddNat []))) h) (mkApp (mkApp (mkApp (mkConst `OfNat.ofNat [Level.zero]) (mkConst `Nat [])) (mkRawNatLit 9223372036854775808)) (mkApp (mkConst `instOfNatNat []) (mkRawNatLit 9223372036854775808))))) (mkRawNatLit 5)
  eqCase (mkApp (mkConst `Nat.succ []) h) (mkRawNatLit 18446744073709551615)
  eqCase (mkApp (mkApp (mkApp (mkApp (mkApp (mkApp (mkConst `HAdd.hAdd [Level.zero, Level.zero, Level.zero]) (mkConst `Nat [])) (mkConst `Nat [])) (mkConst `Nat [])) (mkApp (mkApp (mkConst `instHAdd [Level.zero]) (mkConst `Nat [])) (mkConst `instAddNat []))) (mkApp (mkApp (mkApp (mkApp (mkApp (mkApp (mkConst `HAdd.hAdd [Level.zero, Level.zero, Level.zero]) (mkConst `Nat [])) (mkConst `Nat [])) (mkConst `Nat [])) (mkApp (mkApp (mkConst `instHAdd [Level.zero]) (mkConst `Nat [])) (mkConst `instAddNat []))) (mkApp (mkApp (mkApp (mkConst `OfNat.ofNat [Level.zero]) (mkConst `Nat [])) (mkRawNatLit 4611686018427387904)) (mkApp (mkConst `instOfNatNat []) (mkRawNatLit 4611686018427387904)))) (mkApp (mkApp (mkApp (mkConst `OfNat.ofNat [Level.zero]) (mkConst `Nat [])) (mkRawNatLit 4611686018427387904)) (mkApp (mkConst `instOfNatNat []) (mkRawNatLit 4611686018427387904))))) (mkApp (mkApp (mkApp (mkConst `OfNat.ofNat [Level.zero]) (mkConst `Nat [])) (mkRawNatLit 4611686018427387904)) (mkApp (mkConst `instOfNatNat []) (mkRawNatLit 4611686018427387904)))) (mkRawNatLit 13835058055282163712)
  eqCase (mkApp (mkConst `Nat.succ []) (mkApp (mkApp (mkApp (mkApp (mkApp (mkApp (mkConst `HAdd.hAdd [Level.zero, Level.zero, Level.zero]) (mkConst `Nat [])) (mkConst `Nat [])) (mkConst `Nat [])) (mkApp (mkApp (mkConst `instHAdd [Level.zero]) (mkConst `Nat [])) (mkConst `instAddNat []))) (mkApp (mkApp (mkApp (mkApp (mkApp (mkApp (mkConst `HAdd.hAdd [Level.zero, Level.zero, Level.zero]) (mkConst `Nat [])) (mkConst `Nat [])) (mkConst `Nat [])) (mkApp (mkApp (mkConst `instHAdd [Level.zero]) (mkConst `Nat [])) (mkConst `instAddNat []))) (mkApp (mkApp (mkApp (mkApp (mkApp (mkApp (mkConst `HAdd.hAdd [Level.zero, Level.zero, Level.zero]) (mkConst `Nat [])) (mkConst `Nat [])) (mkConst `Nat [])) (mkApp (mkApp (mkConst `instHAdd [Level.zero]) (mkConst `Nat [])) (mkConst `instAddNat []))) h) (mkApp (mkApp (mkApp (mkConst `OfNat.ofNat [Level.zero]) (mkConst `Nat [])) (mkRawNatLit 4611686018427387904)) (mkApp (mkConst `instOfNatNat []) (mkRawNatLit 4611686018427387904))))) (mkApp (mkApp (mkApp (mkConst `OfNat.ofNat [Level.zero]) (mkConst `Nat [])) (mkRawNatLit 4611686018427387904)) (mkApp (mkConst `instOfNatNat []) (mkRawNatLit 4611686018427387904))))) (mkApp (mkApp (mkApp (mkConst `OfNat.ofNat [Level.zero]) (mkConst `Nat [])) (mkRawNatLit 4611686018427387904)) (mkApp (mkConst `instOfNatNat []) (mkRawNatLit 4611686018427387904))))) (mkRawNatLit 13835058055282163713)
  eqCase (mkApp (mkConst `Nat.succ []) (mkApp (mkApp (mkApp (mkApp (mkApp (mkApp (mkConst `HAdd.hAdd [Level.zero, Level.zero, Level.zero]) (mkConst `Nat [])) (mkConst `Nat [])) (mkConst `Nat [])) (mkApp (mkApp (mkConst `instHAdd [Level.zero]) (mkConst `Nat [])) (mkConst `instAddNat []))) k) (mkApp (mkApp (mkApp (mkApp (mkApp (mkApp (mkConst `HAdd.hAdd [Level.zero, Level.zero, Level.zero]) (mkConst `Nat [])) (mkConst `Nat [])) (mkConst `Nat [])) (mkApp (mkApp (mkConst `instHAdd [Level.zero]) (mkConst `Nat [])) (mkConst `instAddNat []))) (mkApp (mkApp (mkApp (mkApp (mkApp (mkApp (mkConst `HAdd.hAdd [Level.zero, Level.zero, Level.zero]) (mkConst `Nat [])) (mkConst `Nat [])) (mkConst `Nat [])) (mkApp (mkApp (mkConst `instHAdd [Level.zero]) (mkConst `Nat [])) (mkConst `instAddNat []))) (mkApp (mkApp (mkApp (mkConst `OfNat.ofNat [Level.zero]) (mkConst `Nat [])) (mkRawNatLit 4611686018427387904)) (mkApp (mkConst `instOfNatNat []) (mkRawNatLit 4611686018427387904)))) (mkApp (mkApp (mkApp (mkConst `OfNat.ofNat [Level.zero]) (mkConst `Nat [])) (mkRawNatLit 4611686018427387904)) (mkApp (mkConst `instOfNatNat []) (mkRawNatLit 4611686018427387904))))) (mkApp (mkApp (mkApp (mkConst `OfNat.ofNat [Level.zero]) (mkConst `Nat [])) (mkRawNatLit 4611686018427387904)) (mkApp (mkConst `instOfNatNat []) (mkRawNatLit 4611686018427387904)))))) (mkApp (mkConst `Nat.succ []) h)
  eqCase (mkApp (mkApp (mkApp (mkApp (mkApp (mkApp (mkConst `HAdd.hAdd [Level.zero, Level.zero, Level.zero]) (mkConst `Nat [])) (mkConst `Nat [])) (mkConst `Nat [])) (mkApp (mkApp (mkApp (mkApp (mkConst `HAdd.mk [Level.zero, Level.zero, Level.zero]) (mkConst `Nat [])) (mkConst `Nat [])) (mkConst `Nat [])) (mkLambda `y .default (mkConst `Nat []) (mkLambda `y .default (mkConst `Nat []) (mkApp (mkApp (mkApp (mkApp (mkConst `Add.add [Level.zero]) (mkConst `Nat [])) (mkConst `instAddNat [])) (mkBVar 1)) (mkBVar 0)))))) k) (mkApp (mkApp (mkApp (mkConst `OfNat.ofNat [Level.zero]) (mkConst `Nat [])) (mkRawNatLit 1)) (mkApp (mkConst `instOfNatNat []) (mkRawNatLit 1)))) (mkApp (mkConst `Nat.succ []) h)
  eqCase (mkApp (mkConst `Nat.succ []) h) (mkApp (mkApp (mkApp (mkApp (mkApp (mkApp (mkConst `HAdd.hAdd [Level.zero, Level.zero, Level.zero]) (mkConst `Nat [])) (mkConst `Nat [])) (mkConst `Nat [])) (mkApp (mkApp (mkApp (mkApp (mkConst `HAdd.mk [Level.zero, Level.zero, Level.zero]) (mkConst `Nat [])) (mkConst `Nat [])) (mkConst `Nat [])) (mkLambda `y .default (mkConst `Nat []) (mkLambda `y .default (mkConst `Nat []) (mkApp (mkApp (mkApp (mkApp (mkConst `Add.add [Level.zero]) (mkConst `Nat [])) (mkConst `instAddNat [])) (mkBVar 1)) (mkBVar 0)))))) k) (mkApp (mkApp (mkApp (mkConst `OfNat.ofNat [Level.zero]) (mkConst `Nat [])) (mkRawNatLit 1)) (mkApp (mkConst `instOfNatNat []) (mkRawNatLit 1))))
  eqCase (mkRawNatLit 3) (mkApp (mkApp (mkApp (mkApp (mkApp (mkApp (mkConst `HAdd.hAdd [Level.zero, Level.zero, Level.zero]) (mkConst `Nat [])) (mkConst `Nat [])) (mkConst `Nat [])) (mkApp (mkApp (mkApp (mkApp (mkConst `HAdd.mk [Level.zero, Level.zero, Level.zero]) (mkConst `Nat [])) (mkConst `Nat [])) (mkConst `Nat [])) (mkLambda `y .default (mkConst `Nat []) (mkLambda `y .default (mkConst `Nat []) (mkApp (mkApp (mkApp (mkApp (mkConst `Add.add [Level.zero]) (mkConst `Nat [])) (mkConst `instAddNat [])) (mkBVar 1)) (mkBVar 0)))))) h) (mkApp (mkApp (mkApp (mkConst `OfNat.ofNat [Level.zero]) (mkConst `Nat [])) (mkRawNatLit 1)) (mkApp (mkConst `instOfNatNat []) (mkRawNatLit 1))))
  eqCase (mkRawNatLit 0) (mkApp (mkApp (mkApp (mkApp (mkApp (mkApp (mkConst `HAdd.hAdd [Level.zero, Level.zero, Level.zero]) (mkConst `Nat [])) (mkConst `Nat [])) (mkConst `Nat [])) (mkApp (mkApp (mkApp (mkApp (mkConst `HAdd.mk [Level.zero, Level.zero, Level.zero]) (mkConst `Nat [])) (mkConst `Nat [])) (mkConst `Nat [])) (mkLambda `y .default (mkConst `Nat []) (mkLambda `y .default (mkConst `Nat []) (mkApp (mkApp (mkApp (mkApp (mkConst `Add.add [Level.zero]) (mkConst `Nat [])) (mkConst `instAddNat [])) (mkBVar 1)) (mkBVar 0)))))) k) (mkApp (mkApp (mkApp (mkConst `OfNat.ofNat [Level.zero]) (mkConst `Nat [])) (mkRawNatLit 1)) (mkApp (mkConst `instOfNatNat []) (mkRawNatLit 1))))
  eqCase (mkApp (mkConst `Nat.succ []) h) (mkApp (mkApp (mkConst `Nat.sub []) (mkRawNatLit 7)) (mkRawNatLit 2))
  eqCase (mkApp (mkConst `Nat.succ []) h) (mkApp (mkApp (mkConst `Nat.sub []) (mkRawNatLit 2)) (mkRawNatLit 7))
  eqCase (mkApp (mkConst `Nat.succ []) h) (mkApp (mkApp (mkConst `Nat.mul []) (mkRawNatLit 2)) (mkRawNatLit 3))
  eqCase (mkApp (mkConst `Nat.succ []) h) (mkApp (mkApp (mkConst `Nat.div []) (mkRawNatLit 7)) (mkRawNatLit 0))
  eqCase (mkApp (mkConst `Nat.succ []) h) (mkApp (mkApp (mkConst `Nat.mod []) (mkRawNatLit 7)) (mkRawNatLit 0))
  eqCase (mkApp (mkConst `Nat.succ []) h) (mkApp (mkApp (mkConst `Nat.pow []) (mkRawNatLit 2)) (mkRawNatLit 3))
  eqCase (mkApp (mkConst `Nat.succ []) h) (mkApp (mkApp (mkApp (mkApp (mkApp (mkApp (mkConst `HSub.hSub [Level.zero, Level.zero, Level.zero]) (mkConst `Nat [])) (mkConst `Nat [])) (mkConst `Nat [])) (mkApp (mkApp (mkConst `instHSub [Level.zero]) (mkConst `Nat [])) (mkConst `instSubNat []))) (mkRawNatLit 7)) (mkRawNatLit 2))
  eqCase (mkApp (mkConst `Nat.succ []) h) (mkApp (mkApp (mkApp (mkApp (mkApp (mkApp (mkConst `HSub.hSub [Level.zero, Level.zero, Level.zero]) (mkConst `Nat [])) (mkConst `Nat [])) (mkConst `Nat [])) (mkApp (mkApp (mkConst `instHSub [Level.zero]) (mkConst `Nat [])) (mkConst `instMulNat []))) (mkRawNatLit 7)) (mkRawNatLit 2))
  eqCase (mkApp (mkApp (mkApp (mkApp (mkApp (mkApp (mkConst `HAdd.hAdd [Level.zero, Level.zero, Level.zero]) (mkConst `Nat [])) (mkConst `Nat [])) (mkConst `Nat [])) ih) h) (mkApp (mkApp (mkApp (mkConst `OfNat.ofNat [Level.zero]) (mkConst `Nat [])) (mkRawNatLit 2)) (mkApp (mkConst `instOfNatNat []) (mkRawNatLit 2)))) (mkApp (mkApp (mkApp (mkConst `OfNat.ofNat [Level.zero]) (mkConst `Nat [])) (mkRawNatLit 6)) (mkApp (mkConst `instOfNatNat []) (mkRawNatLit 6)))
  eqCase (mkApp (mkApp (mkApp (mkApp (mkApp (mkApp (mkConst `HAdd.hAdd [Level.zero, Level.zero, Level.zero]) (mkConst `Nat [])) (mkConst `Nat [])) (mkConst `Nat [])) im) h) (mkApp (mkApp (mkApp (mkConst `OfNat.ofNat [Level.zero]) (mkConst `Nat [])) (mkRawNatLit 2)) (mkApp (mkConst `instOfNatNat []) (mkRawNatLit 2)))) (mkApp (mkApp (mkApp (mkConst `OfNat.ofNat [Level.zero]) (mkConst `Nat [])) (mkRawNatLit 6)) (mkApp (mkConst `instOfNatNat []) (mkRawNatLit 6)))
  eqCase p (mkApp (mkApp (mkApp (mkConst `Prod.mk [Level.zero, Level.zero]) (mkConst `Nat [])) (mkConst `Nat [])) a)
  eqCase (mkApp i e) (mkApp i (mkProj `Prod 0 p))
  stuckCase o k
  eqCase o k
  dstuckCase n k
  guardCase o k
  stuckCase (mkApp (mkApp (mkApp (mkApp (mkConst `Nat.rec [Level.one]) (mkLambda `y .default (mkConst `Nat []) (mkConst `Nat []))) z) (mkLambda `y .default (mkConst `Nat []) (mkLambda `y .default (mkConst `Nat []) (mkBVar 0)))) o) k
  dstuckCase (mkApp (mkApp (mkApp (mkApp (mkConst `Nat.rec [Level.one]) (mkLambda `y .default (mkConst `Nat []) (mkConst `Nat []))) z) (mkLambda `y .default (mkConst `Nat []) (mkLambda `y .default (mkConst `Nat []) (mkBVar 0)))) o) k
  dstuckCase (mkApp d k) (mkApp (mkApp (mkApp (mkApp (mkConst `Nat.rec [Level.one]) (mkLambda `y .default (mkConst `Nat []) (mkConst `PUnit [Level.one]))) (mkConst `PUnit.unit [Level.one])) (mkLambda `y .default (mkConst `Nat []) (mkLambda `y .default (mkConst `PUnit [Level.one]) (mkBVar 0)))) o)
  eqCase (mkApp d k) (mkApp (mkApp (mkApp (mkApp (mkConst `Nat.rec [Level.one]) (mkLambda `y .default (mkConst `Nat []) (mkConst `PUnit [Level.one]))) (mkConst `PUnit.unit [Level.one])) (mkLambda `y .default (mkConst `Nat []) (mkLambda `y .default (mkConst `PUnit [Level.one]) (mkBVar 0)))) o)
  dstuckCase (mkApp u k) (mkApp (mkApp (mkApp (mkApp (mkConst `Nat.rec [Level.one]) (mkLambda `y .default (mkConst `Nat []) (mkConst `Nat []))) z) (mkLambda `y .default (mkConst `Nat []) (mkLambda `y .default (mkConst `Nat []) (mkBVar 0)))) o)
  deepCase (mkSort lu) (mkSort Level.one)
  dstuckCase (mkSort lu) (mkSort Level.one)
  dstuckCase (mkSort lu) (mkSort lu)
  stuckCase (mkSort lu) (mkSort Level.one)
  redCase (mkApp (mkApp (mkApp (mkConst `OfNat.ofNat [Level.zero]) (mkConst `Nat [])) o) (mkApp (mkConst `instOfNatNat []) o)) k
  redCase k (mkApp (mkApp (mkApp (mkConst `OfNat.ofNat [Level.zero]) (mkConst `Nat [])) o) (mkApp (mkConst `instOfNatNat []) o))
  stuckCase k (mkApp (mkApp (mkApp (mkConst `OfNat.ofNat [Level.zero]) (mkConst `Nat [])) o) (mkApp (mkConst `instOfNatNat []) o))
  redCase (mkApp (mkApp (mkApp (mkApp (mkConst `Nat.rec [Level.one]) (mkLambda `y .default (mkConst `Nat []) (mkConst `Nat []))) z) (mkLambda `y .default (mkConst `Nat []) (mkLambda `y .default (mkConst `Nat []) (mkBVar 0)))) (mkApp (mkLambda `y .default (mkConst `Nat []) (mkBVar 0)) o)) k
  eqCase (mkApp (mkApp (mkApp (mkApp (mkConst `Nat.rec [Level.one]) (mkLambda `y .default (mkConst `Nat []) (mkConst `Nat []))) z) (mkLambda `y .default (mkConst `Nat []) (mkLambda `y .default (mkConst `Nat []) (mkBVar 0)))) (mkApp (mkLambda `y .default (mkConst `Nat []) (mkBVar 0)) o)) k
  dstuckCase (mkApp (mkApp (mkApp (mkApp (mkConst `Nat.rec [Level.one]) (mkLambda `y .default (mkConst `Nat []) (mkConst `Nat []))) z) (mkLambda `y .default (mkConst `Nat []) (mkLambda `y .default (mkConst `Nat []) (mkBVar 0)))) (mkApp (mkLambda `y .default (mkConst `Nat []) (mkBVar 0)) o)) k
  kabsCase (mkApp (mkApp (mkConst `Nat.add []) (mkRawNatLit 2)) (mkRawNatLit 2)) (mkRawNatLit 2)
  kabsCase (mkApp (mkApp (mkConst `Nat.add []) (mkRawNatLit 2)) (mkRawNatLit 3)) (mkRawNatLit 3)
  kabsCase (mkApp (mkApp (mkConst `Nat.add []) (mkRawNatLit 2)) (mkRawNatLit 3)) (mkRawNatLit 4)
  kabsCase (mkApp (mkApp (mkConst `id [(mkLevelSucc Level.one)]) (mkSort Level.one)) (mkConst `Nat [])) (mkSort lu)
  kabsCase (mkApp (mkApp (mkConst `id [(mkLevelSucc Level.one)]) (mkSort Level.one)) (mkConst `Nat [])) (mkSort Level.one)
  kabsCase (mkApp (mkApp (mkConst `id [Level.one]) (mkSort Level.zero)) (mkConst `True [])) (mkSort Level.one)
  eqCase (mkApp t (mkRawNatLit 2)) (mkApp (mkApp (mkConst `id [Level.one]) (mkConst `Nat [])) (mkApp (mkConst `Nat.succ []) (mkRawNatLit 2)))
  eqCase (mkApp t (mkRawNatLit 2)) (mkApp (mkApp (mkConst `Nat.add []) k) k)
  eqCase (mkApp t (mkRawNatLit 2)) (mkConst `instAddNat [])
  redCase (mkApp (mkConst `Not []) (mkApp (mkApp (mkApp (mkConst `Eq [Level.one]) (mkConst `Nat [])) a) b)) (mkForall `y .default (mkApp (mkApp (mkApp (mkConst `Eq [Level.one]) (mkConst `Nat [])) a) b) (mkConst `False []))
  redCase (mkForall `y .default (mkApp (mkApp (mkApp (mkConst `Eq [Level.one]) (mkConst `Nat [])) a) b) (mkConst `False [])) (mkApp (mkConst `Not []) (mkApp (mkApp (mkApp (mkConst `Eq [Level.one]) (mkConst `Nat [])) a) b))
  redCase (mkApp (mkConst `Not []) (mkApp (mkApp (mkApp (mkConst `Eq [Level.one]) (mkConst `Nat [])) a) b)) (mkForall `y .default (mkApp (mkApp (mkApp (mkConst `Eq [Level.one]) (mkConst `Nat [])) a) r) (mkConst `False []))
  redCase (mkApp (mkConst `Not []) (mkApp (mkApp (mkApp (mkConst `Eq [Level.one]) (mkConst `Nat [])) a) b)) (mkForall `y .default (mkApp (mkApp (mkApp (mkConst `Eq [Level.one]) (mkConst `Nat [])) a) r) (mkConst `True []))
  redCase (mkApp (mkConst `Not []) (mkApp (mkApp (mkApp (mkConst `Eq [Level.one]) (mkConst `Nat [])) a) b)) (mkApp (mkApp (mkConst `Iff []) (mkApp (mkApp (mkApp (mkConst `Eq [Level.one]) (mkConst `Nat [])) a) b)) (mkApp (mkApp (mkApp (mkConst `Eq [Level.one]) (mkConst `Nat [])) a) b))
  instCase (mkApp (mkApp (mkApp (mkApp (mkApp (mkApp (mkConst `HAdd.hAdd [Level.zero, Level.zero, Level.zero]) (mkConst `Nat [])) (mkConst `Nat [])) (mkConst `Nat [])) (mkApp (mkApp (mkConst `instHAdd [Level.zero]) (mkConst `Nat [])) (mkConst `instAddNat []))) k) x) (mkApp (mkApp (mkConst `Nat.add []) k) x)
  instCase (mkApp (mkApp (mkConst `Nat.add []) k) x) (mkApp (mkApp (mkApp (mkApp (mkApp (mkApp (mkConst `HAdd.hAdd [Level.zero, Level.zero, Level.zero]) (mkConst `Nat [])) (mkConst `Nat [])) (mkConst `Nat [])) (mkApp (mkApp (mkConst `instHAdd [Level.zero]) (mkConst `Nat [])) (mkConst `instAddNat []))) k) x)
  instCase (mkApp (mkApp (mkApp (mkApp (mkApp (mkApp (mkConst `HAdd.hAdd [Level.zero, Level.zero, Level.zero]) (mkConst `Nat [])) (mkConst `Nat [])) (mkConst `Nat [])) (mkApp (mkApp (mkConst `instHAdd [Level.zero]) (mkConst `Nat [])) (mkConst `instAddNat []))) k) x) (mkApp (mkApp (mkConst `Nat.add []) x) k)
