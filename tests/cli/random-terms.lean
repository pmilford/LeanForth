-- Random pairs of typed terms, `l = r` by `rfl`, checked by pinned Lean's kernel
-- (`addDeclCore`): nested binders, beta, eta, unfolding, function arguments, and K
-- (`Eq.rec` on a hypothesis) whose comparison opens binders below open ones. About 15 % are
-- wrong. It looks for a fault that no one thought of: with variables of two open binders
-- mixed up on purpose, 7 of the first 300 wrong statements were accepted (ADR 0014,
-- Amendment 12). From the review of that amendment, 2026-12-25.
-- tests/cli/random_terms.py puts shared-depths.lean's words for a row and an export above
-- this text and runs it; a seed gives the same terms on every run.
-- Environment: RANDOM_TERMS_SEED, RANDOM_TERMS_COUNT.
namespace RandomTerms
def lam (n : Name) (t b : Expr) : Expr := .lam n t b .default
def pi (n : Name) (t b : Expr) : Expr := .forallE n t b .default
def b (i : Nat) : Expr := .bvar i
def nat : Expr := mkConst ``Nat
def lit (n : Nat) : Expr := .lit (.natVal n)
def l1 : Level := .succ .zero
def nn := pi `y nat nat
def nnn := pi `y nat nn
def eq (t a c : Expr) : Expr := mkApp3 (mkConst ``Eq [l1]) t a c
def rfl' (t a : Expr) : Expr := mkApp2 (mkConst ``Eq.refl [l1]) t a
def dfn (n : Name) (t v : Expr) (h : UInt32) : Declaration := .defnDecl { name := n, levelParams := [], type := t, value := v, hints := .regular h, safety := .safe, all := [n] }
def g := dfn `g nnn (lam `a nat (lam `c nat (b 1))) 1
def k := dfn `k nnn (lam `a nat (lam `c nat (b 0))) 1
def h := dfn `h (pi `F nn nn) (lam `F nn (lam `a nat (mkApp (b 1) (b 0)))) 1
def w := dfn `w (pi `F nn nn) (lam `F nn (lam `a nat (mkApp3 (mkConst `g2) (mkApp (b 1) (b 0)) (lit 7) (b 1)))) 3
def g2 := dfn `g2 (pi `a nat (pi `c nat (pi `F nn nat))) (lam `a nat (lam `c nat (lam `F nn (mkApp2 (mkConst `g) (b 2) (mkApp (b 0) (b 1)))))) 2
inductive Ty | N | F | G | Q | E deriving BEq, Inhabited
def Ty.ex : Ty → Expr | .N => nat | .F => nn | .G => nnn | _ => nat
abbrev M := StateM StdGen
def rnd (n : Nat) : M Nat := do let s ← get; let (x, s') := randNat s 0 (n-1); set s'; pure x
def pick (c : List Ty) (t : Ty) : M (Option Expr) := do
  let is := (List.range c.length).filter (fun i => c[i]! == t)
  if is.isEmpty then pure none else pure (some (b (is[← rnd is.length]!)))
def ix (c : List Ty) (t : Ty) : Expr := b ((List.range c.length).find? (fun i => c[i]! == t)).get!
def cast (c : List Ty) (A B v : Expr) : Expr :=
  mkAppN (mkConst ``Eq.rec [l1, l1]) #[nn, A, lam `z nn (lam `w (eq nn (A.liftLooseBVars 0 1) (b 0)) nat), v, B, mkApp2 (ix c .E) A B]
abbrev P := Expr × Expr
def two (a : P) (f : Expr → Expr) : P := (f a.1, f a.2)
def both (a c : P) (f : Expr → Expr → Expr) : P := (f a.1 c.1, f a.2 c.2)
def leaf (c : List Ty) (t : Ty) : M Expr := do
  match ← pick c t with
  | some e => if (← rnd 5) != 0 then pure e else match t with
    | .N => pure (lit (← rnd 3)) | .F => pure (lam `z nat (b 0)) | _ => pure (mkConst (if (← rnd 2) == 0 then `g else `k))
  | none => match t with
    | .N => pure (lit (← rnd 3)) | .F => pure (lam `z nat (b 0)) | _ => pure (mkConst (if (← rnd 2) == 0 then `g else `k))
/-- a pair of terms of type t under c, mostly equal; `diff` one in how many leaves differ -/
partial def gen (diff : Nat) (n : Nat) (c : List Ty) (t : Ty) : M P := do
  let p ← go
  -- expand one side
  let r ← rnd 8
  let ex (e : Expr) : M Expr := do
    match t with
    | .N => match ← rnd 3 with
      | 0 => pure (mkApp2 (mkConst `g) e (← leaf c .N))
      | 1 => pure (mkApp (lam `z nat (b 0)) e)
      | _ => pure (mkApp (lam `z nat (e.liftLooseBVars 0 1)) (← leaf c .N))
    | .F => match ← rnd 2 with
      | 0 => pure (lam `z nat (mkApp (e.liftLooseBVars 0 1) (b 0)))
      | _ => pure (mkApp (mkConst `h) e)
    | _ => pure (lam `z nat (lam `u nat (mkApp2 (e.liftLooseBVars 0 2) (b 1) (b 0))))
  if r == 0 then pure (← ex p.1, p.2) else if r == 1 then pure (p.1, ← ex p.2) else pure p
where go : M P := do
  if n == 0 then
    let a ← leaf c t
    if (← rnd diff) == 0 then return (a, ← leaf c t) else return (a, a)
  let sub (t : Ty) := gen diff (n-1) c t
  let under (t : Ty) := gen diff (n-1) (.N :: c) t
  match t with
  | .N => match ← rnd 7 with
    | 0 => pure (both (← sub .F) (← sub .N) mkApp)
    | 1 => pure (two (← sub .F) (mkApp (ix c .Q)))
    | 2 => pure (two (← sub .F) (mkApp (ix c .Q)))
    | 3 => do let a ← sub .G; let x ← sub .N; let y ← sub .N; pure (mkApp2 a.1 x.1 y.1, mkApp2 a.2 x.2 y.2)
    | 4 => pure (both (← sub .F) (← sub .N) (mkApp2 (mkConst `w)))
    | 5 => do let A ← sub .F; let v ← sub .N
              if (← rnd 2) == 0 then pure (cast c A.1 A.2 v.1, v.2) else
              let B ← sub .F; pure (cast c A.1 B.1 v.1, cast c A.2 B.2 v.2)
    | _ => sub .N
  | .F => match ← rnd 5 with
    | 0 => pure (both (← sub .G) (← sub .N) mkApp)
    | 1 => pure (two (← sub .F) (mkApp (mkConst `w)))
    | _ => pure (two (← under .N) (lam `x nat))
  | _ => pure (two (← under .F) (lam `x nat))
def mk (i : Nat) (t : Ty) (p : P) : Declaration :=
  let n := Name.mkSimple s!"t{i}"
  let ET := pi `a nn (pi `c nn (eq nn (b 1) (b 0)))
  let QT := pi `F nn nat
  let ty := pi `f nn (pi `q QT (pi `e (mkConst ``True) (eq t.ex p.1 p.2)))
  let vl := lam `f nn (lam `q QT (lam `e (mkConst ``True) (rfl' t.ex p.1)))
  let fix (e : Expr) (isL : Bool) : Expr := match e with
    | .lam a x (.lam c y (.lam d _ z _) _) _ => if isL then lam a x (lam c y (lam d ET z)) else e
    | .forallE a x (.forallE c y (.forallE d _ z _) _) _ => pi a x (pi c y (pi d ET z))
    | _ => e
  .thmDecl { name := n, levelParams := [], type := fix ty false, value := fix vl true, all := [n] }
run_cmd do
  let base := (← getEnv).toKernelEnv
  let seed := ((← IO.getEnv "RANDOM_TERMS_SEED").getD "1").toNat!
  let count := ((← IO.getEnv "RANDOM_TERMS_COUNT").getD "300").toNat!
  let mut e := base
  for d in [g, k, h, g2, w] do
    match e.addDeclCore 0 0 d none with | .ok x => e := x | .error _ => throwError "def"
  let mut names := [`g, `k, `h, `g2, `w]
  let mut s := mkStdGen seed
  for i in List.range count do
    let ((t, p), s') := (do let t := [Ty.N, .F, .G][← rnd 3]!; let p ← gen (3 + (← rnd 12)) (3 + (← rnd 4)) [.E, .Q, .F] t; pure (t, p) : M (Ty × P)).run s
    s := s'
    let d := mk i t p
    match e.addDeclCore 0 0 d none with
    | .ok x => e := x; IO.println s!"row\tt{i}\taccepted"
    | .error x => do
      IO.println s!"row\tt{i}\t{← kverdict (.error x)}"
      match e.addDeclWithoutChecking d with | .ok x => e := x | .error _ => throwError "add"
    names := names ++ [Name.mkSimple s!"t{i}"]
  writeCase e "all" names
end RandomTerms
end SharedDepths
