import Lean
/-! Literal places used twice, and two numbers with one key: right and wrong declarations about computed numbers,
each with pinned Lean's own kernel verdict, then added unchecked for the export. U: unsafe definitions, whose header
and body are two checkers in Lean and two runs of scratch in LeanForth, so a literal's place is given back between
them. T: theorems, where two numbers of one hash (FNV steps of 64 bits, literals.fs lf-lit-key) meet in one check. -/
set_option Elab.async false
open Lean Meta
structure W (n : Nat) where
  x : Nat
def K.{u} (n : Nat) (_ : W n) (α : Sort u) (a : α) : α := a
def N := mkConst ``Nat
def lit (n : Nat) : Expr := mkRawNatLit n
def two : Nat := 18446744073709551616
/-- n as a sum the kernel must compute; k picks the sum, so that no two are one term. -/
def sum (n k : Nat) : Expr := mkApp2 (mkConst ``Nat.add) (lit (n - k)) (lit k)
/-- Inferring this computes n (twice: the declared index and the given one), then goes on with a. -/
def step (u : Level) (α : Expr) (n k : Nat) (a : Expr) : Expr :=
  mkApp4 (mkConst ``K [u]) (sum n k) (mkApp2 (mkConst ``W.mk) (sum n (k + 1)) (lit 0)) α a
def steps (u : Level) (α : Expr) (ns : List Nat) (k : Nat) (a : Expr) : Expr :=
  (ns.zipIdx).foldr (fun (n, i) e => step u α n (k + 2 * i) e) a
def eqn (l r : Expr) : Expr := mkApp3 (mkConst ``Eq [.one]) N l r
/-- Type: the header's numbers in turn, then l = r. Value: the body's numbers in turn, then rfl at l. With same, l is
the very sum the body computed first, so that what became of that result's place shows. -/
def decl (n : Name) (thm same : Bool) (hs bs : List Nat) (l r : Nat) : Declaration :=
  let s := if same then sum l (41 + 2 * bs.idxOf l) else sum l 103
  let t := steps .one (.sort .zero) hs 1 (eqn (if same then s else sum l 101) (sum r 102))
  let v := steps .zero (eqn s s) bs 41 (mkApp2 (mkConst ``Eq.refl [.one]) N s)
  if thm then .thmDecl { name := n, levelParams := [], type := t, value := v }
  else .defnDecl { name := n, levelParams := [], type := t, value := v, hints := .opaque, safety := .unsafe }
def give (n : Name) (d : Declaration) : MetaM Unit := do
  let ok := match (← getEnv).addDeclCore 0 10000 d none with | .ok _ => "accepted" | .error _ => "rejected"
  IO.println s!"M {n} {ok}"
  -- The exporter leaves unsafe constants out, so a safe twin goes out and lean_tables.py marks it again.
  let d := match d with | .defnDecl v => .defnDecl { v with safety := .safe } | d => d
  match (← getEnv).addDeclCore 0 10000 d none (doCheck := false) with
  | .ok e => setEnv e
  | .error _ => throwError "not added"
def p : Nat := 16777619
def num (ls : List Nat) : Nat := ls.foldr (fun l a => l + two * a) 0
def h (x y : Nat) : Nat := ((x ^^^ y) * p) % two
/-- The last limb that gives limbs xs' the key of xs ++ [y]. -/
def coll (xs : List Nat) (y : Nat) (xs' : List Nat) : Nat := y ^^^ xs.foldl h 0 ^^^ xs'.foldl h 0
run_meta do
  let a := 1007; let b := 1009; let c := 1011
  let A2 := num [12345, 678]; let B2 := num [999, coll [12345] 678 [999]]
  let A3 := num [5555, 1234, 987]; let B3 := num [5555, 4321, coll [5555, 1234] 987 [5555, 4321]]
  let A4 := num [5555, 777, 1234, 987]; let B4 := num [5555, 777, 4321, coll [5555, 777, 1234] 987 [5555, 777, 4321]]
  let l1 := num [a, 5]; let l2 := num [a, 6]; let s := num [a, a]
  let all : List (String × List Nat × List Nat × Nat × Nat) := [
    ("bound", [a], [], a, b), ("bound2", [l1], [], l1, l2), ("boundC", [a, c], [a], c, b),
    ("content", [a], [b, a], a, b), ("content3", [a, c], [c, b, a], a, c),
    ("low", [l1], [l2, l1], l1, l2),
    ("straddle", [l1], [a], l1, s), ("straddle3", [num [a, a, 5]], [s], num [a, a, 5], num [a, a, a]),
    ("one", [A2], [B2], A2, B2), ("two", [], [A2, B2], A2, B2), ("three", [], [A3, B3], A3, B3), ("four", [], [A4, B4], A4, B4),
    ("fourB", [B4], [A4], A4, B4)]
  for (nm, hs, bs, l, r) in all do
    for (thm, same) in [(false, false), (false, true), (true, false), (true, true)] do
      let t := (if same then "S" else "") ++ if thm then "T" else "U"
      give (.mkSimple (nm ++ t ++ "wrong")) (decl (.mkSimple (nm ++ t ++ "wrong")) thm same hs bs l r)
      give (.mkSimple (nm ++ t ++ "wrongR")) (decl (.mkSimple (nm ++ t ++ "wrongR")) thm same hs bs r l)
      give (.mkSimple (nm ++ t ++ "right")) (decl (.mkSimple (nm ++ t ++ "right")) thm same hs bs l l)
