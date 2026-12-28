import Lean
/-! Theorems whose reduction meets projections: at the head of an application, stuck, under a let, of a recursor; as
compiled and with real projection nodes. Each with every literal and projection index of its statement changed in turn. -/
set_option Elab.async false
open Lean
structure F where
  f : Nat → Nat → Nat
  g : Nat → Nat
  n : Nat
structure G where
  a : F
  h : Nat → F
def mkF (k : Nat) : F := ⟨fun x y => x * k + y, fun x => x - k, k + 1⟩
def mkG (k : Nat) : G := ⟨mkF k, fun j => mkF (j + k)⟩
def qs : Setoid Nat := ⟨fun a b => a % 2 = b % 2, ⟨fun _ => rfl, fun h => h.symm, fun h g => h.trans g⟩⟩
def ql (n : Nat) : Nat := Quot.lift (r := fun (a b : Nat) => a = b) (fun x => x * 7 + 1) (fun _ _ h => by rw [h]) (Quot.mk _ (n + 3))
inductive T | l (n : Nat) | b (x y : T)
noncomputable def T.s : T → Nat := T.rec (fun n => n) (fun _ _ a b => a + b)
theorem p1 : (mkF 7).f 5 9 = 44 := rfl
theorem p2 : ((mkG 3).h 4).f 5 9 = 44 := rfl
theorem p3 : (mkG 3).a.g ((mkG 5).a.f 2 6) = 13 := rfl
theorem p4 (x : F) : x.f 3 4 = (F.mk x.f x.g x.n).f 3 4 := rfl
theorem p5 (x : F) : (let y := x.f; y 13 14) = x.f 13 14 := rfl
theorem p6 (x : G) : (let y := x.h 17; y.f 13 14) = (x.h (16 + 1)).f 13 (15 - 1) := rfl
theorem p7 : (let y := mkF 21; let z := y.g; z 50 + y.n) = 51 := rfl
theorem p8 : ql 23 = 183 := rfl
theorem p9 : (T.b (.l 31) (.b (.l 37) (.l 41))).s = 109 := rfl
theorem p10 (x : F) (h : x.f 3 4 = 99) : x.f (2 + 1) (5 - 1) = 90 + 9 := h
theorem p11 (x : F) : (fun (z : Nat) => x.f z (z + 71)) 61 = x.f 61 132 := rfl
theorem p12 (c : Nat) : (Nat.rec (motive := fun _ => F) (mkF 19) (fun _ r => ⟨r.f, r.g, r.n + 1⟩) (c + 1) : F).n = (Nat.rec (motive := fun _ => F) (mkF 19) (fun _ r => ⟨r.f, r.g, r.n + 1⟩) c : F).n + 1 := rfl
theorem p13 : 18446744073709551616 * 18446744073709551616 + 73 - 73 = 340282366920938463463374607431768211456 := rfl
theorem p14 : (mkF 18446744073709551617).f 18446744073709551617 0 = 340282366920938463500268095579187314689 := rfl
theorem p15 (x : F) : ∀ m : Nat, x.g (m + 83) = x.g (Nat.succ (m + 82)) := fun _ => rfl
theorem p16 (x : F × F) : (x.1.f 1 2, x.2.g 3) = ((x.1, x.2).1.f 1 2, (x.1, x.2).2.g 3) := rfl

partial def nlits (e : Expr) : Nat := match e with
  | .lit (.natVal _) => 1 | .app f a => nlits f + nlits a | .lam _ t b _ | .forallE _ t b _ => nlits t + nlits b
  | .letE _ t v b _ => nlits t + nlits v + nlits b | .proj _ _ b => nlits b + 1 | .mdata _ b => nlits b | _ => 0
/-- Change the k-th literal or projection index (one place only). -/
partial def mut1 (d : Int) (e : Expr) : StateM Nat Expr := do match e with
  | .lit (.natVal n) => let k ← get; set (k - 1); if k == 1 then return .lit (.natVal ((n : Int) + d).toNat) else return e
  | .app f a => return .app (← mut1 d f) (← mut1 d a)
  | .lam n t b i => return .lam n (← mut1 d t) (← mut1 d b) i
  | .forallE n t b i => return .forallE n (← mut1 d t) (← mut1 d b) i
  | .letE n t v b i => return .letE n (← mut1 d t) (← mut1 d v) (← mut1 d b) i
  | .proj s i b => let k ← get; set (k - 1); let b' ← mut1 d b; return .proj s (if k == 1 then (i + 1) % 3 else i) b'
  | .mdata _ b => mut1 d b
  | _ => return e
/-- Unfold the projection functions so that real projection nodes stand at the heads. -/
def pj (e : Expr) : Expr := e.replace fun
  | .app (.const ``F.f _) x => some (.proj ``F 0 (x.replace fun | .app (.const ``G.a _) y => some (.proj ``G 0 y) | _ => none))
  | .app (.const ``F.g _) x => some (.proj ``F 1 x)
  | .app (.const ``F.n _) x => some (.proj ``F 2 x)
  | _ => none
run_meta do
  let mut k := 0
  for t in [``p1, ``p2, ``p3, ``p4, ``p5, ``p6, ``p7, ``p8, ``p9, ``p10, ``p11, ``p12, ``p13, ``p14, ``p15, ``p16] do
    let some (.thmInfo c) := (← getEnv).find? t | throwError "no theorem {t}"
    for raw in [false, true] do
      let ty := if raw then pj c.type else c.type
      let vl := if raw then pj c.value else c.value
      let N := nlits ty
      for j in [0:N+1] do
        for d in [(1 : Int), -1, 18446744073709551616] do
          if j == 0 && d != 1 then continue
          let ty' := (mut1 d ty).run' (if j == 0 then 1000000 else j) |> Id.run
          for inV in [false, true] do
            let vl' := if inV then (mut1 d vl).run' (if j == 0 then 1000000 else j) |> Id.run else vl
            if inV && nlits vl < j then continue
            let n := Name.mkSimple s!"m{k}"; k := k + 1
            let dl := Declaration.thmDecl { name := n, levelParams := c.levelParams, type := ty', value := vl' }
            let ok := match (← getEnv).addDeclCore 0 10000 dl none with | .ok _ => "accepted" | .error _ => "rejected"
            IO.println s!"M {n} {ok} {t} {raw} {j} {d} {inV}"
            match (← getEnv).addDeclCore 0 10000 dl none (doCheck := false) with
            | .ok e => setEnv e
            | .error _ => throwError "not added"
