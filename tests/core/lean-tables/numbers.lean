import Lean
/-! Theorems that compute with numbers, and each with one number changed in its statement, or in statement and proof:
to the next, the one before, and the number 2^64 above (the same lowest limb). -/
set_option Elab.async false
open Lean
def i (f : Nat) (n : Nat) : Nat := Nat.rec (motive := fun _ => Nat → Nat) (fun n => n) (fun _ r n => if n = 0 then 1 else (r (n - 1))) f n
def pr (n : Nat) : Nat × Nat := (n + 1, n * 3)
def lt (n : Nat) : Nat := let m := n + 5; let k := m * m; k - m
theorem q1 : i 3 21 = 18 := rfl
theorem q2 : (pr 31).1 + (pr 31).2 = 125 := rfl
theorem q3 : lt 41 = 2070 := rfl
theorem q4 : 18446744073709551615 + 53 = 18446744073709551668 := rfl
theorem q5 : (pr 18446744073709551700).2 % 1000 = 100 := rfl
theorem q6 : (pr (lt 61)).1 = 4291 := rfl
theorem q7 : Nat.gcd (i 2 72) 14 = 14 := rfl
theorem q8 : i 104 11 = i 104 11 := rfl
theorem q9 : (i 5 91, i 5 92).2 = 87 := rfl
theorem k4 : (fun (_ : Nat) => 0) (i 104 11) = (fun (_ : Nat) => 0) (i 104 12) := rfl

/-- Every literal of value v in e becomes w. -/
partial def putLit (v w : Nat) (e : Expr) : Expr :=
  e.replace fun | .lit (.natVal n) => if n == v then some (.lit (.natVal w)) else none | _ => none
partial def lits (e : Expr) (out : Array Nat) : Array Nat :=
  match e with
  | .lit (.natVal n) => if out.contains n then out else out.push n
  | .app f a => lits a (lits f out)
  | .lam _ t b _ | .forallE _ t b _ => lits b (lits t out)
  | .letE _ t v b _ => lits b (lits v (lits t out))
  | .proj _ _ b => lits b out
  | .mdata _ b => lits b out
  | _ => out
def litsOf (e : Expr) : Array Nat := lits e #[]
run_meta do
  let mut k := 0
  for t in [``q1, ``q2, ``q3, ``q4, ``q5, ``q6, ``q7, ``q8, ``q9, ``k4] do
    let some (.thmInfo c) := (← getEnv).find? t | throwError "no theorem {t}"
    let all := #[(0, 0)] ++ (litsOf (mkApp c.type c.value)).flatMap fun v => #[(v, v + 1), (v, v - 1), (v, v + 18446744073709551616)]
    for (v, w) in all do
      for inValue in [false, true] do
        let n := Name.mkSimple s!"m{k}"; k := k + 1
        let d := Declaration.thmDecl { name := n, levelParams := c.levelParams, type := putLit v w c.type, value := if inValue then putLit v w c.value else c.value }
        let ok := match (← getEnv).addDeclCore 0 10000 d none with | .ok _ => "accepted" | .error _ => "rejected"
        IO.println s!"M {n} {ok} {t} {v} {w}"
        match (← getEnv).addDeclCore 0 10000 d none (doCheck := false) with
        | .ok e => setEnv e
        | .error _ => throwError "not added"
