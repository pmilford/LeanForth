import Lean
/-! Recursion on computed numbers: with every computed number a term of its own, the steps doubled at each level (zd8 took
103,261 steps, zi8 143,062). Right theorems; lean_tables.py holds the most steps each may take. -/
set_option Elab.async false
open Lean
def K (_ : Nat) : Nat := 0
def d (f : Nat) (n : Nat) : Nat := Nat.rec (motive := fun _ => Nat → Nat) (fun n => n) (fun _ r n => cond (Nat.beq n 0) 1 (r (n - 1))) f n
def i (f : Nat) (n : Nat) : Nat := Nat.rec (motive := fun _ => Nat → Nat) (fun n => n) (fun _ r n => if n = 0 then 1 else (r (n - 1))) f n
theorem zd6 : K (d 6 11) = K (d 6 12) := rfl
theorem zd8 : K (d 8 11) = K (d 8 12) := rfl
theorem zi6 : K (i 6 11) = K (i 6 12) := rfl
theorem zi8 : K (i 8 11) = K (i 8 12) := rfl
run_meta do
  for t in [``zd6, ``zd8, ``zi6, ``zi8] do
    let some (.thmInfo c) := (← getEnv).find? t | throwError "no theorem {t}"
    let d := Declaration.thmDecl { name := `again ++ t, levelParams := [], type := c.type, value := c.value }
    let ok := match (← getEnv).addDeclCore 0 10000 d none with | .ok _ => "accepted" | .error _ => "rejected"
    IO.println s!"M {t} {ok}"
