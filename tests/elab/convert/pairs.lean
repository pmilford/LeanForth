def g (x : Nat := 3) : Nat → Nat := (x + ·)
def h := (g) 1
theorem t : (g) 1 = (g) 1 := rfl
syntax:65 term:65 " ⊞ " term:66 : term
macro_rules
  | `($a ⊞ ($b)) => `($a * $b)
  | `($a ⊞ $b) => `($a + $b)
theorem mul (a b : Nat) : a ⊞ (b) = a ⊞ (b) := rfl
def k (f : Nat → Nat) : Nat := (f) (2)
def k2 : Nat := k fun x => x + 1
def k3 : Nat := k (fun x ↦ x + 1)
def k4 : Nat := (k fun x => x) + ((1))
def k5 : Nat := k (fun x => x) + 1
theorem u : ∀ x : Nat, (∀ y : Nat, (x = x)) := fun _ _ => (rfl)
theorem v (l : List Nat) : (l.map (· + 1)).length = l.length := by
  rw [(List.length_map)]
theorem w : (fun x : Nat => (x)) 1 = 1 ∧ (True → (True)) := ⟨rfl, (id)⟩
