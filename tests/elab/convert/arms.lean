import Init.Data.Nat.Basic
def pred' : Nat → Nat
  | 0 => 0
  | n + 1 => n
def both : Nat → Nat → Nat
  | 0, _ | _, 0 => 0
  | a + 1, b + 1 =>
    match a, b with
    | 0, _ => 1
    | a, _ => (fun | 0 => 1 | c => c + b) a
theorem sw {p q : Prop} : p ∧ q → q ∧ p := fun ⟨a, b⟩ => ⟨b, a⟩
theorem sw3 {p q r : Prop} : (p ∧ q) ∧ r → q := fun ⟨⟨_, b⟩, _⟩ => b
theorem sw4 {p q : Prop} : p ∧ q → q ∧ p
  | ⟨a, b⟩ => by
    constructor
    · exact b
    · exact a
instance inh : Inhabited Nat where
  default := 3
instance : Add (Nat × Nat) where
  add x y := (x.1 + y.1, x.2 + y.2)
structure W where
  n : Nat
  f : Nat → Nat
  h : ∀ x, f x = x
def w : W where
  n := 1
  f
    | 0 => 0
    | k + 1 => k + 1
  h x := by
    cases x
    · rfl
    · rfl
def w2 : W where n := 1; f x := x; h (x) := rfl
theorem by_f (a : Nat) : a = a ∧ (∀ b : Nat, b = b) := by
  have h : ∀ b : Nat, b = b
    | 0 => rfl
    | _ + 1 => rfl
  exact ⟨rfl, h⟩
structure Two where
  left : Nat
  right : Nat
def adds (t : Two) : Nat := match t with
  | {left, right} => left + right
def adds2 : Two → Nat
  | { left, right := r } => left + r
def adds3 (t : Two) : Nat := let { left := left, right := r } := t; left + r
def adds4 (p : Option Two) : Option Nat := do
  let {left, right} ← p
  return left + right
def dbl (n : Nat) : Nat := n + n
structure Fs where
  f : Nat → Nat
  g : Nat → Nat
def fs : Fs where
  f dbl := dbl
  g y := dbl y
