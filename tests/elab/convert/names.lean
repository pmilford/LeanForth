import Lean
/-! Names that a pattern binds and a function of the file has too. -/
def dbl (n : Nat) : Nat := 2 * n

def byCases : Option Nat → Nat
  | some dbl => dbl + 1
  | none => dbl 3

def twoOf : Nat → List Nat → Nat
  | dbl + 1, _ :: _ => dbl
  | dbl, [] => dbl + 2
  | _, _ => dbl 1

def applied : Option (Nat → Nat) → Nat
  | some dbl => dbl 5
  | none => dbl 5

def byFun : Option (Nat → Nat) → Nat := fun
  | some dbl => dbl 5
  | none => dbl 5

def byMatch (e : Option (Nat → Nat)) : Nat :=
  match e with
  | some dbl => dbl 5
  | none => dbl 5

def inPair (e : (Nat → Nat) × Nat) : Nat :=
  match e with
  | (dbl, n) => dbl n

def byVar : (Nat → Nat) × Nat → Nat := fun (dbl, n) => dbl n + 1

def byLet (e : (Nat → Nat) × Nat) : Nat :=
  let (dbl, n) := e
  dbl n + dbl 2

def caught (e : Except (Nat → Nat) Nat) : Except (Nat → Nat) Nat := do
  try e catch dbl => return dbl 5 + 1

def unfit (e : Option (Nat → Nat)) : Option Nat := do
  let some dbl := e | return dbl 7
  return dbl 5

def branches (e : Option (Nat → Nat)) : Id Nat := do
  if let some dbl := e then
    return dbl 5
  else if let none := e then
    return dbl 6
  else
    return dbl 7

def acts (e : Option (Nat → Nat)) : Id Nat := do
  match e with
  | some dbl => return dbl 5
  | none => return dbl 6

def recd (n : Nat) : Id Nat := do
  let rec dbl (k : Nat) : Nat := k + 1
  return dbl n

theorem cased (p : Nat → Prop) (h : ∃ dbl : Nat → Nat, p (dbl 1)) : ∃ n, p n := by
  cases h with
  | intro dbl h => exact ⟨dbl 1, h⟩

theorem obtained (p : Nat → Prop) (h : ∃ dbl : Nat → Nat, p (dbl 1)) : ∃ n, p n := by
  obtain ⟨dbl, h⟩ := h
  exact ⟨dbl 1, h⟩

theorem introduced (p : Nat → Prop) : (∃ dbl : Nat → Nat, p (dbl 1)) → ∃ n, p n := by
  intro ⟨dbl, h⟩
  exact ⟨dbl 1, h⟩

theorem matched (p : Nat → Prop) (h : ∃ dbl : Nat → Nat, p (dbl 1)) : ∃ n, p n := by
  match h with
  | ⟨dbl, h⟩ => exact ⟨dbl 1, h⟩

theorem byIntro (p : Nat → Prop) : (∃ dbl : Nat → Nat, p (dbl 1)) → ∃ n, p n := by
  intro
  | ⟨dbl, h⟩ => exact ⟨dbl 1, h⟩

theorem byRintro (p : Nat → Prop) : (∃ dbl : Nat → Nat, p (dbl 1)) → ∃ n, p n := by
  rintro ⟨dbl, h⟩
  exact ⟨dbl 1, h⟩

theorem induced (n : Nat) : dbl n = 2 * n := by
  induction n with
  | zero => rfl
  | succ dbl ih => rfl

theorem had (p : Nat → Prop) (h : ∃ dbl : Nat → Nat, p (dbl 1)) : ∃ n, p n :=
  have ⟨dbl, h⟩ := h
  ⟨dbl 1, h⟩

theorem fixed (n : Nat) : ∃ m, m = n := by
  let dbl := fun x : Nat => x
  exact ⟨dbl n, rfl⟩

theorem again (n : Nat) : dbl n = 2 * n := rfl
