/-! Panics, whose places Lean writes into the terms. A theorem about them does not see the places. -/
def third (l : List Nat) : Nat :=
  match l with
  | _ :: _ :: c :: _ => c
  | _ => panic! "too short"

def whole (o : Option Nat) : Nat :=
  match o with
  | some n => n
  | none => unreachable!

def half (n : Nat) : Nat :=
  assert! n % 2 = 0
  n / 2

theorem third_short : third [1, 2] = 0 := rfl
