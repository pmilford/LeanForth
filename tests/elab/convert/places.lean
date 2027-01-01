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
  if n % 2 = 0 then n / 2 else panic! "odd"

theorem third_short : third [1, 2] = 0 := rfl

/-! A panic that is a function, before its argument; and one in a function by `termination_by`, whose `eq_def` holds position notes too. -/
def applied (n : Nat) : Nat := (panic! "none" : Nat → Nat) n

def summed (a : Array Nat) (i : Nat) : Nat :=
  if h : i < a.size then summed a (i + 1) + a[i] else panic! "end"
termination_by a.size - i

-- A panic in what stays Lean text.
def kept (x : Option Nat) : Nat := if let some y := x then y else panic! "kept"
