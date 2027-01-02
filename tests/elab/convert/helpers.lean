import Lean
open Lean Meta

/-- A sum. -/
def total (l : List Nat) : Nat := go l 0
where
  /-- With what was summed. -/
  go : List Nat → Nat → Nat
    | [], n => n
    | x :: xs, n => go xs (n + x)

def countdown (n : Nat) : List Nat := go n
where go (n : Nat) : List Nat := if n = 0 then [] else n :: go (n - 1)
  termination_by n
  decreasing_by omega

def two : Nat → Nat
  | 0 => first 1
  | n => second n
where
  first (n : Nat) : Nat := n + 1
  @[inline] second k := first k + 1

def program (n : Nat) : MetaM Nat := do
  let mut s := 0
  for i in [0:n] do s := s + (← step i)
  return s
where
  step (i : Nat) : MetaM Nat := do
    if i == 3 then
      return 0
    let j := i + 1
    return j
  unused : MetaM Unit := do
    let _ ← step 2

theorem byHelper (n : Nat) : n + 0 = n ∧ True := ⟨helper n, trivial⟩
where
  helper (m : Nat) : m + 0 = m := by
    have h : m = m := rfl
    exact h

def three : Nat → Nat
  | 0 => first 1
  | n => first n
where
  @[inline] first (n : Nat) : Nat := n + 1
