module

/-! A module with one of many things. -/
public section

/-- A tree. -/
inductive Tree (α : Type u) where
  | leaf
  | node (l : Tree α) (x : α) (r : Tree α)
  deriving Repr, BEq

namespace Tree
@[simp] def size : Tree α → Nat
  | leaf => 0
  | node l _ r => l.size + r.size + 1

def mirror : Tree α → Tree α
  | leaf => leaf
  | node l x r => node r.mirror x l.mirror

theorem mirror_size (t : Tree α) : t.mirror.size = t.size := by
  induction t with
  | leaf => rfl
  | node l x r ihl ihr => simp [mirror, ihl, ihr, Nat.add_comm]
end Tree

structure Point where
  x : Nat := 0
  y : Nat
  deriving DecidableEq

class Shape (α : Type) where
  area : α → Nat

instance : Shape Point := ⟨fun p => p.x * p.y⟩
notation "‖" p "‖" => Shape.area p
macro "answer" : term => `(42)
def big : Nat := 340282366920938463463374607431768211456 + answer
example (p : Point) : ‖p‖ = p.x * p.y := rfl
end
private theorem inner (a b : Nat) (h : a ≤ b) : a < b + 1 := by omega
