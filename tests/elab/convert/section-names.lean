/-! Names of `variable` that are functions of the library or of the file too. -/
def dbl (n : Nat) : Nat := n + n
section
variable (dbl : Nat → Nat) {succ : Nat → Nat}
theorem of_variable (h : dbl 5 = succ 7) : dbl 5 = succ 7 := h
namespace Inner.Deep
variable (pred : Nat → Nat)
theorem of_both (h : dbl 5 = pred 7) : dbl 5 = pred 7 := h
end Deep
theorem of_function : Nat.pred 5 + _root_.dbl 1 = 6 := rfl
end Inner
end
theorem of_file : dbl 5 = 10 := rfl
variable (dbl : Nat → Nat) in
theorem of_one_command (h : dbl 5 = 7) : dbl 5 = 7 := h
theorem of_file_again : dbl 5 = 10 := rfl
def first (x : Option (List Nat)) : List Nat := match x with
  | some (y : List Nat) => (y : List Nat)
  | none => []
-- a universe and an earlier variable of one name
universe u
variable {u : Nat}
def named {α : Type u} (a : α) (_ : u = 0) : α := a
