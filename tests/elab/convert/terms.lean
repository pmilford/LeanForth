import Init.Data.Nat.Basic
structure W where
  n : Nat
  f : Nat → Nat
def w1 : W := { n := 1, f := id }
def w2 : W := { w1 with n := 3 }
def w3 : W := { w1 with
  n := 3
  f x := by
    exact x }
def w4 (n : Nat) : W := { n, f := fun x => x }
def w5 : W := { w1 with }
def d1 (a b : Nat) : Nat := if h : a = b then a else b
def d2 (a b : Nat) : Nat := let x := a + b; x + x
def d3 (a b : Nat) : Nat :=
  let x : Nat := a + b
  let ⟨y, _⟩ := (x, 1)
  x + y
theorem d4 (a : Nat) (h : a = 1) : a = 1 ∧ True :=
  have h2 : a = 1 := h
  have := h2
  ⟨this, show True from trivial⟩
theorem d5 : True ∧ True := ⟨show True by trivial, trivial⟩
def d6 (a : Nat) : Nat := match h : a with | 0 => 1 | n + 1 => n
theorem d7 (a b : Nat) (h : a = b) : b = a := h |>.symm
def d8 : Option Nat → Nat := (·.getD 0)
theorem d9 (a b : Nat) (h : a = b) : b = a := by
  have ⟨h1, _⟩ : a = b ∧ True := ⟨h, trivial⟩
  exact h1.symm
theorem d10 (p : Prop) : p ∨ ¬ p := by classical exact Classical.em p
/-! Commands. -/
@[simp high] theorem c1 (a : Nat) : a + 0 = a := rfl
attribute [-simp] c1
attribute [local simp] c1 Nat.zero_add
open Nat in
/-- With a name of `Nat`. -/
theorem c2 (n : Nat) : 0 < succ n := succ_pos n
set_option autoImplicit true in
variable (z : Nat) in
theorem c3 : z = z := rfl
open Nat (succ_pos zero_add)
open scoped Nat
variable {A : Type} [Inhabited A]
omit [Inhabited A] in
theorem c4 (a : A) : a = a := rfl

/-! A name that Lean makes when it is first used. -/

def halved : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n + 2 => halved n + 1

theorem halved_le (n : Nat) : halved n ≤ n := by
  refine halved.induct (fun n => halved n ≤ n) ?_ ?_ ?_ n
  · simp [halved]
  · simp [halved]
  · intro n h
    simp only [halved]
    omega

/-! Written the same before and after its first use. -/

theorem halved_first (k : Nat) : halved (k + 2) = halved k + 1 := halved.eq_3 k

theorem halved_again (k : Nat) : halved (k + 2) = halved k + 1 := halved.eq_3 k
