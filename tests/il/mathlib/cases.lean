/-
The files that tests/il/mathlib-cases.py runs with bin/leanforth run and with pinned Lean (make
test-il-mathlib): each `-- case NAME [FLAG..]` line starts one, a Lean file of its own up to the
next; what LeanForth prints must be, byte for byte, what `lean FILE` prints. Flags: daily (only in
make daily's run); damage=KIND (the module files of the package Qq copied, one .ir of the copy
spoiled: garbage, 7 bytes of text, or truncated to its first 1,000 bytes, where pinned Lean ends
with a segmentation fault); refused (LeanForth's kernel takes no declaration on top of an import
yet). A case with a `-- want: TEXT` line is not compared: its output must hold TEXT (%s the
copy's folder) and end as an error. This file is a list of files, not one that Lean compiles.
-/
-- case batteries-logic
import Batteries.Logic
#check @Function.id_def
#check exists_eq_or_imp
#print axioms proof_irrel_heq
#reduce fun p : Prop => ¬ ¬ p
-- case nat-notation
import Mathlib.Data.Nat.Notation
#check (3 : ℕ)
#check fun n : ℕ => n + 0
#reduce (2 + 3 : ℕ)
#print Nat.add
-- case order-basic
import Mathlib.Order.Basic
#check le_antisymm
#check @lt_of_le_of_ne
#check fun (a b : ℕ) (h : a ≤ b) => le_antisymm h
#print axioms le_antisymm
#print Preorder
#print LE.le.lt_of_ne
#reduce (fun x : ℕ => x + 2) 3
#check no_such_lemma
-- case nat-basic
import Mathlib.Data.Nat.Basic
#check Nat.pos_of_ne_zero
#check @Nat.le_induction
#check ∀ a b : ℕ, a ≤ b → a < b + 1
#print axioms Nat.le_induction
#reduce Nat.succ 4
-- case group-basic
import Mathlib.Algebra.Group.Basic
#check mul_left_cancel
#check @mul_inv_rev
#check fun (G : Type) [Group G] (a b : G) => a * b⁻¹
#check fun (G : Type) [AddGroup G] (a b : G) => a - b
#print Group
#print axioms mul_inv_rev
-- case tactic-ring
import Mathlib.Tactic.Ring
#check add_comm
#check fun (R : Type) [CommRing R] (a b : R) => (a + b) ^ 2
#check @Mathlib.Tactic.Ring.add_pf_zero_add
#print CommSemiring
-- case linarith
import Mathlib.Tactic.Linarith
#check lt_irrefl
#check fun a b : ℤ => a < b
#check @add_lt_add
#print axioms add_lt_add
#print LinearOrder
#reduce (2 : ℤ) + 3
-- case errors
import Mathlib.Order.Basic
#check nope
#check (1 : ℕ) + "a"
#check fun x => x
#print nope
#reduce nope
#check 2 +
#check And.comm
-- case missing-import
import Mathlib.No.Such.Module
#check Nat
-- case logic-function daily
import Mathlib.Logic.Function.Basic
#check Function.Injective.comp
#check @Function.LeftInverse.injective
#print Function.Involutive
#check fun f : ℕ → ℕ => Function.Bijective f
-- case logic-equiv daily
import Mathlib.Logic.Equiv.Basic
#check Equiv.symm_apply_apply
#check ℕ ≃ ℤ
#print Equiv
#reduce (Equiv.refl ℕ) 3
-- case order-lattice daily
import Mathlib.Order.Lattice
#check sup_le_iff
#check fun (α : Type) [Lattice α] (a b c : α) => a ⊔ b ⊓ c
#print Lattice
-- case order-complete daily
import Mathlib.Order.CompleteLattice.Basic
#check iSup_le_iff
#check fun s : ℕ → Set ℕ => ⨆ i, s i
#print axioms iSup_le_iff
-- case set-basic daily
import Mathlib.Data.Set.Basic
#check Set.subset_union_left
#check {n : ℕ | 0 < n}
#check fun s t : Set ℕ => s ∩ tᶜ ⊆ s
#print Set.Subset
-- case finset-basic daily
import Mathlib.Data.Finset.Basic
#check Finset.mem_insert
#check ({1, 2, 3} : Finset ℕ)
#print Finset
-- case bigops daily
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
#check Finset.sum_comm
#check fun f : ℕ → ℕ => ∑ i ∈ Finset.range 3, f i
-- case int-basic daily
import Mathlib.Data.Int.Basic
#check Int.natAbs_mul
#check (-3 : ℤ)
#reduce (5 : ℤ) - 7
-- case rat-basic daily
import Mathlib.Data.Rat.Defs
#check Rat.add_comm
#check (3 / 4 : ℚ)
#print axioms Rat.add_comm
-- case ring-basic daily
import Mathlib.Algebra.Ring.Basic
#check neg_mul
#check fun (R : Type) [Ring R] (a : R) => -a * a
#print Ring
-- case field-basic daily
import Mathlib.Algebra.Field.Basic
#check div_add_div_same
#check fun (K : Type) [Field K] (a b : K) => a / b
-- case ordered-field daily
import Mathlib.Algebra.Order.Field.Basic
#check div_le_div_iff_of_pos
#check @half_pos
-- case norm-num daily
import Mathlib.Tactic.NormNum
#check Mathlib.Meta.NormNum.IsNat
#check (37 : ℕ) * 3 = 111
-- case positivity daily
import Mathlib.Tactic.Positivity
#check fun a : ℤ => 0 ≤ a ^ 2
#print axioms sq_nonneg
-- case norm-num-gcd daily
import Mathlib.Tactic.NormNum.GCD
#check Nat.gcd_comm
#reduce Nat.gcd 12 18
-- case nat-prime daily
import Mathlib.Data.Nat.Prime.Basic
#check Nat.exists_infinite_primes
#check Nat.Prime 7
#print Nat.Prime
-- case category daily
import Mathlib.CategoryTheory.Functor.Basic
#check CategoryTheory.Functor.map_comp
#check fun (C D : Type) [CategoryTheory.Category C] [CategoryTheory.Category D] =>
  CategoryTheory.Functor C D
#print CategoryTheory.Functor
-- case topology daily
import Mathlib.Topology.Basic
#check isOpen_iUnion
#check fun (X : Type) [TopologicalSpace X] (s : Set X) => IsOpen s
#print TopologicalSpace
-- case linear-algebra daily
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Data.Rat.Defs
#check LinearMap.map_smul
#check fun (V : Type) [AddCommGroup V] [Module ℚ V] => V →ₗ[ℚ] V
-- case polynomial daily
import Mathlib.Algebra.Polynomial.Basic
#check Polynomial.X
open Polynomial in
#check fun (R : Type) [CommRing R] => (X ^ 2 + C (1 : R) : R[X])
-- case real daily
import Mathlib.Data.Real.Basic
#check Real.add_lt_add_iff_left
#check (2 : ℝ)
#print axioms Real.instAdd
-- case package-damaged damage=garbage
import Qq
#check Qq.Quoted
-- case package-truncated damage=truncated
import Qq
-- want: failed to read '%s/Qq/Typ.ir': malformed region: an object runs past the end of the file
-- case kernel-theorem refused
import Mathlib.Order.Basic
theorem t (a b : ℕ) (h : a ≤ b) : a ≤ b := h
-- want: (kernel) LeanForth: the constant 'Nat' was not checked by LeanForth's kernel
-- case kernel-def refused
import Mathlib.Order.Basic
def f (n : ℕ) : ℕ := n + 1
-- want: (kernel) LeanForth: the constant 'Nat' was not checked by LeanForth's kernel
