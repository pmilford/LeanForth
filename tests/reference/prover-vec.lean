-- Source of tests/front/vec-slice.ndjson (prover batch A; the commands are in
-- docs/development/TESTING_STRATEGY.md, "Test exports cut from Init"): two
-- indexed families of types, whose constructors' noConfusion take index
-- equations (an Eq; for Tri also an HEq) and their equation as an HEq
-- (mkNoConfusion's heq_of_eq), the theorems whose closure holds what cases on
-- them needs, and an eliminator shape for meta-tactic/elim.fs's
-- addImplicitTargets: an implicit target that no explicit target's type names.
universe u
inductive Vec (α : Type u) : Nat → Type u where
  | nil : Vec α 0
  | cons {n : Nat} : α → Vec α n → Vec α (n + 1)
inductive Tri : (n : Nat) → Vec Nat n → Type where
  | mk {n : Nat} (v : Vec Nat n) (x z : Nat) : Tri (n + 1) (Vec.cons x v)
theorem Vec.cons_head_aux {α : Type} {n : Nat} (a b : α) (v w : Vec α n)
    (h : Vec.cons a v = Vec.cons b w) : a = b := by
  cases h
  rfl
theorem Tri.mk_aux {n : Nat} (v : Vec Nat n) (x y z : Nat) (h : Tri.mk v x y = Tri.mk v x z) :
    y = z := by
  cases h
  rfl
theorem Vec.elimFree {motive : Nat → Nat → Prop} {m : Nat} (n : Nat) (h : motive m n) :
    motive m n := h
