-- Pinned Lean's terms of the accepted fixed cases of the Init harness
-- (tests/front/check_simp_init.py, item 5): regenerate lean-terms.txt with
--   cat tests/front/sx-print.lean tests/front/simp-init-cases/twins.lean > WORK/twins.lean
--   LEAN WORK/twins.lean > tests/front/simp-init-cases/lean-terms.txt
-- (LEAN the pinned binary; sx-print.lean, the shared printer, has the imports, batch 10).
-- The wrong twins are in twins-wrong.lean.
set_option linter.unusedVariables false

theorem case_u8_add : (255 : UInt8) + 1 = 0 := by simp
theorem case_u8_lt : (3 : UInt8) < 200 := by simp
theorem case_u8_le_f : ¬ ((200 : UInt8) ≤ 3) := by simp
theorem case_i8_add : (127 : Int8) + 1 = -128 := by simp
theorem case_u8_lit300 : (300 : UInt8) = 44 := by simp
theorem case_i8_lit200 : (200 : Int8) = -56 := by simp
theorem case_int_bmod : Int.bmod 7 4 = -1 := by simp
theorem case_isize_toint : (5 : ISize).toInt = 5 := by simp
theorem case_u8_and_perm (a b : UInt8) : b &&& a = a &&& b := by simp only [UInt8.and_comm]
theorem case_u16_or_perm (a b : UInt16) : ~~~a ||| (b ||| a) = (a ||| b) ||| ~~~a := by
  simp only [UInt16.or_comm]
-- simp batch 4, F (Lean's getFunInfo): Init goals under `a ∈ l` and Coeffs.ofList.
theorem case_mem_range_succ {v1 : Nat} : v1 ∈ List.range (v1 + 1) := by simp
theorem case_coord_eval_0 {v1 : Int} {v2 : List Int} :
    (Lean.Omega.LinearCombo.coordinate 0).eval (Lean.Omega.Coeffs.ofList (v1 :: v2)) = v1 := by
  simp
-- simp batch 5, A: mkCongrFun's general build (addExtraArgs) and an Iff congruence lemma.
theorem case_option_map_id (x : Option Nat) : Option.map id x = x := by simp
theorem case_exists_prop_congr {a b : Nat} :
    (∃ _ : a = b, b * 1 = a) ↔ ∃ _ : a = b, b = a := by simp
-- simp batch 5, B: Init's unification hint, isDefEqProjInst, first-order approximation's
-- unfolding.
theorem case_div_ne_zero_iff {v1 v2 : Nat} : v1 / v2 ≠ 0 ↔ v2 ≠ 0 ∧ v2 ≤ v1 := by simp
theorem case_castAdd_lt {v1 : Nat} (v2 : Nat) (v3 : Fin v1) : (Fin.castAdd v2 v3).val < v1 := by
  simp
theorem case_i8_le_antisymm {v1 v2 : Int8} : v1 ≤ v2 → v2 ≤ v1 → v1 = v2 := by
  simpa using Int8.le_antisymm_iff.2
-- simp batch 5, C: a GetElem? lookup (getFunInfo's higher-order out-parameter, compared last
-- by isDefEqArgs).
theorem case_getelem_add_zero (l : List Nat) (i : Nat) : l[i + 0]? = l[i]? := by simp
-- Review of simp batch 5, B1: getElem?_pos's side condition discharged by a nested simp whose
-- proof's type is compared at implicit transparency (List.length's smart unfolding).
theorem case_getd_cons_zero {v1 : Int} {v2 : List Int} : (v1 :: v2)[0]?.getD 0 = v1 := by simp
theorem case_getd_cons_zero_only {v1 : Int} {v2 : List Int} : (v1 :: v2)[0]?.getD 0 = v1 := by
  simp only [getElem?_pos, List.length_cons, Nat.zero_lt_succ, List.getElem_cons_zero, Option.getD_some]
-- simp batch 6: a local function's binder kinds (A1), a cast argument (A2; not supported
-- yet, its terms kept for the day it is) and a rule under two binders (B).
theorem case_dep_local {v1 : Sort u} (v2 : v1 → Prop) (v3 : (a : v1) → v2 a → Prop) :
    (¬ ∃ a, ∃ h : v2 a, v3 a h) = ∀ a (h : v2 a), ¬ v3 a h := by simp
theorem case_ofnatlt_cast (n : Nat) (h : n + 0 < UInt8.size) (h' : n < UInt8.size) :
    UInt8.ofNatLT (n + 0) h = UInt8.ofNatLT n h' := by simp
theorem case_cond_or : ∀ (b0 b1 : Bool), cond b0 true b1 = (b0 || b1) := by simp
-- simp batch 6, D1: Nat.reduceLeDiff (Nat.Simproc.add_le_le).
theorem case_le_diff {v1 : Nat} : (v1 + 2 ≤ 5 ↔ v1 ≤ 3) := by simp
-- simp batch 7, A: statements whose sides' types are uncomparable (hasCoe both ways stuck).
theorem case_coe_finrange : List.finRange 0 = [] := by decide
theorem case_coe_flatmap_nil {α : Type u} {β : Type v} (f : α → List β) :
    List.flatMap f [] = [] := by simp [List.flatMap]
-- simp batch 7, B: arguments whose expected type is a pi of an explicit binder (no implicit
-- lambda).
theorem case_lam_head {α : Type u_1} {a : α} : [a].head (List.cons_ne_nil a []) = a := by rfl
theorem case_lam_foldl {α : Type u_1} {β : Type u_2} {l : List α} {f : β → α → β} {b : β} :
    List.foldl f b l = List.foldr (fun x y => f y x) b l.reverse := by simp
-- simp batch 7, C: the item * as the writer spells it ('*).
theorem case_star_mul_zero (a b : Int) (h : a = 0) : a * b = 0 := by simp [*]
-- batch 10, item 2: induction generalizing the hypotheses that depend on its variable.
theorem case_ind_gen (a b : Nat) (h : a ≤ b) (hb : 0 < b) (h2 : a < b + 1) : a ≤ b := by
  induction a with
  | zero => exact h
  | succ n ih => exact h
theorem case_ind_gen_plain (a b : Nat) (h : a ≤ b) : a ≤ b := by
  induction a <;> exact h
-- batch 11, item 2: a ¬ lemma applied to its proof ($), and one checked against a ¬ type.
theorem case_not_lt_zero_app (a : Nat) (h : a < 0) : False := Nat.not_lt_zero a h
theorem case_lt_irrefl_val (a : Nat) : ¬a < a := Nat.lt_irrefl a
-- batch 12, S1 (the hand proofs' gap 5): rw's closing rfl on ?n < 0 assigns ?n := 0, finds no
-- @[refl] lemma of LT.lt and fails; try undoes it, and exact h gives ?n := a.
theorem case_not_lt_zero_rw (a b c : Nat) (h : a < c - b) (hgt : c < b) : False := by
  apply Nat.not_lt_zero
  rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt hgt)] at h
  exact h
-- batch 13, expandCoe: Nat to Int in binop%, an argument, have, under binders, binrel%, and
-- at two leaves; each ↑n is @Nat.cast Int instNatCastInt n.
theorem case_coe_int_add (i : Int) (n : Nat) : i + n = i + n := by rfl
theorem case_coe_natabs (n : Nat) : Int.natAbs n = n := by rfl
theorem case_coe_have (i : Int) (n : Nat) : i + n = n + i := by
  have k := Int.add_comm i n
  exact k
theorem case_coe_forall : ∀ (i : Int) (n : Nat), i + n = i + n := by
  intro i
  intro n
  rfl
theorem case_coe_hyp (i : Int) (n : Nat) (h : i = n) : i = n := h
theorem case_coe_chain (i : Int) (m n : Nat) : i + m + n = i + m + n := by rfl
theorem case_coe_option (o : Option Nat) (n : Nat) (h : o = n) : o = n := h
theorem case_coe_option_rfl (n : Nat) : some n = n := by rfl
theorem case_coe_outparam (n : outParam Nat) (f : Option Nat → Nat) : f n = f (some n) := by rfl

#eval do
  for n in [`case_u8_add, `case_u8_lt, `case_u8_le_f, `case_i8_add, `case_u8_lit300, `case_i8_lit200, `case_int_bmod, `case_isize_toint,
      `case_u8_and_perm, `case_u16_or_perm, `case_mem_range_succ, `case_coord_eval_0,
      `case_option_map_id, `case_exists_prop_congr, `case_div_ne_zero_iff, `case_castAdd_lt,
      `case_i8_le_antisymm, `case_getelem_add_zero, `case_getd_cons_zero,
      `case_getd_cons_zero_only, `case_dep_local, `case_ofnatlt_cast, `case_cond_or,
      `case_le_diff, `case_coe_finrange, `case_coe_flatmap_nil, `case_lam_head,
      `case_lam_foldl, `case_star_mul_zero, `case_ind_gen, `case_ind_gen_plain,
      `case_not_lt_zero_app, `case_lt_irrefl_val, `case_not_lt_zero_rw, `case_coe_int_add,
      `case_coe_natabs, `case_coe_have, `case_coe_forall, `case_coe_hyp, `case_coe_chain,
      `case_coe_option, `case_coe_option_rfl, `case_coe_outparam] do
    dump n
    dumpHelpers n
