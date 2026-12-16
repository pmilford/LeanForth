-- The wrong twins of the Init harness's fixed cases: pinned Lean refuses each
-- (unsolved goals ⊢ False), as LeanForth must (error 89).

theorem case_w_u8_eq : (0 : UInt8) = 1 := by simp
theorem case_w_i8_toint : (0 : Int8).toInt = 1 := by simp
-- simp batch 4, P: a perm lemma whose result is not below the term in acLt (`simp` made no
-- progress, error 500).
theorem case_w_u8_and_perm (a b : UInt8) : a &&& b = 0 := by simp only [UInt8.and_comm]
-- simp batch 4, F (Lean's getFunInfo): under `a ∈ l` and Coeffs.ofList (unsolved goals,
-- error 89).
theorem case_w_mem_range_succ {v1 : Nat} : v1 + 1 ∈ List.range (v1 + 1) := by simp
theorem case_w_coord_eval_0 {v1 : Int} {v2 : List Int} :
    (Lean.Omega.LinearCombo.coordinate 0).eval (Lean.Omega.Coeffs.ofList (v1 :: v2)) = 0 := by
  simp
-- simp batch 5, A: after mkCongrFun's general build, and after the Iff congruence lemma
-- exists_prop_congr (unsolved goals, error 89).
theorem case_w_option_map_id (x y : Option Nat) : Option.map id x = Option.map id y := by simp
theorem case_w_exists_prop_congr {a b : Nat} :
    (∃ _ : a = b, b * 1 = a) ↔ ∃ _ : a = b, b = 0 := by simp
-- simp batch 5, B: Nat.div_ne_zero_iff without its second conjunct and Fin.castAdd_lt's
-- bound changed (unsolved goals, error 89); Int8.le_antisymm's conclusion changed (simpa's
-- type mismatch after simplification, error 517).
theorem case_w_div_ne_zero_iff {v1 v2 : Nat} : v1 / v2 ≠ 0 ↔ v2 ≠ 0 := by simp
theorem case_w_castAdd_lt {v1 : Nat} (v2 : Nat) (v3 : Fin v1) :
    (Fin.castAdd v2 v3).val < v2 := by simp
-- simp batch 6, C: Type mismatch after simplification (error 517).
theorem case_w_i8_le_antisymm {v1 v2 : Int8} : v1 ≤ v2 → v2 ≤ v1 → v2 = v1 := by
  simpa using Int8.le_antisymm_iff.2
-- simp batch 5, C: the GetElem? lookup with another index (unsolved goals, error 89).
theorem case_w_getelem_add_zero (l : List Nat) (i : Nat) : l[i + 0]? = l[i + 1]? := by simp
-- Review of simp batch 5, B1: index 1, so getElem?_pos's side condition is not discharged
-- (`simp` made no progress, error 500).
theorem case_w_getd_cons_zero_only {v1 : Int} {v2 : List Int} : (v1 :: v2)[1]?.getD 0 = v1 := by
  simp only [getElem?_pos, List.length_cons, Nat.zero_lt_succ, List.getElem_cons_zero, Option.getD_some]
-- simp batch 6: a local function under ∃ with the quantifier changed, the cast congruence
-- with another index, `cond` against && (unsolved goals, error 89).
theorem case_w_dep_local {v1 : Sort u} (v2 : v1 → Prop) (v3 : (a : v1) → v2 a → Prop) :
    (¬ ∃ a, ∃ h : v2 a, v3 a h) = ∃ a, ∀ (h : v2 a), ¬ v3 a h := by simp
theorem case_w_ofnatlt_cast (n : Nat) (h : n + 0 < UInt8.size) (h' : n + 1 < UInt8.size) :
    UInt8.ofNatLT (n + 0) h = UInt8.ofNatLT (n + 1) h' := by simp
theorem case_w_cond_or : ∀ (b0 b1 : Bool), cond b0 true b1 = (b0 && b1) := by simp
-- simp batch 6, D1: Nat.reduceLeDiff's v1 ≤ 3 against v1 ≤ 2 (unsolved goals, error 89).
theorem case_w_le_diff {v1 : Nat} : (v1 + 2 ≤ 5 ↔ v1 ≤ 2) := by simp
-- simp batch 7, A: the uncomparable statements made false (decide's error 250; unsolved
-- goals ⊢ False, error 89).
theorem case_w_coe_finrange : List.finRange 1 = [] := by decide
theorem case_w_coe_flatmap_nil {α : Type u} {β : Type v} (f : α → List β) :
    List.flatMap f [] ≠ [] := by simp [List.flatMap]
-- review of simp batch 7, m2: uncomparable types, then Type mismatch at o (LeanForth 131,
-- ensureHasType's coercion step).
theorem case_w_coe_list_option (l : List Nat) (o : Option Nat) : l = o := by simp
-- simp batch 7, B: the explicit-binder arguments in false statements (rfl's error 97;
-- `simp` made no progress, error 500).
theorem case_w_lam_head {α : Type u_1} {a b : α} : [a].head (List.cons_ne_nil a []) = b := by rfl
theorem case_w_lam_foldl {α : Type u_1} {β : Type u_2} {l : List α} {f : β → α → β} {b : β} :
    List.foldl f b l = List.foldr (fun x y => f y x) b l := by simp
-- simp batch 7, C: the item '* in a false statement (unsolved goals ⊢ False, error 89).
theorem case_w_star_mul_zero (a b : Int) (h : a = 0) : a * b = 1 := by simp [*]
-- batch 10, item 1b: mkCoe's CoeT search finds no coercion (Lean's type mismatch, errors
-- 222 and 221), and a coercion Lean postpones (131, not ported).
theorem case_w_app_mismatch {a b : Nat} (h : a < b) : b ≤ a := by
  exact Nat.le_of_lt h
theorem case_w_calc_mismatch (a b c : Nat) (h1 : a ≤ b) (h2 : b < c) : a < c := by
  calc a = b ∧ b = c := h1
theorem case_w_coe_postponed {a b c : Nat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  have k := Nat.le_trans h2 h1
  exact k
-- batch 10, item 2: ih takes the generalized h (Type mismatch at exact ih, error 96).
theorem case_w_ind_gen (a b : Nat) (h : a ≤ b) : a + 1 ≤ b + 1 := by
  induction a with
  | zero => exact Nat.succ_le_succ h
  | succ n ih => exact ih
-- batch 11, item 2: h : a < 1 for the a < 0 of ¬a < 0 ("Application type mismatch: The
-- argument h", error 222).
theorem case_w_not_lt_zero_app (a : Nat) (h : a < 1) : False := Nat.not_lt_zero a h
-- batch 12, S1: rfl on a < a, no @[refl] lemma of LT.lt in Init ("Tactic `rfl` failed: No
-- `[refl]` lemma registered for relation", error 529).
theorem case_w_rfl_lt_self (a : Nat) : a < a := by rfl
-- batch 13, expandCoe: i + ↑n and ↑n + i not definitionally equal ("Tactic `rfl` failed",
-- error 97); and no coercion from Int to Nat ("Application type mismatch", error 222).
theorem case_w_coe_comm_rfl (i : Int) (n : Nat) : i + n = n + i := by rfl
theorem case_w_coe_int_to_nat (i : Int) : Nat.succ i = Nat.succ i := by rfl
-- batch 14, coerceMonadLift?'s early return: Bool to Option Nat searched, no coercion found
-- ("Type mismatch", error 221).
theorem case_w_coe_option_bool (o : Option Nat) (b : Bool) : o = b := by rfl
