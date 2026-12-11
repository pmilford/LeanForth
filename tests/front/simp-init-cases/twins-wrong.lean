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
