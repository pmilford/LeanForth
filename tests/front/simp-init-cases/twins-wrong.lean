-- The wrong twins of the Init harness's fixed cases: pinned Lean refuses each
-- (unsolved goals ⊢ False), as LeanForth must (error 89).

theorem case_w_u8_eq : (0 : UInt8) = 1 := by simp
theorem case_w_i8_toint : (0 : Int8).toInt = 1 := by simp
-- simp batch 4, P: a perm lemma whose result is not below the term in acLt (`simp` made no
-- progress, error 500).
theorem case_w_u8_and_perm (a b : UInt8) : a &&& b = 0 := by simp only [UInt8.and_comm]
