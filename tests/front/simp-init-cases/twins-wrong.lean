-- The wrong twins of the Init harness's fixed cases: pinned Lean refuses each
-- (unsolved goals ⊢ False), as LeanForth must (error 89).

theorem case_w_u8_eq : (0 : UInt8) = 1 := by simp
theorem case_w_i8_toint : (0 : Int8).toInt = 1 := by simp
