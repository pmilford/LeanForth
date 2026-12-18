-- A converter wrong text (review of converter batch 1i; tests/convert/check_convert_hand.py):
-- replace h states a + 0 = 1, which does not close a + 0 = 2.
-- Pinned Lean refuses it (Type mismatch); bin/leanforth check must refuse its conversion too.
theorem hand_replace_wrong (a : Nat) (h : a = 1) : a + 0 = 2 := by
  replace h : a + 0 = 1 := h
  exact h
