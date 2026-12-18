-- A converter wrong text (review of converter batch 1i; tests/convert/check_convert_hand.py):
-- simpa using h, where h simplifies to b = a, not to the goal b = a + 1.
-- Pinned Lean refuses it (Type mismatch: After simplification); bin/leanforth check must refuse its conversion too.
theorem hand_simpa_wrong (a b : Nat) (h : a + 0 = b) : b = a + 1 := by
  simpa using h
