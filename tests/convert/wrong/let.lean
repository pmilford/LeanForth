-- A converter wrong text (review of converter batch 1i; tests/convert/check_convert_hand.py):
-- let b := 2, then a = b does not close a = 3.
-- Pinned Lean refuses it (Type mismatch); bin/leanforth check must refuse its conversion too.
theorem hand_let_wrong (a : Nat) (h : a = 2) : a = 3 := by
  let b : Nat := 2
  have hb : a = b := h
  exact hb
