-- A converter wrong text (review of converter batch 1i; tests/convert/check_convert_hand.py):
-- next closes the second goal, q, with hp.
-- Pinned Lean refuses it (Type mismatch); bin/leanforth check must refuse its conversion too.
theorem hand_next_wrong (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  constructor
  next => exact hp
  next => exact hp
