-- A converter wrong text (review of converter batch 1i; tests/convert/check_convert_hand.py):
-- case left closes p with hq.
-- Pinned Lean refuses it (Type mismatch); bin/leanforth check must refuse its conversion too.
theorem hand_case_wrong (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  constructor
  case left => exact hq
  case right => exact hp
