-- A converter wrong text (review of converter batch 1i; tests/convert/check_convert_hand.py):
-- the scope's and_left_comm is the root one, not Bool.and_left_comm of the declaration's prefix (review H1).
-- Pinned Lean refuses it (`simp` made no progress); bin/leanforth check must refuse its conversion too.
attribute [local simp] and_left_comm
theorem Bool.hand_prefix_wrong (x y z : Bool) : (x && (y && z)) = (y && (x && z)) := by
  simp
