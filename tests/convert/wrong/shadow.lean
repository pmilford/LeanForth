-- A converter wrong text (review of converter batch 1i; tests/convert/check_convert_hand.py):
-- the scope's and_left_comm is the root constant, not the binder of that name, which would close the goal (review H1).
-- Pinned Lean refuses it (`simp` made no progress); bin/leanforth check must refuse its conversion too.
section
attribute [local simp] and_left_comm
theorem hand_shadow_wrong (x : Nat) (and_left_comm : x = 1) : x = 1 := by
  simp
end
