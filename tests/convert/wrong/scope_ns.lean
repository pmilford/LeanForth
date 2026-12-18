-- A converter wrong text (review of converter batch 1i; tests/convert/check_convert_hand.py):
-- the scope's and_left_comm is the root one, fixed at the attribute, not Bool.and_left_comm of the namespace the theorem is in (review H1).
-- Pinned Lean refuses it (`simp` made no progress); bin/leanforth check must refuse its conversion too.
section
attribute [local simp] and_left_comm
namespace Bool
theorem hand_scope_ns_wrong (x y z : Bool) : (x && (y && z)) = (y && (x && z)) := by
  simp
end Bool
end
