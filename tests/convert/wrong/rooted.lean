-- A converter wrong text (re-check of converter batch 1i, H1; tests/convert/check_convert_hand.py):
-- _root_.trivial is the root `trivial : True`, not the file's own P4.trivial of the namespace around.
-- Pinned Lean refuses it (Type mismatch); bin/leanforth check must refuse its conversion too.
theorem P4.trivial : 1 = 1 := by
  rfl
namespace P4
theorem hand_rooted_wrong : 1 = 1 := by
  exact _root_.trivial
end P4
