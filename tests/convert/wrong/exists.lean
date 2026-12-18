-- A converter wrong text (review of converter batch 1i; tests/convert/check_convert_hand.py):
-- exists 1 leaves 1 + 1 = 3, which its trivial does not close.
-- Pinned Lean refuses it (unsolved goals); bin/leanforth check must refuse its conversion too.
theorem hand_exists_wrong : ∃ n : Nat, n + 1 = 3 := by
  exists 1
