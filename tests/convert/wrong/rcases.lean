-- A converter wrong text (review of converter batch 1i; tests/convert/check_convert_hand.py):
-- rcases's pattern binds hp and hq, then the two are given in the wrong order.
-- Pinned Lean refuses it (Application type mismatch); bin/leanforth check must refuse its conversion too.
theorem hand_rcases_wrong (p q : Prop) (h : p ∧ q) : q ∧ p := by
  rcases h with ⟨hp, hq⟩
  exact And.intro hp hq
