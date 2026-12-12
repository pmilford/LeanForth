-- Pinned Lean's errors for the wrong twins of tests/front/tactics/batch-g/w-*.lf (plan row
-- TB2, piece E, slice E1): tactic_check.py --lean checks that each message the LeanForth file
-- must print is Lean's.
import Lean
set_option linter.unusedVariables false

theorem w_tag_intro (a b : Nat) (h : a = b ∧ b = a) : b = a := by
  obtain ⟨hab, hba⟩ := h
  case intro => exact hba
theorem w_hidden_extra (a b c : Nat) (right : c = c) (h : a = b ∧ b = a) : b = a := by
  obtain ⟨hab, _⟩ := h
  rcases b with _ | d
  exact right
  exact right
theorem w_clear_used (a b : Nat) (h : a = b) : a = b := by
  rcases h with -
  exact h
theorem w_order (a b : Nat) (h : a = b ∨ b = a) : b = a ∨ a = b := by
  rcases h with h1 | h2
  exact Or.inl h2
  exact Or.inr h1
theorem w_stale_target (a b : Nat) (h : a = b ∧ b = a) : b = a := by
  obtain ⟨hab, hba⟩ := h
  rcases h with x
  exact hba
theorem w_stale_blank (a b : Nat) (h : a = b ∧ b = a) : b = a := by
  obtain ⟨hab, hba⟩ := h
  obtain _ := h
  obtain x := h
  exact hba
-- x-not-inductive.lf: ¬ (a = b) is a function type, no inductive type (simp batch 7; 136
-- before, when the message's binder kind was unknown).
theorem x_not_inductive (a b : Nat) (h : ¬ a = b) : a = a := by
  rcases h with ⟨x, y⟩
  rfl
