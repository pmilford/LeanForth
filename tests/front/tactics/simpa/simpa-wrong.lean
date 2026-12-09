-- Pinned Lean refuses each wrong twin of tests/front/tactics/simpa/ (w-*.lf, plan row
-- 9.4.8z19, simp family slice 3c: simpa) with the message its LeanForth twin prints
-- (tactic_check.py --lean compares them).
set_option linter.unusedVariables false
-- h simplified (nothing to do) does not fit the target: error 517.
theorem w_mismatch (p q : Prop) (h : p ∧ q) : p := by simpa using h
-- only, without and_true: h stays p ∧ True.
theorem w_only (p : Prop) (h : p ∧ True) : p := by simpa only [] using h
-- Without the rule hq, h stays q.
theorem w_no_rule (p q : Prop) (hq : q = p) (h : q) : p := by simpa using h
-- a + 0 = b and a = b are not the same at reducible transparency.
theorem w_reducible (a b : Nat) (h : a + 0 = b) : a = b := by simpa only [] using h
-- No hypothesis fits the simplified target p: assumption fails.
theorem w_assumption (p q : Prop) (hq : q) : p ∧ True := by simpa
-- this becomes q, which does not close p.
theorem w_this (p q : Prop) (this : q ∧ True) : p := by simpa
-- A term that is no local, simplified to q, against p.
theorem w_term (p q : Prop) (hp : p) (hq : q) : p := by simpa using And.intro hq True.intro
-- Field notation, an application and a projection (simp batch 2, task C), each simplified to
-- a type other than the target's.
theorem w_symm (p q r : Prop) (h : q = r) : p = q := by simpa using h.symm
theorem w_app (p q : Prop) (h : p ↔ q ∧ True) (hp : p) : p ∧ q := by simpa using Iff.mp h hp
theorem w_proj (p q : Prop) (h : q ∧ (p ∧ True)) : p := by simpa using h.1
-- A term that leaves its implicit argument open (logUnassignedAndAbort; LeanForth's text is
-- its own, check.py's HOLE).
theorem w_hole (p : Prop) (h : p ∧ True) : p := by simpa using And.left _
-- hint.lf's wrong twins: each goal printed with binderNameHint resolved, as q.
theorem w_hint_simp (p q r : Prop) (h : p = binderNameHint p p q) (hr : r) : p := by
  simp only [h, hr]
theorem w_hint_rw (p q : Prop) (h : p = binderNameHint p p q) : p := by
  rw [h]
theorem w_hint_simpa (p q r : Prop) (h : p = binderNameHint p p q) (hr : r) : p := by
  simpa only [h] using hr
