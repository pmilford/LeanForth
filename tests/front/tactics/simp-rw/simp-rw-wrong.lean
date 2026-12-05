-- Pinned Lean refuses each wrong twin of tests/front/tactics/simp-rw/ (w-*.lf, plan row
-- 9.4.8z19, simp family slice 3c: simp_rw) with the message its LeanForth twin prints
-- (tactic_check.py --lean compares them). simp_rw is Mathlib's, copied as in simp-rw.lean.
import Lean
open Lean Meta Elab Tactic
open Parser.Tactic (optConfig rwRuleSeq location getConfigItems)

def withSimpRWRulesSeq (rwRulesSeqStx : Syntax)
    (x : (symm : Bool) → (term : Syntax) → TacticM Unit) : TacticM Unit := do
  let lbrak := rwRulesSeqStx[0]
  let rules := rwRulesSeqStx[1].getArgs
  -- show initial state up to (incl.) `[`
  withTacticInfoContext lbrak (pure ())
  let numRules := (rules.size + 1) / 2
  for i in [:numRules] do
    let rule := rules[i * 2]!
    let sep  := rules.getD (i * 2 + 1) Syntax.missing
    -- show rule state up to (incl.) next `,`
    withTacticInfoContext (mkNullNode #[rule, sep]) do
      -- show errors on rule
      withRef rule do
        let symm := !rule[0].isNone
        let term := rule[1]
        -- let processId (id : Syntax) : TacticM Unit := do
        x symm term

elab s:"simp_rw " cfg:optConfig rws:rwRuleSeq g:(location)? : tactic => focus do
  evalTactic (← `(tactic| simp%$s $[$(getConfigItems cfg)]* (failIfUnchanged := false) only $(g)?))
  withSimpRWRulesSeq rws fun symm term => do
    evalTactic (← match term with
    | `(term| $e:term) =>
      if symm then
        `(tactic| simp%$e $cfg only [← $e:term] $g ?)
      else
        `(tactic| simp%$e $cfg only [$e:term] $g ?))

set_option linter.unusedVariables false
-- and_true does not fire on q: that rule's simp only makes no progress (500).
theorem w_no_fire (p q : Prop) (h : q) : q := by
  simp_rw [and_true]
  exact h
-- In order, h1 finds no q in p (500), where simp only [h1, h2] would rewrite p to r.
theorem w_order (p q r : Prop) (h1 : q = r) (h2 : p = q) (hr : r) : p := by
  simp_rw [h1, h2]
  exact hr
-- The first simp only closes a = a: no goal is left for the rule (90).
theorem w_closed (a : Nat) : a = a := by
  simp_rw [Nat.add_zero]
-- at h: and_true does not fire on h's q (500).
theorem w_at (p q : Prop) (h : q) : q := by
  simp_rw [and_true] at h
  exact h
