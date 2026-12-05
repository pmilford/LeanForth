-- Pinned Lean twins of tests/front/tactics/simp-rw/simp-rw.lf (plan row 9.4.8z19, simp family
-- slice 3c: simp_rw, src/front/tactics/simp-rw.fs): tactic_check.py --lean writes
-- simp-rw.golden from this file's terms, which LeanForth's must equal node for node. Every lemma
-- here is in Init and in tests/front/simp-slice.ndjson.
-- simp_rw is Mathlib's (Mathlib/Tactic/SimpRw.lean); its two definitions are copied below
-- unchanged (only the module and section lines left out) so that this file needs Lean alone.
-- Checked once against the real tactic: the same terms with `import Mathlib.Tactic.SimpRw`
-- over pinned Mathlib's build (2026-12-04).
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
theorem sr_order (p q r : Prop) (h1 : q = r) (h2 : p = q) (hq : q) (hr : r) : p ∧ q := by
  simp_rw [h1, h2]
  exact And.intro hq hr
theorem sr_order_only (p q r : Prop) (h1 : q = r) (h2 : p = q) (hq : q) (hr : r) : p ∧ q := by
  simp only [h1, h2]
  exact And.intro hr hr
theorem sr_binder_target (h : ∀ n : Nat, n = 0 → False) : ∀ n : Nat, n + 0 = 0 → False := by
  simp_rw [Nat.add_zero]
  intro n
  intro hn
  exact h n hn
theorem sr_symm (p q : Prop) (h1 : q = p) (h : q) : p := by
  simp_rw [← h1]
  exact h
theorem sr_at_two (p q r : Prop) (h1 : p = q) (h2 : q = r) (h : p) : r := by
  simp_rw [h1, h2] at h
  exact h
theorem sr_closes (a : Nat) : a + 0 = a := by
  simp_rw [Nat.add_zero]
theorem sr_at_star (p q : Prop) (h1 : p = q) (ha : p) : p := by
  simp_rw [h1] at *
  exact ha
theorem sr_try (p q r : Prop) (h1 : p = q) (h2 : r = p) (hq : q) : p := by
  try simp_rw [h1, h2]
  exact Eq.mpr h1 hq
def pl (l : Level) : String := match l.toNat with
  | some n => toString n
  | none => "?l"

partial def sx : Expr → MetaM String
  | .bvar i => return s!"#{i}"
  | .const n us => return n.toString ++ ".{" ++ String.intercalate "," (us.map pl) ++ "}"
  | .app f a => return s!"(app {← sx f} {← sx a})"
  | .lam _ t b _ => return s!"(lam {← sx t} {← sx b})"
  | .forallE _ t b _ => return s!"(pi {← sx t} {← sx b})"
  | .letE _ t v b nd => return s!"({if nd then "let-nd" else "let"} {← sx t} {← sx v} {← sx b})"
  | .sort l => return "Sort " ++ pl l
  | .lit (.natVal n) => return toString n
  | .mdata _ e => sx e
  | .proj s i e => return s!"(proj {s} {i} {← sx e})"
  | e => return s!"?? {e}"

def dump (n : Name) : MetaM Unit := do
  let some (.thmInfo i) := (← getEnv).find? n | IO.println s!"{n} ??"
  IO.println s!"{n} type {← sx i.type}"
  IO.println s!"{n} value {← sx i.value}"

#eval do
  for n in ([``sr_order, ``sr_order_only, ``sr_binder_target, ``sr_symm,
      ``sr_at_two, ``sr_closes, ``sr_at_star, ``sr_try]
      : List Name) do
    for k in [1, 2, 3] do
      let h := Name.str n s!"_simp_1_{k}"
      if (← getEnv).contains h then dump h
    dump n
