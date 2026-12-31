import Lean
open Lean Meta Elab Term Command Tactic

/-! Commands that say what a piece of syntax means (docs/user/LF_PROGRAMS.md, "Commands that define grammar"). -/

macro "one!" : term => `(1)
/-- Twice a value. -/
macro (name := twice) "twice! " x:term:max : term => `($x + $x)
local macro (priority := high) "exact_all " xs:term,+ : tactic => `(tactic| first $[| exact $xs]*)
macro "with_name " x:ident " in " t:term : term => do
  let y := mkIdent (x.getId ++ `y)
  `(let $y := 1; $t + $y)

elab "try_it" : tactic => do
  let g ← getMainGoal
  g.assumption
elab (name := lengthOf) "length! " s:str : term => return mkNatLit s.getString.length
elab "expected! " s:(ppSpace str)? : term <= type => do
  logInfo m!"{type} {s.isSome}"
  mkDefault type
elab "#say " s:str : command => logInfo s.getString

syntax "pick " term,* : term
macro_rules
  | `(pick) => `(0)
  | `(pick $x) => `($x)
  | `(pick $x, $xs,*) => `($x + pick $xs,*)
syntax (name := byHand) "by_hand " (term)? : term
macro_rules (kind := byHand)
  | `(by_hand) => `(2)
elab_rules : term
  | `(by_hand $t) => do elabTerm t none
syntax "skip_it" : tactic
elab_rules : tactic | `(tactic| skip_it) => pure ()

simproc_decl twoIsOne (1 + _) := fun e => do
  return .done { expr := e }
dsimproc_decl plusNone (HAdd.hAdd _ 0) := fun e => return .done e.appFn!.appArg!
simproc sumIsSame (2 + _) := fun _ => return .continue
simproc ↓ sumBefore (3 + _) := fun _ => return .continue

theorem used (h : 1 + 1 = twice! 1) : 1 + 1 = twice! one! := by try_it
example : (pick 1, 2, 3) = 1 + (2 + 3) := rfl
example : Nat := length! "abc"
#say "said"
