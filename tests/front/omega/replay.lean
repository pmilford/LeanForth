-- Pinned Lean's side of the omega helper replay (batch O1; tests/front/omega/replay.py): every
-- theorem of Init whose value applies Lean.Omega.Constraint.not_sat'_of_isImpossible (the
-- helper theorems omega wrote, each `∀ hyps, False`), in name order; for each, its binders
-- introduced (forallTelescope), omega run on all of them with the default configuration
-- (Frontend.lean:672, `omega`), and the proof closed over the hypotheses it uses
-- (Closure.mkValueTypeClosure with zetaDelta, as mkAuxTheorem): "NAME same" when that type
-- and value are the helper's (Expr ==), else "NAME type SX" and "NAME value SX" (the tactic
-- twins' printer), or "NAME stop MESSAGE" when omega fails. The replay sees only the
-- hypotheses the helper kept (Closure drops those omega read and did not use), so a helper's
-- replay may differ from the helper; LeanForth's replay is compared with this one.
import Lean
open Lean Meta Elab Tactic Omega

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

def inInit (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some i => (`Init).isPrefixOf env.header.moduleNames[i.toNat]!
  | none => false

def helpers : MetaM (Array (Name × ConstantInfo)) := do
  let env ← getEnv
  let mut out := #[]
  for (n, ci) in env.constants.map₁.toList do
    if let .thmInfo t := ci then
      if inInit env n && (t.value.find? (·.isConstOf ``Constraint.not_sat'_of_isImpossible)).isSome
      then out := out.push (n, ci)
  return out.qsort (fun a b => a.1.toString < b.1.toString)

def replay (n : Name) (ci : ConstantInfo) : MetaM String := do
  try
    forallTelescope ci.type fun xs body => do
      let g ← mkFreshExprSyntheticOpaqueMVar body
      omega xs.toList g.mvarId! {}
      let prf ← instantiateMVars g
      let r ← Closure.mkValueTypeClosure body prf true
      if r.type == ci.type && r.value == ci.value! then return s!"{n} same"
      return s!"{n} type {← sx r.type}\n{n} value {← sx r.value}"
  catch e => return s!"{n} stop {(← e.toMessageData.toString).replace "\n" " "}"

#eval show MetaM Unit from do
  for (n, ci) in ← helpers do
    IO.println (← replay n ci)
