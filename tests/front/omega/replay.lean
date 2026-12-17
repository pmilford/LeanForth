-- Pinned Lean's side of the omega helper replay (batch O1; tests/front/omega/replay.py): every
-- theorem of Init whose value applies Lean.Omega.Constraint.not_sat'_of_isImpossible (the
-- helper theorems omega wrote, each `∀ hyps, False`), in name order; for each, its binders
-- introduced (forallTelescope), omega run on all of them with the default configuration
-- (Frontend.lean:672, `omega`), and the proof closed over the hypotheses it uses
-- (Closure.mkValueTypeClosure with zetaDelta, as mkAuxTheorem): "NAME same" when that type
-- and value are the helper's (Expr ==), else "NAME digest T V", T and V the digests of the
-- closure's type and value (below), or "NAME stop MESSAGE" when omega fails. The replay sees
-- only the hypotheses the helper kept: Closure dropped those omega read in the original
-- context and did not use, and those can change the atoms' order and the contradiction found,
-- so a replay may differ from the helper; LeanForth's replay (replay.fs) is compared with this
-- one, by the same digest.
-- The digest: FNV-1a over 64 bits, bottom up with a memo (a term's tree can be exponentially
-- larger than its graph): a leaf's is that of its text as sx prints it (#i, Name.{levels},
-- Sort l, a literal), an inner node's mixes a letter (a app, l lam, p pi, L let, N let-nd,
-- j proj with the structure's name and index) with its children's digests, mdata skipped:
-- equal for terms that are == (binder names and kinds ignored), a 64-bit hash otherwise.
import Lean
open Lean Meta Elab Tactic Omega

-- A level as elab-dump.fs's .lv prints it: a number, a parameter's name, (succ L), (max L M),
-- (imax L M), ?l for a metavariable.
partial def pl (l : Level) : String := match l.toNat with
  | some n => toString n
  | none => match l with
    | .param n => n.toString
    | .succ a => s!"(succ {pl a})"
    | .max a b => s!"(max {pl a} {pl b})"
    | .imax a b => s!"(imax {pl a} {pl b})"
    | _ => "?l"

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
        && (← forallTelescope ci.type fun _ b => pure (b.isConstOf ``False))
      then out := out.push (n, ci)   -- omega's helpers: ∀ hyps, False (not a theorem using one)
  return out.qsort (fun a b => a.1.toString < b.1.toString)

def fnv (h x : UInt64) : UInt64 := (h ^^^ x) * 1099511628211
def fnvText (h : UInt64) (s : String) : UInt64 := s.toUTF8.foldl (fun h b => fnv h b.toUInt64) h
def fnv0 : UInt64 := 14695981039346656037

partial def dig (e : Expr) : StateT (Std.HashMap Expr UInt64) MetaM UInt64 := do
  if let some d := (← get).get? e then return d
  let node (c : String) (ds : List UInt64) : UInt64 := ds.foldl fnv (fnvText fnv0 c)
  let d ← match e with
    | .mdata _ x => dig x
    | .app f a => return node "a" [← dig f, ← dig a]
    | .lam _ t b _ => return node "l" [← dig t, ← dig b]
    | .forallE _ t b _ => return node "p" [← dig t, ← dig b]
    | .letE _ t v b nd => return node (if nd then "N" else "L") [← dig t, ← dig v, ← dig b]
    | .proj s i x => return node s!"j{s} {i}" [← dig x]
    | _ => return fnvText fnv0 (← sx e)
  modify (·.insert e d)
  return d

def hex (d : UInt64) : String :=
  let s := String.ofList (Nat.toDigits 16 d.toNat)
  "".pushn '0' (16 - s.length) ++ s

def replay (n : Name) (ci : ConstantInfo) : MetaM String := do
  try
    forallTelescope ci.type fun xs body => do
      let g ← mkFreshExprSyntheticOpaqueMVar body
      omega xs.toList g.mvarId! {}
      let prf ← instantiateMVars g
      let r ← Closure.mkValueTypeClosure body prf true
      -- a theorem's value is read with allowOpaque (ConstantInfo.value! panics otherwise)
      if r.type == ci.type && r.value == ci.value! (allowOpaque := true) then
        return s!"{n} same"
      let (t, v) ← (do return (← dig r.type, ← dig r.value)).run' {}
      return s!"{n} digest {hex t} {hex v}"
  catch e => return s!"{n} stop {(← e.toMessageData.toString).replace "\n" " "}"

-- A sample (replay.py takes the same): OMEGA_REPLAY_EVERY=k every k-th helper from the first,
-- then OMEGA_REPLAY_LIMIT=n the first n of those.
def envNat (v : String) (d : Nat) : IO Nat := return ((← IO.getEnv v).bind String.toNat?).getD d

#eval show MetaM Unit from do
  let every := max 1 (← envNat "OMEGA_REPLAY_EVERY" 1)
  let all := (← helpers).toList.zipIdx.filter (·.2 % every == 0)
  for ((n, ci), _) in all.take (← envNat "OMEGA_REPLAY_LIMIT" 1000000) do
    IO.println (← withCurrHeartbeats (replay n ci))   -- each its own heartbeats, as omega had
