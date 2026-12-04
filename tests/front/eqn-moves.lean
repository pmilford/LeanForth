/-
Pinned Lean's helper-counter moves of the equation calls, for every Init definition a user
can name (the sweep of tests/front/check_eqn_moves.py; review simp-family-2 re-check R1,
plan row 9.4.8z19; docs/programming/ELABORATION_DATA.md, "The moves"). For each definition,
each sequence of calls runs in a fresh environment (the one just after the import, as a
user's file meets it), and the line gives how far the sequence moved the counter of the
_simp_N helpers (auxDeclNGen, CoreM.lean:576-583), or null when it threw:

  E   getEqnsFor? (simp [f], Meta/Tactic/Simp/SimpTheorems.lean:559-590)
  U   getUnfoldEqnFor? (unfold f, Meta/Tactic/Unfold.lean:19-31)
  UE, EU, EE  the two in turn: what a second call realizes depends on what the first put
      on the branch (realizeConst, Meta/Basic.lean:2728-2748)

With SEQUENCES, a file of JSON lines {"seq": [[NAME, "E" or "U"], ...]}, it also measures
each such sequence of calls on several definitions (the brought constants matter only
across definitions: Nat.pow's eq_def brings Nat.pow.match_1's splitter, which Nat.pred's
equations then find on the branch), one line {"seq": ..., "moved": N or null} each.
It measures the counter alone, not the trace nodes scripts/export_simp.lean reads, so that
the data's moves and brings are checked against what they predict.
Usage: PATH=<toolchain>/bin:$PATH lean --run tests/front/eqn-moves.lean [SEQUENCES] > MOVES
-/
import Lean
open Lean Meta

partial def nameParts : Name → Array Json
  | .anonymous => #[]
  | .str p s => (nameParts p).push (Json.str s)
  | .num p k => (nameParts p).push (toJson k)

/-- The definitions a user can name (scripts/export_simp.lean's userDefs). -/
def userDefs (env : Environment) : Array Name :=
  (env.constants.toList.foldl (init := #[]) fun acc (n, ci) =>
    if ci matches .defnInfo _ && !n.isInternal && !isMatcherCore env n then acc.push n else acc)
  |>.qsort (fun a b => Name.cmp a b == .lt)

/-- How far acts, in turn from env0, move the counter; null when one throws. -/
def moved (env0 : Environment) (acts : List (MetaM Unit)) : MetaM Json :=
  withoutModifyingEnv do
    setEnv env0
    let i0 := (← getThe Core.State).auxDeclNGen.idx
    try
      for act in acts do act
      return toJson ((← getThe Core.State).auxDeclNGen.idx - i0)
    catch _ => return Json.null

def call (d : Name) : String → MetaM Unit
  | "E" => discard <| getEqnsFor? d
  | "U" => discard <| getUnfoldEqnFor? d
  | c => throwError "not a call: {c}"

def nameOf (j : Json) : Except String Name := do
  (← j.getArr?).foldlM (init := Name.anonymous) fun n p => match p with
    | .str s => pure (n.str s)
    | .num k => pure (n.num k.mantissa.toNat)
    | _ => throw s!"not a name part: {p}"

/-- A sequence line's calls. -/
def calls (line : Json) : Except String (List (MetaM Unit)) := do
  (← (← line.getObjVal? "seq").getArr?).toList.mapM fun c => do
    let #[n, k] ← c.getArr? | throw s!"not a call: {c}"
    return call (← nameOf n) (← k.getStr?)

def sweep (seqs : Array Json) : MetaM (Array Json) := do
  let env0 ← getEnv
  let mut out := #[]
  for d in userDefs env0 do
    let e := call d "E"
    let u := call d "U"
    let mut fields := [("name", Json.arr (nameParts d))]
    for (key, acts) in [("E", [e]), ("U", [u]), ("UE", [u, e]), ("EU", [e, u]), ("EE", [e, e])] do
      fields := fields ++ [(key, ← moved env0 acts)]
    out := out.push (Json.mkObj fields)
  for s in seqs do
    let acts ← ofExcept (calls s)
    out := out.push (Json.mkObj [("seq", ← ofExcept (s.getObjVal? "seq")), ("moved", ← moved env0 acts)])
  return out

def main (args : List String) : IO UInt32 := do
  let seqs ← match args with
    | [] => pure #[]
    | [path] => (← IO.FS.lines path).filter (!·.isEmpty) |>.mapM (IO.ofExcept ∘ Json.parse)
    | _ => IO.eprintln "usage: lean --run tests/front/eqn-moves.lean [SEQUENCES]"; return 2
  initSearchPath (← findSysroot)
  unsafe enableInitializersExecution
  let env ← importModules #[{ module := `Init }] {} (loadExts := true)
  -- The module export_simp.lean realizes under (its templateModule).
  let env := env.setMainModule `LeanForthEqns
  let ctx : Core.Context := { fileName := "<eqn-moves>", fileMap := default, maxHeartbeats := 0 }
  let (lines, _, _) ← (sweep seqs).toIO ctx { env }
  let out ← IO.getStdout
  for l in lines do out.putStrLn l.compress
  return 0
