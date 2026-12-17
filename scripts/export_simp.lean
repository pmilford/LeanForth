/-
LeanForth's elaboration-data exporter, its simp part (plan row FE9, slices
SD-a and SD-b of docs/design/TACTIC_SIMP.md; docs/design/SIMP_DATA.md
section 3; docs/programming/ELABORATION_DATA.md, "Format 4"). A development
tool like scripts/export_elab.lean, kept apart from it (plan task SD-b.6)
so that the simp data's later kinds do not change the file whose digest
keys the Mathlib slice's cache (scripts/mathlib-slice.py).
scripts/export-elab.sh runs it for ELAB_FORMAT=4 or 4.1 beside
export_elab.lean and hands both outputs to scripts/export_elab.py.

Usage: lean --run scripts/export_simp.lean [--format=4.2 | --export [--layer-only]
  | --merged-binders [--layer]] MODULE... [-- NAME...]

It imports the modules and writes, on standard output, one JSON object per
line: first {"lean": {"githash": ..., "version": ...}, "modules": [...],
"simp": true} and then these records, as the environment holds them after
the import:

  tag       a theorem with the defeq tag (defeqAttr, Lean/DefEqAttrib.lean:111:
            a theorem Lean holds to be proved by rfl, which simp's rfl flag
            and dsimp read, SimpTheorems.lean:212)
  congr     every @[congr] lemma (congrExtension,
            Meta/Tactic/Simp/SimpCongrTheorems.lean:49): its name, the
            function it is for, its hypotheses' positions among its
            binders, its priority and its rank, its place in its
            function's list (highest priority first, the newest first among
            equal ones, :39-47: the order simp tries)
  realized  (format 4.1) every congruence theorem Lean realized in the
            library, a theorem NAME.congr_simp (Meta/CongrTheorems.lean:
            405-446, made by mkCongrSimpCore? when a module's simp first
            needed it): its name, the function NAME, its kind
            "congr_simp" and its argument kinds as congrKindsExt holds them
            (0 fixed, 1 eq, 2 cast, 3 subsingletonInst: the numbering of
            src/front/congr-thms.fs), which simp's mkCongrSimp? compares
            with the kinds it computes before it uses the theorem
            (Simp/Types.lean:793)

  simp_set, simp_lemma, simp_unfold, simproc  (format 4.1, simp group 4)
            the default simp set (simpExtension) and simproc set
            (simprocExtension): the set and its simproc set; each lemma of
            its pre and post trees with its origin, proof, flags, priority,
            keys and rank (its place in a depth-first walk of its root
            key's trie); each definition it unfolds; each simproc entry
            with its keys, phase, rank and whether it is a dsimproc.
            scripts/export_simp.py finishes them against the export.

A name is a JSON array of its parts, root first, as export_elab.lean
writes it. It stops (exit status 1) on a congruence lemma filed under
another function, a realized constant that is no theorem, one without
argument kinds, or an argument kind mkCongrSimpCore? never makes (heq,
fixedNoParam). It prints records in no particular order; the finisher
sorts them. It reads no file and writes nothing but standard output and
standard error.
-/
import Lean
import LeanExport.Basic

open Lean Meta

/-- A name as the array of its parts, root first. -/
partial def nameParts : Name → Array Json
  | .anonymous => #[]
  | .str p s => (nameParts p).push (Json.str s)
  | .num p k => (nameParts p).push (toJson k)

def nameJson (n : Name) : Json := Json.arr (nameParts n)

def record (kind : String) (fields : List (String × Json)) : Json :=
  Json.mkObj [(kind, Json.mkObj fields)]

/-- Every theorem with the defeq tag. -/
def defeqRecords (env : Environment) : Array Json := Id.run do
  let mut out := #[]
  for (name, _) in env.constants.toList do
    if defeqAttr.hasTag env name then
      out := out.push <| record "tag" [("name", nameJson name), ("tag", Json.str "defeq")]
  return out

/-- The `@[congr]` lemmas, each with its rank: its place in its function's
list, highest priority first and the newest first among equal ones
(SimpCongrTheorems.lean:39-47), the order simp tries them in. -/
def congrRecords (env : Environment) : MetaM (Array Json) := do
  let mut out := #[]
  for (fn, list) in (congrExtension.getState env).lemmas.toList do
    let ts := list.toArray
    for h : rank in [0:ts.size] do
      let t := ts[rank]
      unless t.funName == fn do throwError "congr lemma {t.theoremName}: under another function"
      out := out.push <| record "congr"
        [("name", nameJson t.theoremName), ("fun", nameJson fn), ("hyps", toJson t.hypothesesPos),
         ("priority", toJson t.priority), ("rank", toJson rank)]
  return out

/-- An argument kind as the data writes it; mkCongrSimpCore? makes no other. -/
def kindNumber (name : Name) : CongrArgKind → MetaM Nat
  | .fixed => pure 0
  | .eq => pure 1
  | .cast => pure 2
  | .subsingletonInst => pure 3
  | k => throwError "{name}: argument kind {repr k}"

/-- Every realized NAME.congr_simp of the environment (format 4.1). -/
def realizedRecords (env : Environment) : MetaM (Array Json) := do
  let mut out := #[]
  for (name, info) in env.constants.toList do
    if let .str f s := name then
      if s == congrSimpSuffix then
        unless info matches .thmInfo _ do throwError "{name} is not a theorem"
        let some kinds := congrKindsExt.find? env name | throwError "{name}: no argument kinds"
        let kinds ← kinds.mapM (kindNumber name)
        out := out.push <| record "realized"
          [("name", nameJson name), ("fun", nameJson f), ("kind", Json.str "congr_simp"),
           ("arg_kinds", toJson kinds)]
  return out

/-! ## Format 4.1: the default simp set and its simprocs (simp group 4)

Ported by hand from branch simp-data-tool, commit 84b76124 (export_elab.lean
there), for the default set alone. -/

/-- A key as export_elab.lean's keyJson writes it (that file's digest keys
the Mathlib slice's cache, so it is not imported or changed here). -/
def keyJson : DiscrTree.Key → MetaM Json
  | .star => pure "star"
  | .other => pure "other"
  | .arrow => pure "arrow"
  | .const n a => pure <| Json.mkObj [("const", nameJson n), ("arity", toJson a)]
  | .proj s i a => pure <| Json.mkObj [("proj", nameJson s), ("idx", toJson i), ("arity", toJson a)]
  | .lit (.natVal n) => pure <| Json.mkObj [("lit", Json.str (toString n))]
  | .lit (.strVal s) => pure <| Json.mkObj [("lit_str", Json.str s)]
  | .fvar f _ => throwError "an fvar key {f.name} in a global simp set"

def keysJson (keys : Array DiscrTree.Key) : MetaM Json := do
  return Json.arr (← keys.mapM keyJson)

/-- The values of a trie depth first: a node's own values, then its
children's in their stored order (export_elab.lean's walk, probe p6). -/
partial def trieValues {α} : DiscrTree.Trie α → Array α → Array α
  | .node vs cs, acc => cs.foldl (fun acc (_, c) => trieValues c acc) (acc ++ vs)

/-- Every value of a tree with its root key and its rank, its place in
the depth-first walk of its root key's trie. -/
def rankedValues {α} (t : DiscrTree α) : Array (DiscrTree.Key × Nat × α) := Id.run do
  let mut out := #[]
  for (root, trie) in t.root.toList do
    let values := trieValues trie #[]
    for h : rank in [0:values.size] do
      out := out.push (root, rank, values[rank])
  return out

/-- A lemma of the default set, the value at `rank` under `root` of its
`post` (or pre) tree; it stops on what the format cannot say. -/
def simpRecord (s : SimpTheorems) (post : Bool) (root : DiscrTree.Key) (rank : Nat)
    (t : SimpTheorem) : MetaM Json := do
  let .decl origin _ inv := t.origin
    | throwError "the default simp set: a lemma whose origin is not a declaration"
  unless s.lemmaNames.contains t.origin do
    throwError "simp lemma {origin}: in the tree but not among the set's lemma names"
  unless t.levelParams.isEmpty do throwError "simp lemma {origin}: universe parameters of its own"
  let some proof := t.proof.constName?
    | throwError "simp lemma {origin}: its proof is not a constant"
  unless t.keys[0]? == some root do throwError "simp lemma {origin}: its first key is not its root"
  unless t.post == post do throwError "simp lemma {origin}: in the other phase's tree"
  return record "simp_lemma"
    [("set", nameJson `simp), ("origin", nameJson origin), ("inv", toJson inv),
     ("post", toJson post), ("proof", nameJson proof), ("priority", toJson t.priority),
     ("perm", toJson t.perm), ("rfl", toJson t.rfl), ("backward_rfl", toJson t.backwardRfl),
     ("keys", ← keysJson t.keys), ("rank", toJson rank)]

/-- The default set's records: the set (its simproc set), its lemmas of
both trees and its definitions to unfold. -/
def defaultSetRecords (env : Environment) : MetaM (Array Json) := do
  let s := simpExtension.getState env
  unless s.erased.toList.isEmpty do throwError "the default simp set: erased lemmas"
  let mut out := #[record "simp_set"
    [("name", nameJson `simp), ("simprocs", nameJson (Simp.simpAttrNameToSimprocAttrName `simp))]]
  for (tree, post) in [(s.pre, false), (s.post, true)] do
    for (root, rank, t) in rankedValues tree do
      out := out.push (← simpRecord s post root rank t)
  for n in s.toUnfold.toList do
    out := out.push <| record "simp_unfold" [("set", nameJson `simp), ("name", nameJson n)]
  return out

/-- The default simproc set's entries (simprocExtension, attribute
simprocAttr), each with its declaration's keys, its phase, its rank under
its root key and whether it is a dsimproc (no proof term). -/
def simprocRecords (env : Environment) : MetaM (Array Json) := do
  let s := Simp.simprocExtension.getState env
  unless s.erased.toList.isEmpty do throwError "the default simproc set: erased simprocs"
  let builtin ← Simp.builtinSimprocDeclsRef.get
  let mut out := #[]
  for (tree, post) in [(s.pre, false), (s.post, true)] do
    for (root, rank, e) in rankedValues tree do
      unless e.keys[0]? == some root && e.post == post && s.simprocNames.contains e.declName do
        throwError "simproc {e.declName}: not where the set's tree has it"
      let proofless ← match builtin.procs[e.declName]? with
        | some (.inr _) => pure true
        | some (.inl _) => pure false
        | none => match ((env.find? e.declName).map (·.type) : Option Expr) with
          | some (.const ``Simp.DSimproc _) => pure true
          | some (.const ``Simp.Simproc _) => pure false
          | _ => throwError "simproc {e.declName}: neither a Simproc nor a DSimproc"
      out := out.push <| record "simproc"
        [("name", nameJson e.declName), ("keys", ← keysJson e.keys), ("post", toJson post),
         ("rank", toJson rank), ("dsimproc", toJson proofless)]
  return out

/-! ## Format 4.2: the equation data (simp family, data piece D)

The owner's decision of 2026-12-03 (docs/project/OWNER_DECISIONS.md, "simp
family: equation data, format 4.2 and `by-unfold`"). Lean makes the
equation theorems of a definition and the equations of a matcher on demand,
in the file that first needs them; this part makes pinned Lean realize them
all for the library, as a user's file would, and writes:

  recursive       a definition recExt tags (Meta/RecExt.lean:32)
  eqns            a definition's equation theorems f.eq_N (getEqnsFor?,
                  Meta/Eqns.lean:255) in order, and its f.eq_def as
                  getUnfoldEqnFor? with nonRec false gives it (:312-332):
                  the library's, recursive or not (:316-318, which unfold
                  then rewrites with, Meta/Tactic/Unfold.lean:19-31), else
                  a recursive definition's realized one; none for a
                  non-recursive definition the library holds none for
                  (unfold then uses delta); each with whether it was in
                  the library already (alreadyGenerated?, :225) or Lean
                  realizes it on demand in the user's file (realizeConst,
                  Meta/Basic.lean:2734-2746, which bumps the helper counter);
                  also when getEqnsFor? gives no equations (`some #[]`).
                  With (2026-12-04) eqns_moves and eqns_brings: the
                  constants getEqnsFor? realizes at the caller's level when
                  it runs in a fresh environment (each moves the counter;
                  "Realizations at the caller's level" below), in order,
                  and the others that came with them; unfold_moves and
                  unfold_brings the same for getUnfoldEqnFor?. Left out
                  when not known (the trace and the counter disagree, or
                  a call throws in a fresh environment)
  eqns_left_out  a definition or matcher whose realization threw here, or
                  a definition of no equations and no eq_def whose moves
                  are not known (the reader takes that only with them):
                  its name, so that a user's file answers unsupported
                  rather than "no equations"
  match_eqns      a matcher's equations and splitter (Match.getEquationsFor,
                  Meta/Match/MatchEqs.lean:143), realized here under the
                  private prefix of module LeanForthEqns (:151, mkPrivateName):
                  templates, whose statement and proof a user's file re-makes
                  under its own module's prefix
  ext             an @[ext] lemma (extExtension, Meta/Tactic/Ext.lean:39):
                  its name, priority, keys and rank; data for the next batch
  backward_defeq  a theorem with the backward_defeq tag (DefEqAttrib.lean:86)

and, with --export, the library's export as leanexport writes it (byte for
byte the same lines first: the same constants in the same order) followed
by the realized constants, the default set's _simp_N helpers and the
instances under a private name (not `_sizeOf_inst`) that leanexport leaves
out as internal names (LeanExport/Basic.lean:463-466), each with its
dependencies; --layer-only writes the realized constants, helpers and
instances alone, closed under their dependencies. -/

/-- The module whose private prefix the matchers' templates take. -/
def templateModule : Name := `LeanForthEqns

/-! ### Realizations at the caller's level

realizeConst (Meta/Basic.lean:2728-2748) returns at once for a constant
already on the caller's branch (containsOnBranch); otherwise it opens a
`Meta.realizeConst` trace node named after the constant and realizes it
through Core.wrapAsyncAsSnapshot, whose mkChild moves the caller's
helper counter (auxDeclNGen, CoreM.lean:576-583) by one. The realization
itself runs in a state of its own (realizeAndReport), so the realizations
nested in it move nothing on the caller's side and leave no node there;
their constants come onto the caller's branch with it. -/

/-- The headers of a message's `Meta.realizeConst` trace nodes, in order. -/
partial def realizeNodes : MessageData → Array MessageData
  | .withContext _ m => realizeNodes m
  | .withNamingContext _ m => realizeNodes m
  | .trace data header children =>
      let inner := children.foldl (fun acc c => acc ++ realizeNodes c) #[]
      if data.cls == `Meta.realizeConst then #[header] ++ inner else inner
  | .compose a b => realizeNodes a ++ realizeNodes b
  | .nest _ m => realizeNodes m
  | .group m => realizeNodes m
  | .tagged _ m => realizeNodes m
  | _ => #[]

/-- The constants made in the main module on the branch, in order. -/
def branchNames (env : Environment) : BaseIO (Array Name) := do
  return (← env.getLocalConstantInfos (skipTheoremSubDecls := true)).map (·.name)

/-- What one call puts on the caller's branch: the constants realizeConst
realizes at the caller's level (each moved the counter), in order, and
the others that came with them. -/
structure Moves where
  moves : Array Name
  brings : Array Name

/-- What act realizes at the caller's level when it runs in env0, the
environment just after the import: each `Meta.realizeConst` node, which
must be one of the constants that came and as many as the counter moved;
none when act throws or the two disagree. Every constant that came is
new: realizeConst realizes nothing the library holds (stops otherwise). -/
def callerMoves (env0 : Environment) (act : MetaM Unit) : MetaM (Option Moves) :=
  withoutModifyingEnv do
    setEnv env0
    let before := NameSet.ofArray (← branchNames env0)
    let i0 := (← getThe Core.State).auxDeclNGen.idx
    let old ← getTraces
    modifyTraces fun _ => {}
    let ran ← try withOptions (·.setBool `trace.Meta.realizeConst true) act; pure true
              catch _ => pure false
    let traces ← getTraces
    modifyTraces fun _ => old
    let moved := (← getThe Core.State).auxDeclNGen.idx - i0
    let came := (← branchNames (← getEnv)).filter (!before.contains ·)
    if let some n := came.find? env0.contains then
      throwError "{n}: realized again although the library holds it"
    let heads ← (traces.toArray.foldl (fun acc t => acc ++ realizeNodes t.msg) #[]).mapM (·.toString)
    unless ran && heads.size == moved do return none
    let mut moves := #[]
    for h in heads do
      let [n] := came.toList.filter (toString · == h) | return none
      moves := moves.push n
    return some { moves, brings := came.filter (!moves.contains ·) }

structure DefEqns where
  defn : Name
  eqns : Array Name
  eqnsOnDemand : Bool
  unfold : Option Name
  unfoldOnDemand : Bool
  recursive : Bool
  /-- getEqnsFor?'s and getUnfoldEqnFor?'s moves, each in a fresh
  environment; none when one of them is not known. -/
  moves : Option (Moves × Moves)

structure Realized where
  defs : Array DefEqns := #[]
  recursive : Array Name := #[]
  matchers : Array (Name × Match.MatchEqns) := #[]
  /-- The definitions and matchers whose realization threw (left out). -/
  failed : Array Name := #[]
  defFails : Nat := 0
  matchFails : Nat := 0

def sortNames (ns : Array Name) : Array Name := ns.qsort (fun a b => Name.cmp a b == .lt)

/-- The definitions a user can name (not internal, not matchers), sorted. -/
def userDefs (env : Environment) : Array Name := sortNames <|
  env.constants.toList.foldl (init := #[]) fun acc (n, ci) =>
    if ci matches .defnInfo _ && !n.isInternal && !isMatcherCore env n then acc.push n else acc

def matchers (env : Environment) : Array Name := sortNames <|
  env.constants.toList.foldl (init := #[]) fun acc (n, _) =>
    if isMatcherCore env n then acc.push n else acc

/-- Realizes a definition's equations and its eq_def as a user's unfold
gets it (getUnfoldEqnFor? with nonRec false: the library's, recursive or
not, else a recursive definition's realized), noting which were in the
library before and what each call realizes at the caller's level in a
fresh environment. A record also when getEqnsFor? gives no equations
(`some #[]`, as PEmpty.elim's: its split still realizes a splitter). -/
def realizeDef (env0 : Environment) (withMoves : Bool) (d : Name) :
    MetaM (Option DefEqns × Bool) := do
  let measure (act : MetaM Unit) := if withMoves then callerMoves env0 act else pure none
  let eqnMoves ← measure (discard <| getEqnsFor? d)
  let unfoldMoves ← measure (discard <| getUnfoldEqnFor? d)
  let eqns? ← getEqnsFor? d
  let eqns := eqns?.getD #[]
  let recursive ← isRecursiveDefinition d
  let unfold ← getUnfoldEqnFor? d
  if eqns?.isNone && unfold.isNone then return (none, recursive)
  let moves : Option (Moves × Moves) := do return (← eqnMoves, ← unfoldMoves)
  -- `some #[]` with no eq_def is read only with its moves (the Forth reader's
  -- eqd-some?): without them, the data leaves the definition out (eqns_left_out)
  if withMoves && eqns.isEmpty && unfold.isNone && moves.isNone then
    throwError "{d}: no equations, no eq_def and its moves not known"
  let onDemand (n : Name) := !env0.contains n
  return (some { defn := d, eqns, eqnsOnDemand := eqns[0]?.any onDemand,
                 unfold, unfoldOnDemand := unfold.any onDemand, recursive, moves }, recursive)

/-- Every definition and matcher realized; withMoves: each definition's
moves measured too (the data's, not the export's). -/
def realizeAll (withMoves : Bool) : MetaM Realized := do
  let env0 ← getEnv
  let mut r : Realized := {}
  for d in userDefs env0 do
    try
      let (e?, recursive) ← realizeDef env0 withMoves d
      if recursive then r := { r with recursive := r.recursive.push d }
      if let some e := e? then r := { r with defs := r.defs.push e }
    catch _ => r := { r with defFails := r.defFails + 1, failed := r.failed.push d }
  for m in matchers env0 do
    try r := { r with matchers := r.matchers.push (m, ← Match.getEquationsFor m) }
    catch _ => r := { r with matchFails := r.matchFails + 1, failed := r.failed.push m }
  return r

def namesJson (ns : Array Name) : Json := Json.arr (ns.map nameJson)

/-- The moves' members of an eqns record, none when they are not known. -/
def movesMembers : Option (Moves × Moves) → List (String × Json)
  | none => []
  | some (e, u) => [("eqns_moves", namesJson e.moves), ("eqns_brings", namesJson e.brings),
                    ("unfold_moves", namesJson u.moves), ("unfold_brings", namesJson u.brings)]

def realizedRecords42 (r : Realized) : Array Json :=
  r.recursive.map (fun d => record "recursive" [("name", nameJson d)])
  ++ r.defs.map (fun e => record "eqns" <|
      [("name", nameJson e.defn), ("eqns", namesJson e.eqns), ("on_demand", toJson e.eqnsOnDemand),
       ("unfold", (e.unfold.map nameJson).getD Json.null), ("unfold_on_demand", toJson e.unfoldOnDemand)]
      ++ movesMembers e.moves)
  ++ r.matchers.map (fun (m, me) => record "match_eqns"
      [("matcher", nameJson m), ("eqns", namesJson me.eqnNames), ("splitter", nameJson me.splitterName),
       ("module", nameJson templateModule)])
  ++ r.failed.map (fun d => record "eqns_left_out" [("name", nameJson d)])

def extRecords (env : Environment) : MetaM (Array Json) := do
  let s := Ext.extExtension.getState env
  let mut out := #[]
  for (_, rank, t) in rankedValues s.tree do
    out := out.push <| record "ext"
      [("name", nameJson t.declName), ("priority", toJson t.priority), ("keys", ← keysJson t.keys),
       ("rank", toJson rank)]
  return out

/-- The values of a trie depth first with their keys: a node's own values, then its
children's in their stored order (trieValues's walk, so a value's place is its rank). -/
partial def trieKeyed {α} : DiscrTree.Trie α → Array DiscrTree.Key →
    Array (Array DiscrTree.Key × α) → Array (Array DiscrTree.Key × α)
  | .node vs cs, path, acc =>
    cs.foldl (fun acc (k, c) => trieKeyed c (path.push k) acc) (acc ++ vs.map (path, ·))

/-- Every @[refl] lemma (format 4.4, batch 12): reflExt's tree (Meta/Tactic/Rfl.lean:26-57),
which applyRfl's getMatch reads (:105), each value with its keys (the attribute's mkPath of
the relation, :55) and its rank under its root key. -/
def reflRecords (env : Environment) : MetaM (Array Json) := do
  let mut out := #[]
  for (root, trie) in (Rfl.reflExt.getState env).root.toList do
    let values := trieKeyed trie #[root] #[]
    for h : rank in [0:values.size] do
      let (keys, name) := values[rank]
      out := out.push <| record "refl"
        [("name", nameJson name), ("keys", ← keysJson keys), ("rank", toJson rank)]
  return out

/-- Every constant tagged @[coe_decl] (format 4.4, batch 12; Meta/Coe.lean:21-29), which
expandCoe unfolds (:44-77). -/
def coeDeclRecords (env : Environment) : Array Json := Id.run do
  let mut out := #[]
  for (name, _) in env.constants.toList do
    if isCoeDecl env name then
      out := out.push <| record "coe_decl" [("name", nameJson name)]
  return out

/-- Every protected constant (format 4.5, converter batch 1e; Modifiers.lean:20, which
resolveQualifiedName reads, ResolveName.lean:134-143). -/
def protectedRecords (env : Environment) : Array Json := Id.run do
  let mut out := #[]
  for (name, _) in env.constants.toList do
    if isProtected env name then
      out := out.push <| record "protected" [("name", nameJson name)]
  return out

/-- Every projection function of a subobject field, a parent's `toB` (format 4.5, converter
batch 1e; StructureFieldInfo.subobject?, Structure.lean:31-45), which `findField?` follows
(Structure.lean:197-201) when dot notation names no field of the structure itself. -/
def subobjectRecords (env : Environment) : Array Json := Id.run do
  let mut out := #[]
  for (name, _) in env.constants.toList do
    if let some info := getStructureInfo? env name then
      for field in info.fieldInfo do
        if field.subobject?.isSome then
          out := out.push <| record "subobject" [("name", nameJson field.projFn)]
  return out

/-- Every alias of `export` (format 4.5; aliasExtension, ResolveName.lean:60-92): the
alias's name and the constant it stands for, one record a pair. -/
def aliasRecords (env : Environment) : Array Json :=
  (getAliasState env).fold (fun out a es =>
    es.foldl (fun out e => out.push <| record "alias"
      [("name", nameJson a), ("target", nameJson e)]) out) #[]

def backwardDefeqRecords (env : Environment) : Array Json := Id.run do
  let mut out := #[]
  for (name, _) in env.constants.toList do
    if backwardDefeqAttr.hasTag env name then
      out := out.push <| record "backward_defeq" [("name", nameJson name)]
  return out

/-- The default set's proofs that are _simp_N helpers, which leanexport
leaves out as internal names. -/
def simpHelpers (env : Environment) : Array Name := Id.run do
  let s := simpExtension.getState env
  let mut out : NameSet := {}
  for tree in [s.pre, s.post] do
    for (_, _, t) in rankedValues tree do
      if let some p := t.proof.constName? then
        if let .str _ last := p then
          if p.isInternal && last.startsWith "_simp_" then out := out.insert p
  return sortNames out.toArray

/-- The instances of the library's instance table under a private name,
which leanexport leaves out as internal names (simp batch 8, task C):
instance search finds them in Lean, so LeanForth needs them too. The
structures' `_sizeOf_inst` instances are left out, as before. -/
def privateInstances (env : Environment) : Array Name := sortNames <|
  (Meta.instanceExtension.getState env).instanceNames.toList.toArray.filterMap fun (n, _) =>
    match n with
    | .str _ last => if isPrivateName n && last != "_sizeOf_inst" then some n else none
    | _ => none

/-- The constants this part adds: equations, matcher templates, helpers,
private instances. A non-recursive definition's eq_def is the library's own
(getUnfoldEqnFor? realizes none for it), already among the library's
constants. -/
def layerNames (r : Realized) (env : Environment) : Array Name :=
  r.defs.foldl (fun acc e => acc ++ e.eqns ++ (if e.recursive then e.unfold.toArray else #[])) #[]
  ++ r.matchers.foldl (fun acc (_, me) => acc ++ me.eqnNames.push me.splitterName) #[]
  ++ simpHelpers env ++ privateInstances env

def allRecords (format42 : Bool) : MetaM (Array Json) := do
  let r ← if format42 then realizeAll true else pure {}
  if format42 then
    let known := r.defs.filter (·.moves.isSome) |>.size
    IO.eprintln s!"export_simp --format=4.2: {r.defs.size} eqns records, {known} with their moves, \
      {r.defs.size - known} without (not known)"
  let env ← getEnv
  let base := defeqRecords env ++ (← congrRecords env) ++ (← realizedRecords env)
    ++ (← defaultSetRecords env) ++ (← simprocRecords env) ++ (← reflRecords env)
    ++ coeDeclRecords env ++ protectedRecords env ++ subobjectRecords env ++ aliasRecords env
  if !format42 then return base
  return base ++ realizedRecords42 r ++ (← extRecords env) ++ backwardDefeqRecords env

/-- The library's constants as leanexport lists them (LeanExport/Basic.lean:466). -/
def libraryNames (env : Environment) : List Name :=
  env.constants.toList.map Prod.fst |>.filter (!·.isInternal)

/-- The export (--export): the library's constants as leanexport lists
them, unless layerOnly, then the layer's; timings and counts on stderr. -/
def writeExport (layerOnly : Bool) : MetaM Unit := do
  let library := libraryNames (← getEnv)
  let t0 ← IO.monoMsNow
  let r ← realizeAll false
  let env ← getEnv
  let extra := layerNames r env
  let t1 ← IO.monoMsNow
  let names := if layerOnly then extra.toList else library ++ extra.toList
  LeanExport.dumpEnv env (some names)
  let t2 ← IO.monoMsNow
  let eqns := r.defs.foldl (fun n e => n + e.eqns.size) 0
  let demand := r.defs.foldl (fun n e => n + if e.eqnsOnDemand then e.eqns.size else 0) 0
  let unfolds := r.defs.filter (fun e => e.recursive && e.unfold.isSome) |>.size
  let unfoldDemand := r.defs.filter (·.unfoldOnDemand) |>.size
  let meqns := r.matchers.foldl (fun n (_, me) => n + me.eqnNames.size) 0
  IO.eprintln s!"export_simp --export: {r.defs.size} definitions with equations, {eqns} eq_N \
    ({demand} on demand), {unfolds} eq_def ({unfoldDemand} on demand), {r.recursive.size} recursive, \
    {r.matchers.size} matchers: {meqns} equations and {r.matchers.size} splitters, \
    {(simpHelpers env).size} _simp_N helpers, {(privateInstances env).size} private instances; \
    {extra.size} constants added; {r.defFails} definitions and {r.matchFails} matchers failed; \
    realized in {t1 - t0} ms, written in {t2 - t1} ms"
  IO.eprintln s!"export_simp --export: private instances: {privateInstances env |>.toList}"

/-! ## Merged binders (--merged-binders, format 4.3; simp batch 8, task B2;
docs/programming/ELABORATION_DATA.md, "Format 4.3: the merged binders")

lean4export numbers expressions by Lean's BEq Expr (Expr.eqv, which ignores
binder names and kinds, LeanExport/Basic.lean:101-110), so one node of the
export may stand for expressions of different binder kinds, and the kind
it writes is the first one's. The export is made again here into a stream
that drops it, with the same constants in the same order, so that every
node gets the number the file gives it; then every expression the exporter
wrote (each constant's parts, as dumpConstant writes them) is walked with
its own binder kinds, and a pi or lambda node is listed when one of its
expressions has a kind (or a tag) other than the one the file writes. -/

/-- A stream that drops whatever is written to it. -/
def nullStream : IO.FS.Stream :=
  { flush := pure (), read := fun _ => pure .empty, write := fun _ => pure (),
    getLine := pure "", putStr := fun _ => pure (), isTty := pure false }

/-- The exporter's state after it wrote names, each with its dependencies,
as dumpEnv does (Basic.lean:463-472), its output dropped. -/
def exportState (env : Environment) (names : List Name) : IO LeanExport.State := do
  let out ← IO.setStdout nullStream
  try
    LeanExport.M.run env do
      LeanExport.initState env
      for c in names do
        modify fun st => { st with noMDataExprs := {} }
        LeanExport.dumpConstant c
      get
  finally
    let _ ← IO.setStdout out

/-- A node's code: its tag times 4 plus its binder kind (0 for a node of
no binder), as scripts/export_simp.py reads it from the file. -/
def binderCode : BinderInfo → UInt8
  | .default => 0 | .implicit => 1 | .strictImplicit => 2 | .instImplicit => 3
def exprCode : Expr → UInt8
  | .bvar .. => 0 | .sort .. => 4 | .const .. => 8 | .app .. => 12
  | .lam _ _ _ bi => 16 + binderCode bi | .forallE _ _ _ bi => 20 + binderCode bi
  | .letE .. => 24 | .lit (.natVal _) => 28 | .lit (.strVal _) => 32 | .proj .. => 36
  | .mdata .. => 40 | _ => 44

/-- Every node's code, by its number: the expression the exporter keyed. -/
def nodeCodes (ids : Std.HashMap Expr Nat) : Array UInt8 := Id.run do
  let mut codes := Array.replicate ids.size (255 : UInt8)
  for (e, k) in ids do codes := codes.set! k (exprCode e)
  return codes

/-- FNV-1a over the codes, which the finisher computes from the file. -/
def codesDigest (codes : Array UInt8) : UInt64 :=
  codes.foldl (fun h c => (h ^^^ c.toUInt64) * 1099511628211) 14695981039346656037

/-- An expression compared with its binder names and kinds (Expr.equal). -/
structure Exact where
  e : Expr
instance : BEq Exact := ⟨fun a b => a.e.equal b.e⟩
instance : Hashable Exact := ⟨fun a => hash a.e⟩

structure MergeWalk where
  memo : Std.HashMap Exact Expr := {}
  merged : Std.HashSet Nat := {}
  missing : Nat := 0

/-- The expression the exporter keys for e (its removeMData, Basic.lean:
147-170: mdata dropped, a let's nonDep false), e's own binder kinds kept;
each pi and lambda of e compared with its node's code (missing: a binder
the export has no node for). -/
partial def mergeWalk (ids : Std.HashMap Expr Nat) (codes : Array UInt8) (e : Expr) :
    StateM MergeWalk Expr := do
  if let some n := (← get).memo[Exact.mk e]? then return n
  let go := mergeWalk ids codes
  let n ← match e with
    | .mdata _ b => go b
    | .app f a => pure (e.updateApp! (← go f) (← go a))
    | .lam _ d b _ => pure (e.updateLambdaE! (← go d) (← go b))
    | .forallE _ d b _ => pure (e.updateForallE! (← go d) (← go b))
    | .letE _ d v b _ => pure (e.updateLet! (← go d) (← go v) (← go b) false)
    | .proj _ _ x => pure (e.updateProj! (← go x))
    | _ => pure e
  if e.isLambda || e.isForall then
    match ids[n]? with
    | some k => if codes[k]? != some (exprCode e) then
                  modify fun s => { s with merged := s.merged.insert k }
    | none => modify fun s => { s with missing := s.missing + 1 }
  modify fun s => { s with memo := s.memo.insert (Exact.mk e) n }
  return n

/-- The expressions dumpConstant writes of a constant (Basic.lean:252-416). -/
def writtenParts : ConstantInfo → List Expr
  | .defnInfo v => [v.type, v.value] | .thmInfo v => [v.type, v.value]
  | .opaqueInfo v => [v.type, v.value] | .recInfo v => v.type :: v.rules.map (·.rhs)
  | c => [c.type]

/-- The binder name the file writes for each pi node: its key's, the first
expression the exporter keyed there (Expr's == ignores binder names, so a
later constant with other names shares the node and its name). -/
def nodeNames (ids : Std.HashMap Expr Nat) : Array Name := Id.run do
  let mut names := Array.replicate ids.size Name.anonymous
  for (e, k) in ids do
    if let .forallE n .. := e then names := names.set! k n
  return names

/-- e's leading binder names (mdata skipped, as the exporter drops it),
when one of them differs from its node's name in the file. -/
partial def leadNames (w : MergeWalk) (ids : Std.HashMap Expr Nat) (names : Array Name)
    (e : Expr) (acc : Array Name) (differs : Bool) : Option (Array Name) :=
  match e with
  | .forallE n _ b _ =>
    let same := match w.memo[Exact.mk e]? >>= (ids[·]?) with
      | some k => names[k]? == some n
      | none => false
    leadNames w ids names b (acc.push n) (differs || !same)
  | .mdata _ b => leadNames w ids names b acc differs
  | _ => if differs then some acc else none

/-- The binder_names records (format 4.5, converter batch 1e): each theorem
whose leading binder names differ from those the file writes for its type's
nodes, with Lean's own names, in order. -/
def binderNameRecords (env : Environment) (st : LeanExport.State) (w : MergeWalk) :
    Array Json := Id.run do
  let names := nodeNames st.visitedExprs
  let mut out := #[]
  for c in st.visitedConstants.toList do
    if let some (.thmInfo v) := env.find? c then
      if let some ns := leadNames w st.visitedExprs names v.type #[] false then
        out := out.push <| record "binder_names"
          [("name", nameJson c), ("names", Json.arr (ns.map nameJson))]
  return out

/-- The merged_binders records of the export of names: the nodes listed,
ascending, at most 4096 a record, each with the export's node count, the
codes' digest and whether every binder was paired with a node (complete);
then the binder_names records. -/
def mergedRecords (env : Environment) (names : List Name) : IO (Array Json) := do
  let st ← exportState env names
  let codes := nodeCodes st.visitedExprs
  let mut w : MergeWalk := {}
  for c in st.visitedConstants.toList do
    if let some ci := env.find? c then
      unless ci.isUnsafe do
        for e in writtenParts ci do
          w := ((mergeWalk st.visitedExprs codes e).run w).2
  let nodes := w.merged.toArray.qsort (· < ·)
  IO.eprintln s!"export_simp --merged-binders: {codes.size} nodes, {nodes.size} merged, \
    {w.missing} binders with no node, {st.visitedConstants.size} constants"
  let head := [("exprs", toJson codes.size), ("digest", toJson (codesDigest codes).toNat),
               ("complete", toJson (w.missing == 0))]
  let chunks := (List.range ((nodes.size + 4095) / 4096)).map fun i =>
    nodes.extract (i * 4096) ((i + 1) * 4096)
  let chunks := if chunks.isEmpty then [#[]] else chunks
  let binders := binderNameRecords env st w
  IO.eprintln s!"export_simp --merged-binders: {binders.size} theorems with other binder names"
  return chunks.toArray.map (fun ns => record "merged_binders" (head ++ [("nodes", toJson ns)]))
    ++ binders

/-- With the flag merged-binders: the export is the library's (leanexport's),
with the flag layer the equation layer's (writeExport's names), or the names given. -/
def mergedNames (layer : Bool) (listed : List Name) : MetaM (List Name) := do
  if !listed.isEmpty then return listed
  let library := libraryNames (← getEnv)
  if !layer then return library
  let r ← realizeAll false
  return library ++ (layerNames r (← getEnv)).toList

def main (args : List String) : IO UInt32 := do
  let (args, listed) := match args.splitOn "--" with
    | [a] => (a, [])
    | a :: g :: _ => (a, g.map String.toName)
    | [] => ([], [])
  let (flags, mods) := args.partition (·.startsWith "--")
  let known := ["--format=4.2", "--export", "--layer-only", "--merged-binders", "--layer"]
  if mods.isEmpty || flags.any (!known.contains ·) then
    IO.eprintln "usage: lean --run scripts/export_simp.lean [--format=4.2 | --export [--layer-only] \
      | --merged-binders [--layer]] MODULE... [-- NAME...]"
    return 2
  let modules := mods.toArray.map String.toName
  initSearchPath (← findSysroot)
  -- The extensions' states are made from the imported entries only with
  -- loadExts, which needs initializers enabled (Lean's own `lean` does so).
  unsafe enableInitializersExecution
  let env ← importModules (modules.map fun m => { module := m }) {} (loadExts := true)
  let env := env.setMainModule templateModule
  let ctx : Core.Context := { fileName := "<export_simp>", fileMap := default,
                              maxHeartbeats := 0 }
  if flags.contains "--export" then
    let _ ← (writeExport (flags.contains "--layer-only")).toIO ctx { env }
    return 0
  if flags.contains "--merged-binders" then
    let (names, s, _) ← (mergedNames (flags.contains "--layer") listed).toIO ctx { env }
    let records ← mergedRecords s.env names
    let out ← IO.getStdout
    out.putStrLn <| Json.compress <| Json.mkObj
      [("lean", Json.mkObj [("githash", Json.str Lean.githash),
                            ("version", Json.str Lean.versionString)]),
       ("modules", Json.arr (modules.map fun m => Json.str m.toString)),
       ("simp", Json.bool true)]
    for r in records do out.putStrLn r.compress
    return 0
  let (records, _, _) ← (allRecords (flags.contains "--format=4.2")).toIO ctx { env }
  let out ← IO.getStdout
  out.putStrLn <| Json.compress <| Json.mkObj
    [("lean", Json.mkObj [("githash", Json.str Lean.githash),
                          ("version", Json.str Lean.versionString)]),
     ("modules", Json.arr (modules.map fun m => Json.str m.toString)),
     ("simp", Json.bool true)]
  for r in records do
    out.putStrLn r.compress
  return 0
